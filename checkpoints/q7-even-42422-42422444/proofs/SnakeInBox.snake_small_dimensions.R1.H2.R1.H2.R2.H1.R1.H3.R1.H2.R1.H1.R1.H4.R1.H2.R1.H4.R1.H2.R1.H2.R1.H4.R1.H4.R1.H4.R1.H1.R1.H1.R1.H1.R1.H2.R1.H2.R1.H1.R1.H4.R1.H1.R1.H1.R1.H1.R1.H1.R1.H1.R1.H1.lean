import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33545 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885426187) (lf 999906875724562464) (lf 90117)) (node (lf 10847144912193109417990) (lf 954857684640120876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920104460) (lf 1103473177297993736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130791) (lf 7674476113383164837896) (lf 16712130791) (lf 16712130791))) (node (node (lf 13490069641) (lf 102263641948218) (lf 828759099868315690) (lf 13490069641)) (node (lf 11215908654132681342992) (lf 1117002666804314164) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 1130531059751780372) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 7010429357724455305228) (lf 3293455) (lf 3293455))) (node (node (lf 14026940553) (lf 918820090991247388) (lf 891820484265033796) (lf 14026940553)) (node (lf 105015844126878) (lf 1035951066443415606) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181475939) (lf 134701180977188) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 7674728317161321299980) (lf 3473729) (lf 3473729))) (node (node (lf 1279038238836817932) (lf 15033172022) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 9150539933640156676168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 16443179096) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457387) (lf 104459510726678) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138823) (lf 16643981319) (lf 7010528450110397169700) (lf 1138823)) (node (lf 783720904639398026) (lf 7527172396562072010796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 137997836812296) (lf 5436465227) (lf 5436465227)) (node (lf 2056411) (lf 7231862342004387381256) (lf 2056411) (lf 2056411))) (node (node (lf 80999653353768227677749252) (lf 112159515033676) (lf 7305793455477668479024) (lf 80999653353768227677749252)) (node (lf 102266595197074) (lf 1035947767908483124) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769417) (lf 16846274582) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 6272586616372495335436) (lf 3391773) (lf 3391773))) (node (node (lf 46732801187861) (lf 8043645193033766928412) (lf 1044943972181147718) (lf 46732801187861)) (node (lf 5033730115) (lf 7527172404258653405242) (lf 5033730115) (lf 5033730115)) (node (lf 13134604255219358924836) (lf 1103492970520854566) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3195211) (lf 828747003763834900) (lf 3195211) (lf 3195211))) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 981896876067078220) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040902830) (lf 1103490773510832196) (lf 16040902830) (lf 16040902830)) (node (lf 3424633) (lf 101165404782618) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409392645) (lf 125353386082356) (lf 8560145024297365651492) (lf 1409392645)) (node (lf 130303739125901) (lf 9150566939844758159404) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556937) (lf 1103478675124649996) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248821441) (lf 7231979435594699227144) (lf 17248821441) (lf 17248821441))) (node (node (lf 385041) (lf 1035951068658057312) (lf 104465953390654) (lf 385041)) (node (lf 1414164371814629418) (lf 102261695397942) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126021967331803290) (lf 138000118136864) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309863) (lf 1044912086343483404) (lf 3309863) (lf 3309863))) (node (node (lf 12416360585) (lf 8486529180390187106332) (lf 12416360585) (lf 12416360585)) (node (lf 55530505150531) (lf 9150485886046581620800) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 1130514568553513002) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178841) (lf 792714904183635988) (lf 3178841) (lf 3178841))) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 1026937270387376212) (lf 110514274869385) (lf 110514274869385)) (node (lf 13651122103079349665842) (lf 1103503967784779846) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3441023) (lf 7674701303260138422298) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 119856096297014) (lf 891813892429758502) (lf 1105927)) (node (lf 11879702699) (lf 864793387331960884) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1103473178103300116) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 8560199052099731406856) (lf 3178761) (lf 3178761))) (node (node (lf 783713206245867654) (lf 109961632350236) (lf 130857454469224) (lf 783713206245867654)) (node (lf 4362592315) (lf 1008918473160097846) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 16846274592) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 8560054939110678544396) (lf 3391797) (lf 3391797))) (node (node (lf 120407060603027) (lf 12885426228) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377215173) (lf 9150566950839874437184) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274597) (lf 1103496269726875696) (lf 7047274597) (lf 7047274597)) (node (lf 3514795) (lf 84664543035414) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 136354743648356) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 1117015860944126048) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224480056518695862450) (lf 134706148016208) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 981870490002604060) (lf 891803990382395424) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 155659) (lf 13691314252) (lf 936859778536783904) (lf 155659)) (node (lf 126455045701766) (lf 1035922479140749356) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323595) (lf 1130500272620437512) (lf 130306155323595) (lf 130306155323595)) (node (lf 13872496543863466164312) (lf 74772696449032) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 221195) (lf 918839882200645643) (lf 792726998811541546) (lf 221195)) (node (lf 105564995961004) (lf 1026932871938015284) (lf 105564995961004) (lf 105564995961004)) (node (lf 134154714382484) (lf 134701180551190) (lf 134154714382484) (lf 134154714382484)) (node (lf 3326229) (lf 7674512144379207122956) (lf 3326229) (lf 3326229))) (node (node (lf 1543675923) (lf 900805692213346332) (lf 909834882774548548) (lf 1543675923)) (node (lf 175926223028256) (lf 125351439925302) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181459491) (lf 134706147655716) (lf 7181459491) (lf 7181459491)) (node (lf 3178821) (lf 891789697939456012) (lf 3178821) (lf 3178821))) (node (node (lf 10537353364) (lf 16643981366) (lf 10537353364) (lf 10537353364)) (node (lf 13490512067) (lf 8412724213885960978504) (lf 13490512067) (lf 13490512067)) (node (lf 199018786078794) (lf 891817187676307518) (lf 199018786078794) (lf 199018786078794)) (node (lf 3375473) (lf 107758045659158) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 837764092583575563) (lf 765702102512386084) (lf 1204363)) (node (lf 1417261) (lf 900814490588217388) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 138004682309640) (lf 6375989323) (lf 6375989323)) (node (lf 2056429) (lf 7231871349203642138632) (lf 2056429) (lf 2056429))) (node (node (lf 112710479126669) (lf 116557561544788) (lf 7674737344151785357360) (lf 112710479126669)) (node (lf 1387172460461588500) (lf 1035951066443415604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 1130494776270176282) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 7231817308207136849932) (lf 3178785) (lf 3178785))) (node (node (lf 10537312403) (lf 7527172387765978988572) (lf 1044949469739286608) (lf 10537312403)) (node (lf 13356277955) (lf 9150485882748046737466) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 134701315194918) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457357) (lf 765693303332274196) (lf 3457357) (lf 3457357))) (node (node (lf 14966579355) (lf 112163608428616) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 8486529206778466173004) (lf 57729796874309) (lf 57729796874309)) (node (lf 24696717360) (lf 1130517868833275972) (lf 24696717360) (lf 24696717360)) (node (lf 3187075) (lf 84668301180954) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 136348770959412) (lf 891802892078989348) (lf 4630683653)) (node (lf 792728653582860428) (lf 9150593961442522431532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123159329734856) (lf 1130512367516958732) (lf 123159329734856) (lf 123159329734856)) (node (lf 3195139) (lf 7305793433487435923464) (lf 3195139) (lf 3195139))) (node (node (lf 647199) (lf 1117015860944044043) (lf 909834889216999492) (lf 647199)) (node (lf 105015911276715) (lf 981890277923356726) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338139) (lf 138001460477984) (lf 6510338139) (lf 6510338139)) (node (lf 3244331) (lf 7674584201973245181964) (lf 3244331) (lf 3244331))) (node (node (lf 12349243528) (lf 105564659515436) (lf 12349243528) (lf 12349243528)) (node (lf 55531042086981) (lf 8412634137495366893632) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 1103509463463952426) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 1071961174851436564) (lf 3391835) (lf 3391835))) (node (node (lf 6644097059) (lf 136353669906516) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035269) (lf 1008926170412744794) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007251) (lf 138004682817606) (lf 2007251) (lf 2007251)) (node (lf 1105931) (lf 7674755346455666966554) (lf 1105931) (lf 1105931)))) (node (node (node (lf 581639) (lf 125353386082358) (lf 999900283486847014) (lf 581639)) (node (lf 11745452199) (lf 954868679756480564) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 1130500273425743892) (lf 1728659) (lf 1728659)) (node (lf 3293449) (lf 1071971069650927624) (lf 3293449) (lf 3293449))) (node (node (lf 3288473613) (lf 123155772080156) (lf 1071964476204941374) (lf 3288473613)) (node (lf 34638576148511) (lf 981901273039798326) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315920) (lf 1103478676735262756) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 7674638245168773726220) (lf 3359031) (lf 3359031))) (node (node (lf 120409073868947) (lf 14630469684) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289221) (lf 9150611986836148224064) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 1130525564072607792) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457381) (lf 1044919782924828694) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 900814488306352172) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 138001997799494) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958549) (lf 16846274648) (lf 958549) (lf 958549)) (node (lf 85771235967004) (lf 891809487940616224) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 130855843004448) (lf 548883)) (node (lf 58826892337187) (lf 7379535393577343860780) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724033677) (lf 1130511267736879112) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956300009) (lf 8559982879317617229832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269899) (lf 1008911878707740736) (lf 882798991359115306) (lf 1269899)) (node (lf 1466419) (lf 981901273039798324) (lf 1466419) (lf 1466419)) (node (lf 14899888326) (lf 138000520839190) (lf 14899888326) (lf 14899888326)) (node (lf 3277079) (lf 1071938084570038284) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 1116978477548355612) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 141300197744817) (lf 7379562422871689527354) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 999876089399148556) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 123157785346106) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1026930673317609544) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 936853183950094398) (lf 15906676941) (lf 15906676941)) (node (lf 3482023) (lf 1044946171204288534) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 7231916400593078714404) (lf 1597587)) (node (lf 26941055082509) (lf 8043735273822407524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 137998104707084) (lf 53331750412361) (lf 53331750412361)) (node (lf 140754267570412) (lf 7305703361494888349704) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 112711552835717) (lf 1008926169741606923) (lf 936845485422542896) (lf 112711552835717)) (node (lf 65425170161687) (lf 1117018059967332404) (lf 65425170161687) (lf 65425170161687)) (node (lf 1558297154224275482) (lf 1130507970409906202) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 1071941383104970764) (lf 3326241) (lf 3326241))) (node (node (lf 14295474325) (lf 900805694495195164) (lf 1071984268622495824) (lf 14295474325)) (node (lf 13624729795) (lf 8265123232001670463546) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 138004682555430) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260753) (lf 81369766297620) (lf 3260753) (lf 3260753))) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259970569) (lf 8265123246295321624660) (lf 57729259970569) (lf 57729259970569)) (node (lf 958563) (lf 1103509465208782916) (lf 958563) (lf 958563)) (node (lf 3416479) (lf 6493992588950267789338) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 105557411676171) (lf 999889283538681892) (lf 11074084997)) (node (lf 1062946280693858444) (lf 109955995058228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123159329702032) (lf 1130525561656688652) (lf 123159329702032) (lf 123159329702032)) (node (lf 3285391) (lf 8191237149027105013768) (lf 3285391) (lf 3285391))) (node (node (lf 1187975) (lf 1117018061242564708) (lf 936857586492899398) (lf 1187975)) (node (lf 1126004372998078634) (lf 1116998268757737526) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087583) (lf 138001997414432) (lf 6376087583) (lf 6376087583)) (node (lf 3457325) (lf 828753600296828940) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 119858310889516) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115941660810297348) (lf 8265096213702441074752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 134702523875376) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539291) (lf 8560172037099036901396) (lf 3539291) (lf 3539291))) (node (node (lf 15235063971) (lf 14630600794) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747652) (lf 9150612001129799385178) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023635) (lf 138002265997386) (lf 2023635) (lf 2023635)) (node (lf 85765396856843) (lf 1071971070858887194) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1122313) (lf 136347495350279) (lf 7305793449980110340134) (lf 1122313)) (node (lf 16040452263) (lf 105560230330420) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 1103492969312894996) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 666609712141336588) (lf 3244301) (lf 3244301))) (node (node (lf 5435957257) (lf 136349911810076) (lf 1071967774739873854) (lf 5435957257)) (node (lf 96111964126363120197550110) (lf 116555346772022) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490641) (lf 1130507971080994852) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 882806691430170636) (lf 3391803) (lf 3391803))) (node (node (lf 8043618171440365453450) (lf 868404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7822338331541218279556) (lf 8043699260418551283784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032777) (lf 134706147754032) (lf 8121032777) (lf 8121032777)) (node (lf 3408231) (lf 5905842198) (lf 3408231) (lf 3408231))) (node (node (lf 125355399856260) (lf 1008900880973856812) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860459298954) (lf 1103463281693196296) (lf 119860459298954) (lf 119860459298954)) (node (lf 2007253) (lf 138004683096168) (lf 2007253) (lf 2007253)) (node (lf 1105972) (lf 130853695258656) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 1138821) (lf 15301959780) (lf 130857453813792) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 7527136367765052981292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 1130514566271811592) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058410315284712) (lf 1044909887320227848) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 24740152582149) (lf 954873081225707592) (lf 1071984266072358954) (lf 24740152582149)) (node (lf 3557187603) (lf 116555346772020) (lf 3557187603) (lf 3557187603)) (node (lf 135254830104774) (lf 138002668584982) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195163) (lf 936825693675896844) (lf 3195163) (lf 3195163))) (node (node (lf 945853788618653843) (lf 8043618171436002656284) (lf 1071984267817189444) (lf 945853788618653843)) (node (lf 140750441922736) (lf 8265006138411358617658) (lf 140750441922736) (lf 140750441922736)) (node (lf 57731139018789) (lf 1103489671985922086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 936830091722407956) (lf 3293511) (lf 3293511))) (node (node (lf 6375612447) (lf 112163071557696) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 8265096220299510841420) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958118) (lf 1130525565012131902) (lf 1958118) (lf 1958118)) (node (lf 3424627) (lf 130855843004438) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 119852807651339) (lf 8560081973902582349860) (lf 872488965)) (node (lf 1351106279510409228) (lf 8265123224305089069100) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436448841) (lf 137998104789004) (lf 5436448841) (lf 5436448841)) (node (lf 210014640521278) (lf 891813890416492552) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7527046280383705464964) (lf 1117012562409111559) (lf 1071984266475012144) (lf 7527046280383705464964)) (node (lf 16644571321) (lf 981886979388424246) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 138004682457114) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 882782497342226444) (lf 3162407) (lf 3162407))) (node (node (lf 10256632915856606773254) (lf 8486421093999130017820) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 7527172407557188288576) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1103489672254357546) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 7674593213570546450452) (lf 3424597) (lf 3424597))) (node (node (lf 87046201075363972919820304) (lf 123158993305676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745161) (lf 8412724220483030745172) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 1130514570432561222) (lf 974899) (lf 974899)) (node (lf 3539325) (lf 7674611231267590848538) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221601413) (lf 112159514787894) (lf 828759099599880230) (lf 13221601413)) (node (lf 4228259887) (lf 123151745204276) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 137998641578004) (lf 5704933395) (lf 5704933395)) (node (lf 3416479) (lf 8560181037701221892104) (lf 3416479) (lf 3416479))) (node (node (lf 1433739) (lf 10469408796) (lf 936859785516154954) (lf 1433739)) (node (lf 9224227823600260169882) (lf 109958276907062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321375) (lf 16845045792) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 828755799320117260) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897477251082) (lf 11543593004) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311491) (lf 8265123235300205346880) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 1103490772168654896) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342687) (lf 936830092259754004) (lf 3342687) (lf 3342687))) (node (node (lf 12013887651) (lf 15033253984) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747592) (lf 8486529217773582450784) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2056371) (lf 138004682850378) (lf 2056371) (lf 2056371)) (node (lf 918820090991050763) (lf 936838887815544864) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1188989884648439812) (lf 864793387331960839) (lf 1071967773129261094) (lf 1188989884648439812)) (node (lf 35737416605713) (lf 981894675969933364) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308436063486623764) (lf 1130517865612050452) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162383) (lf 6124985642184786214924) (lf 3162383) (lf 3162383))) (node (node (lf 9731940489) (lf 8264916049926136627228) (lf 130854635110462) (lf 9731940489)) (node (lf 105565935583406) (lf 1035947767908483126) (lf 105565935583406) (lf 105565935583406)) (node (lf 140752589668560) (lf 1130512369127571492) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277119) (lf 7453340366678639755276) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236557) (lf 13422362678) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167501956) (lf 8043735289215570313288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835915977) (lf 138001864130628) (lf 136904835915977) (lf 136904835915977)) (node (lf 3228009) (lf 909820588183601174) (lf 3228009) (lf 3228009))) (node (node (lf 56628540203047) (lf 837764092583657516) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 134699301470216) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 6493884492663606050824) (lf 8121147447) (lf 8121147447)) (node (lf 442379) (lf 130854634897440) (lf 442379) (lf 442379)))))) (node (node (node (node (node (lf 155653) (lf 12886040640) (lf 1044942872669356064) (lf 155653)) (node (lf 88859811120685952352403462) (lf 981879282806997036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495237412451287052) (lf 1130494775062216712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2040055) (lf 630578720528236552) (lf 2040055) (lf 2040055))) (node (node (lf 900799099506311300) (lf 102261695397899) (lf 7231916403891613597738) (lf 900799099506311300)) (node (lf 106114751783085) (lf 954875276826345524) (lf 106114751783085) (lf 106114751783085)) (node (lf 134154714497220) (lf 138004682407956) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326223) (lf 7231790286609372577804) (lf 3326223) (lf 3326223))) (node (node (lf 14027202705) (lf 1026906483658752028) (lf 8560181070686570725444) (lf 14027202705)) (node (lf 1581121) (lf 123152416636982) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 1103503965503078436) (lf 6778806339) (lf 6778806339)) (node (lf 3506497) (lf 882782498684698636) (lf 3506497) (lf 3506497))) (node (node (lf 1279039888305586188) (lf 15301640246) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027736542807803314182) (lf 8265123239698251857992) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080093896) (lf 134705745166440) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506539) (lf 999903577189629974) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1204359) (lf 16644104312) (lf 7231889378995314442276) (lf 1204359)) (node (lf 837765199746654346) (lf 7822320301741961707564) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465223) (lf 1130525561388253192) (lf 5436465223) (lf 5436465223)) (node (lf 2056379) (lf 738665111585325064) (lf 2056379) (lf 2056379))) (node (node (lf 81000833945388945089052676) (lf 1117004867103031372) (lf 7674728336952530599984) (lf 81000833945388945089052676)) (node (lf 1387172460461703204) (lf 119853881704500) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549291054346960968) (lf 134700509429786) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3440925) (lf 6493947545257412608012) (lf 3440925) (lf 3440925))) (node (node (lf 46732801122309) (lf 8265006121918684200988) (lf 8191291228506517274698) (lf 46732801122309)) (node (lf 5570601027) (lf 7822320309438543102010) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425509) (lf 1130514568285077542) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244363) (lf 7010456383720266088468) (lf 3244363) (lf 3244363))) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 9150566957436944203852) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047094321) (lf 1130512371275055172) (lf 7047094321) (lf 7047094321)) (node (lf 3449251) (lf 855768595756744730) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 126452897726516) (lf 1071961175925178404) (lf 2483134469)) (node (lf 97318390243469) (lf 8412724198492798189612) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 1130500272888872972) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303889002688) (lf 7305766411889671651336) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 647185) (lf 123152416636939) (lf 999903583229689918) (lf 647185)) (node (lf 1414164371814629402) (lf 1116994970222805046) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126020317460381850) (lf 134701985955872) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326247) (lf 828752500785184780) (lf 3326247) (lf 3326247))) (node (node (lf 1212552) (lf 1116978477548781596) (lf 1212552) (lf 1212552)) (node (lf 46734412161093) (lf 7822338327135587500096) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1130517867088445482) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277145) (lf 855785094202769428) (lf 3277145) (lf 3277145))) (node (node (lf 2885984291) (lf 125358553464916) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 9150611997831264501844) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023669) (lf 1130525565549002822) (lf 2023669) (lf 2023669)) (node (lf 3473791) (lf 8191210137324945391642) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 123154362794038) (lf 909828290939273254) (lf 73735)) (node (lf 11879702695) (lf 900822184887795764) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 936823495189987336) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 112160655638556) (lf 7305793463174249873470) (lf 1187857)) (node (lf 4362592311) (lf 1026932871938015286) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018337) (lf 1103473179177041956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 828759097855049740) (lf 3424565) (lf 3424565))) (node (node (lf 120409073885339) (lf 13422362676) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111478853765) (lf 8486511185782886891584) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 1130517867491098672) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 101165404733462) (lf 3375461) (lf 3375461))) (node (node (lf 10773132750418740527108) (lf 136354877866086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 9150621013826612281444) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007157) (lf 138004682899536) (lf 2007157) (lf 2007157)) (node (lf 1008892084880637963) (lf 882798990016725024) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 286731) (lf 13690830859) (lf 114355115524128) (lf 286731)) (node (lf 126455515504774) (lf 94565113970732) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082829) (lf 1103486371437723656) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264583272) (lf 7010456377123196321800) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 352267) (lf 954868683447631936) (lf 8560081977201117233194) (lf 352267)) (node (lf 97318457409680) (lf 1035940071326974004) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005383) (lf 137999715434518) (lf 14967005383) (lf 14967005383)) (node (lf 3162391) (lf 666609716570521612) (lf 3162391) (lf 3162391))) (node (node (lf 1812111379) (lf 918820090991263772) (lf 8560199085085080240196) (lf 1812111379)) (node (lf 175926222913568) (lf 1117018059967332406) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 138004682539044) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 1071967771384430604) (lf 3195205) (lf 3195205))) (node (node (lf 10537353356) (lf 105565599039546) (lf 10537353356) (lf 10537353356)) (node (lf 15503794375) (lf 1008916274808094792) (lf 15503794375) (lf 15503794375)) (node (lf 199018786078762) (lf 1103490773108179006) (lf 199018786078762) (lf 199018786078762)) (node (lf 3408241) (lf 1044942872669356054) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 864785690750451723) (lf 8560054952304818077732) (lf 1335435)) (node (lf 26941055131685) (lf 9150485875051465343020) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 666609718516678668) (lf 6375989319) (lf 6375989319)) (node (lf 2105589) (lf 1071947979906400264) (lf 2105589) (lf 2105589))) (node (node (lf 112711552868493) (lf 1117009263874179079) (lf 891809489148756016) (lf 112711552868493)) (node (lf 34638307680279) (lf 123152416636980) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905995) (lf 765696606900404250) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211553) (lf 7453178237092054122508) (lf 3211553) (lf 3211553))) (node (node (lf 14295408787) (lf 8043681221830785957916) (lf 130855843070032) (lf 14295408787)) (node (lf 13624713411) (lf 8043699252721969889338) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1130525563401519142) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490125) (lf 101165002129428) (lf 3490125) (lf 3490125))) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 9150611993433217990732) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317119488048) (lf 134703328460868) (lf 202317119488048) (lf 202317119488048)) (node (lf 3219847) (lf 1044919782924877850) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 102258474139655) (lf 7674755351953225105444) (lf 4630814725)) (node (lf 1062946280693907620) (lf 9150611975841031946284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229187940496) (lf 1103492968776024076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227907) (lf 7453367386077380771848) (lf 3227907) (lf 3227907))) (node (node (lf 647215) (lf 1117015862219309152) (lf 936856486981271620) (lf 647215)) (node (lf 105015911276699) (lf 1008911876090232886) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338127) (lf 134703328296992) (lf 6510338127) (lf 6510338127)) (node (lf 3260715) (lf 738667310608580620) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (node (lf 46734412128261) (lf 8486421113790339317824) (lf 46734412128261) (lf 46734412128261)) (node (lf 127008828350631) (lf 1130531061228175402) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 7305793440084505690132) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 123159932829786) (lf 11208532131) (lf 11208532131)) (node (lf 114912455598217) (lf 9150593986731289870426) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007219) (lf 1103496271471706186) (lf 2007219) (lf 2007219)) (node (lf 10469212171) (lf 936833390794637338) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1122439) (lf 126452897726518) (lf 1044936279760633894) (lf 1122439)) (node (lf 12819226795) (lf 981890277923356724) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 1130507970007253012) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 1044909887320686600) (lf 3326217) (lf 3326217))) (node (node (lf 5435957261) (lf 125354795368476) (lf 7674737351848366751806) (lf 5435957261)) (node (lf 4228341815) (lf 1008922871206674486) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315872) (lf 1130500274499485732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408183) (lf 792710506137124876) (lf 3408183) (lf 3408183))) (node (node (lf 6862900449933387776138) (lf 15033172020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311429) (lf 9150620994035402981440) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032805) (lf 1103509463866605616) (lf 8121032805) (lf 8121032805)) (node (lf 3506533) (lf 104457765650454) (lf 3506533) (lf 3506533))) (node (node (lf 125905692565637) (lf 918828887084269612) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 16846274677) (lf 120410282221763) (lf 120410282221763)) (node (lf 958517) (lf 138004683014238) (lf 958517) (lf 958517)) (node (lf 11543830572) (lf 936845484885409824) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 548899) (lf 15033491552) (lf 122052099637280) (lf 548899)) (node (lf 58827831877675) (lf 8043618180232095678508) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 1103490769484300296) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303956299961) (lf 855758700152094728) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1400971) (lf 1008911876090232843) (lf 1071967773397696554) (lf 1400971)) (node (lf 3691421747) (lf 1008922871206674484) (lf 3691421747) (lf 3691421747)) (node (lf 16510599378) (lf 138001460477974) (lf 16510599378) (lf 16510599378)) (node (lf 3293463) (lf 855760899175268364) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 7084387479601361141788) (lf 999906875724726340) (lf 14161191059)) (node (lf 141300197695665) (lf 7527136375461634375738) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 134702523793446) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 130851279667212) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 12483117114) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 9150611991234194735176) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 1130517868430622782) (lf 15906676909) (lf 15906676909)) (node (lf 3506545) (lf 114355115524118) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597603) (lf 105557411659787) (lf 7305703376888051138596) (lf 1597603)) (node (lf 1351106279510458404) (lf 8265096202707324796972) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465225) (lf 1103466580496564236) (lf 5436465225) (lf 5436465225)) (node (lf 7986733119) (lf 792708307113869320) (lf 7986733119) (lf 7986733119))) (node (node (lf 112711552966797) (lf 1026940568519524363) (lf 8191291214212866113584) (lf 112711552966797)) (node (lf 11437512784544503578662) (lf 136347495776308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 1130512368456482842) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 765688905285763084) (lf 3195173) (lf 3195173))) (node (node (lf 14295408773) (lf 9150485866255372320796) (lf 1044957166320730200) (lf 14295408773)) (node (lf 14161600707) (lf 981886980462428218) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1103478677137915946) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 130851816079380) (lf 3342673) (lf 3342673))) (node (node (lf 10625612834976808796176) (lf 136352864600136) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333810761) (lf 8412697198885266473044) (lf 57730333810761) (lf 57730333810761)) (node (lf 958547) (lf 1130531062973005892) (lf 958547) (lf 958547)) (node (lf 3441021) (lf 828753601236353050) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221568645) (lf 109960223064118) (lf 130852890279972) (lf 13221568645)) (node (lf 1433647) (lf 112155286749236) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1103509461450686476) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 8560172030501967134728) (lf 3293443) (lf 3293443))) (node (node (lf 1302673) (lf 136347495776267) (lf 108863999901766) (lf 1302673)) (node (lf 1126004372998078618) (lf 954873077803057206) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12913153249393756454942) (lf 134703730999328) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522861) (lf 7453232280287582666764) (lf 3522861) (lf 3522861))) (node (node (lf 50031738740763) (lf 123156845821996) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853827) (lf 8412670166292385923136) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870068535266394310) (lf 1130507971886301232) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211615) (lf 7674737328758622568468) (lf 3211615) (lf 3211615))) (node (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 1035947768177016922) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023603) (lf 1130525565817438282) (lf 2023603) (lf 2023603)) (node (lf 85771235524636) (lf 855774093314916384) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1188959098322862084) (lf 136348502523958) (lf 7674728331454972461094) (lf 1188959098322862084)) (node (lf 16040583343) (lf 1116998268757737524) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 1130514567077117972) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 6862963500321660567580) (lf 936853182003937342) (lf 3288604689)) (node (lf 106115691405487) (lf 1117009263874179126) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589668560) (lf 1103489671851704356) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473723) (lf 909828289194442764) (lf 3473723) (lf 3473723))) (node (node (lf 8043618172539877081226) (lf 16643981364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412634141899923931268) (lf 8265060189303468556360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757368004680) (lf 138004682637360) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424615) (lf 765702099425329174) (lf 3424615) (lf 3424615))) (node (node (lf 1026915284114751620) (lf 1026915279751774252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860392116362) (lf 1130484879457419272) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543)) (node (lf 425995) (lf 936853181466918944) (lf 425995) (lf 425995))))) (node (node (node (node (lf 1204357) (lf 15436144742) (lf 6272640672762163413028) (lf 1204357)) (node (lf 102816082665643) (lf 8043645201829859950636) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027697804) (lf 1103496267042521096) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445854497302812360888) (lf 6272631650169745866760) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 24740957921293) (lf 109960491778120) (lf 936849889374634032) (lf 24740957921293)) (node (lf 3959873587) (lf 1117009263874179124) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 16845045782) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 76971719704588) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 837755299711893532) (lf 936857580050448454) (lf 1220629)) (node (lf 140750441873584) (lf 8412580091001303466042) (lf 140750441873584) (lf 140750441873584)) (node (lf 13134604255219359170628) (lf 1130511269750145062) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3342663) (lf 81369766215700) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 116561118134336) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 9150539935839179931724) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902830) (lf 1044939575007182910) (lf 16040902830) (lf 16040902830)) (node (lf 3252619) (lf 122052099637270) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 119856096297012) (lf 936849888569327652) (lf 1409359877)) (node (lf 97318390292645) (lf 8412697176895033917484) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223437) (lf 1103472078054785036) (lf 6510223437) (lf 6510223437)) (node (lf 25636356158) (lf 936849886690279432) (lf 25636356158) (lf 25636356158))) (node (node (lf 7527046286980775231620) (lf 1117012563415990362) (lf 882809992917844030) (lf 7527046286980775231620)) (node (lf 1531963) (lf 1008908577555300406) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 134701180551200) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 891789696731185164) (lf 3211559) (lf 3211559))) (node (node (lf 1252017190627065862) (lf 8486457122796149047324) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1613893) (lf 8043681241621995257920) (lf 1613893) (lf 1613893)) (node (lf 13208400238713586335814) (lf 1130511270018580522) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3473749) (lf 747678907909849108) (lf 3473749) (lf 3473749))) (node (node (lf 10625756967207516225552) (lf 125358016593996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99135754527527676485877828) (lf 8486511196778003169364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811091) (lf 1103496271203270726) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 765696604954247194) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 116553870131207) (lf 792724799788285990) (lf 11074183301)) (node (lf 3154468903) (lf 125351036895284) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 1130488178797658132) (lf 6107586579) (lf 6107586579)) (node (lf 3449251) (lf 1071965572092706824) (lf 3449251) (lf 3449251))) (node (node (lf 1302663) (lf 10469425180) (lf 114361558040656) (lf 1302663)) (node (lf 1564735) (lf 1117002666804314166) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 138003608223776) (lf 14967070879) (lf 14967070879)) (node (lf 3260721) (lf 7305676342096147333132) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897410068490) (lf 136350985551916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 8412697187890150195264) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266164902) (lf 1130512369932877872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 8560226080294565445652) (lf 3408225) (lf 3408225))) (node (node (lf 15235113123) (lf 136354475212896) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249731208) (lf 1026943867457142880) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1859795) (lf 134704133767248) (lf 1859795) (lf 1859795)) (node (lf 918820095219302428) (lf 90165859352608) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1188989885118226438) (lf 864793387331960843) (lf 936839987864404006) (lf 1188989885118226438)) (node (lf 4362477613) (lf 1008916274136809524) (lf 4362477613) (lf 4362477613)) (node (lf 102762974708232082422267924) (lf 137998642118676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211535) (lf 6272559594774731063308) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 8486276978811053899804) (lf 1071978769856315454) (lf 11879456909)) (node (lf 105565935583390) (lf 119853881704502) (lf 105565935583390) (lf 105565935583390)) (node (lf 17181712592) (lf 1103492970386636836) (lf 17181712592) (lf 17181712592)) (node (lf 3309887) (lf 7674701295563557027852) (lf 3309887) (lf 3309887))) (node (node (lf 15944730714125) (lf 13690830902) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 8265096218100487585864) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 134703463465030) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359083) (lf 936845484885409814) (lf 3359083) (lf 3359083))) (node (node (lf 10846928735012479320070) (lf 864785690750533676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 137997836353544) (lf 42336231399437) (lf 42336231399437)) (node (lf 974951) (lf 7010393326728413020168) (lf 974951) (lf 974951)) (node (lf 1138742) (lf 891820483057057824) (lf 1138742) (lf 1138742)))))) (node (node (node (node (node (lf 286725) (lf 13422878792) (lf 936857579513495584) (lf 286725)) (node (lf 95668720124038) (lf 1008900880973873196) (lf 95668720124038) (lf 95668720124038)) (node (lf 1495239061920055308) (lf 1130496974085505032) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023655) (lf 7674512142180183867400) (lf 2023655) (lf 2023655))) (node (node (lf 1138699) (lf 102263910383674) (lf 7305703380186586021930) (lf 1138699)) (node (lf 106114751766673) (lf 981896874993221684) (lf 106114751766673) (lf 106114751766673)) (node (lf 134154714497172) (lf 137999044263958) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157))) (node (node (lf 936845489248239752) (lf 837755296490635292) (lf 1071965576119238724) (lf 936845489248239752)) (node (lf 35738356162593) (lf 1117015860944044086) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1130525563267301412) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 8560172032700990390284) (lf 3522881) (lf 3522881))) (node (node (lf 86322065875085) (lf 15435874358) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106405347334) (lf 981894677043822664) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136355080077512) (lf 16846274744) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539307) (lf 891820483057057814) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335431) (lf 16643981323) (lf 7305676355290286866468) (lf 1335431)) (node (lf 837764100167843978) (lf 8043681230626878980140) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6376005711) (lf 1103509461182251016) (lf 6376005711) (lf 6376005711)) (node (lf 3113076) (lf 6272640657369000624136) (lf 3113076) (lf 3113076))) (node (node (lf 81000834017446539126980612) (lf 1008922873824018516) (lf 882802289893998640) (lf 81000834017446539126980612)) (node (lf 1387172460461703188) (lf 1117012562409111604) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248486494280) (lf 137999044313114) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3473693) (lf 828747003226963980) (lf 3473693) (lf 3473693))) (node (node (lf 10182981046450943836164) (lf 864776897476165660) (lf 8560226109981379395658) (lf 10182981046450943836164)) (node (lf 5033746499) (lf 8043681238323460374586) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1103496269055787046) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375437) (lf 693635712381304852) (lf 3375437) (lf 3375437))) (node (node (lf 6375858207) (lf 12885770304) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 1008918473831350348) (lf 57729259986953) (lf 57729259986953)) (node (lf 24696914000) (lf 1130514570298343492) (lf 24696914000) (lf 24696914000)) (node (lf 3473785) (lf 882790193923620890) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630618117) (lf 136348502523956) (lf 7674728330355460833316) (lf 4630618117)) (node (lf 130304007577741) (lf 8486511174787770613804) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 1130507969470382092) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162371) (lf 7674701293364533772296) (lf 3162371) (lf 3162371))) (node (node (lf 385035) (lf 123154631311456) (lf 130854635896894) (lf 385035)) (node (lf 1414164371814563866) (lf 900825483422728246) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956382669815962) (lf 138000520839200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 7010501415318493364236) (lf 3162411) (lf 3162411))) (node (node (lf 1507476) (lf 11543150636) (lf 1507476) (lf 1507476)) (node (lf 55530505183301) (lf 8043699256020504772672) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 138000118513706) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342681) (lf 7674701299961603538964) (lf 3342681) (lf 3342681))) (node (node (lf 2886000675) (lf 126458065109076) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 1035944469642133588) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056437) (lf 1103509465343000646) (lf 2056437) (lf 2056437)) (node (lf 3506559) (lf 7674728324857902694426) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 123151745204235) (lf 936849888703545382) (lf 188423)) (node (lf 12819243183) (lf 900825483422728244) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 1103475377126588436) (lf 1794259) (lf 1794259)) (node (lf 3227913) (lf 8191291192222633558024) (lf 3227913) (lf 3227913))) (node (node (lf 1140957193) (lf 116558702215196) (lf 7674728344649111994430) (lf 1140957193)) (node (lf 4362592303) (lf 1035940071326974006) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 1130494776941264932) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 7010555458514021908492) (lf 3473717) (lf 3473717))) (node (node (lf 102815008776339) (lf 13690830900) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907571875973) (lf 1008911876761583680) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032807) (lf 134701986283568) (lf 8121032807) (lf 8121032807)) (node (lf 3391845) (lf 855768595756695574) (lf 3391845) (lf 3391845))) (node (node (lf 10773348923200854310916) (lf 16643981418) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1117018059967381604) (lf 58829979639883) (lf 58829979639883)) (node (lf 991349) (lf 134705744511064) (lf 991349) (lf 991349)) (node (lf 1026906486276390940) (lf 1044928579017981984) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 548875) (lf 14228185172) (lf 999913472794427424) (lf 548875)) (node (lf 1035923583015338118) (lf 1116987273641377836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1130507969201946632) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583256) (lf 7231817306008113594376) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 614411) (lf 981890277923356679) (lf 909828291207708714) (lf 614411)) (node (lf 105564995960976) (lf 112157300195380) (lf 105564995960976) (lf 105564995960976)) (node (lf 16577716423) (lf 137999849668630) (lf 16577716423) (lf 16577716423)) (node (lf 3211543) (lf 8191020978444014092300) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 1026906483658768412) (lf 936856480538820676) (lf 1812127763)) (node (lf 106115691389105) (lf 126450951569462) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1130496976098770982) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 936825694213242892) (lf 3227973) (lf 3227973))) (node (node (lf 86321998758028) (lf 116560715481146) (lf 86321998758028) (lf 86321998758028)) (node (lf 15503777987) (lf 9150593976835685220424) (lf 15503777987) (lf 15503777987)) (node (lf 199018785882154) (lf 1130512370872401982) (lf 199018785882154) (lf 199018785882154)) (node (lf 3441009) (lf 936857579513495574) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597579) (lf 94565113888779) (lf 828759099465662500) (lf 1597579)) (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1103463281961631756) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 6494019600652427411464) (lf 2105581) (lf 2105581))) (node (node (lf 95118293049477) (lf 1117009264881107028) (lf 8191246178216592326704) (lf 95118293049477)) (node (lf 30239992635415) (lf 1117015860944044084) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 7674539165976971395084) (lf 3244321) (lf 3244321))) (node (node (lf 117108525670547) (lf 8265042150715703230492) (lf 8560289163674697580624) (lf 117108525670547)) (node (lf 14161584323) (lf 918836585679126586) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 1103509463195516966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178833) (lf 855765297221861396) (lf 3178833) (lf 3178833))) (node (node (lf 122058542669978) (lf 123158724870216) (lf 122058542669978) (lf 122058542669978)) (node (lf 57730333745221) (lf 9150621000632472748108) (lf 57730333745221) (lf 57730333745221)) (node (lf 202317119488048) (lf 138001863344196) (lf 202317119488048) (lf 202317119488048)) (node (lf 3375485) (lf 130852218732570) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9463472261) (lf 102258474139659) (lf 936838888352776228) (lf 9463472261)) (node (lf 1062946280693907596) (lf 1116987273641803820) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912656949392) (lf 1130514566540247052) (lf 114912656949392) (lf 114912656949392)) (node (lf 3252619) (lf 7674728314962298044424) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 125351439925259) (lf 107764488273988) (lf 81605370723245044590002182)) (node (lf 105015911211163) (lf 1026926274868150326) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338079) (lf 138001863180320) (lf 6510338079) (lf 6510338079)) (node (lf 3309867) (lf 8560027917512914272268) (lf 3309867) (lf 3309867))) (node (node (lf 32437539397651) (lf 112161729380396) (lf 32437539397651) (lf 32437539397651)) (node (lf 97926090784102505085681668) (lf 9150503900445091135552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 138004682588202) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473755) (lf 7674728321559367811092) (lf 3473755) (lf 3473755))) (node (node (lf 11476967587) (lf 125358956118106) (lf 11476967587) (lf 11476967587)) (node (lf 128106595131529) (lf 8486529214475047567450) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056439) (lf 1130517869235929162) (lf 2056439) (lf 2056439)) (node (lf 10470121500) (lf 8191291202118238208026) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1368199) (lf 7113981963) (lf 130854233096230) (lf 1368199)) (node (lf 16040452267) (lf 1008911876090232884) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1103489670777962516) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 8560289124092278980616) (lf 3178765) (lf 3178765))) (node (node (lf 2214731785) (lf 126454307012636) (lf 891817185730150462) (lf 2214731785)) (node (lf 4228309039) (lf 1026937269984591926) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457250336) (lf 134702523777060) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 8560081960708442816524) (lf 3424567) (lf 3424567))) (node (node (lf 8043492070650799079562) (lf 15301640244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 1116998268758081600) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258185) (lf 1130531061630828592) (lf 7047258185) (lf 7047258185)) (node (lf 3539301) (lf 108856349032470) (lf 3539301) (lf 3539301))) (node (node (lf 94569074278532) (lf 954857684640104492) (lf 94569074278532) (lf 94569074278532)) (node (lf 981896882577490058) (lf 1103458883646619656) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040053) (lf 130857453920360) (lf 2040053) (lf 2040053)) (node (lf 11543085067) (lf 96762929217568) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033171979) (lf 127550328864800) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 837764095804915756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1130512367248523272) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775456441) (lf 882780298318970888) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1663115) (lf 105560230330379) (lf 936842186887659562) (lf 1663115)) (node (lf 3959857203) (lf 1026937269984591924) (lf 3959857203) (lf 3959857203)) (node (lf 16510501062) (lf 138001997414422) (lf 16510501062) (lf 16510501062)) (node (lf 3326231) (lf 891789696731103244) (lf 3326231) (lf 3326231))) (node (node (lf 12013756563) (lf 7379535384781250838556) (lf 1044942872669519940) (lf 12013756563)) (node (lf 1153027620231119024) (lf 7822284280641524072506) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1035953273856082082) (lf 138001058676774) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 1071984264059093004) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 9150620998433449492552) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 104461457096766) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 999913472794427414) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064116) (lf 7674638258362913259556) (lf 7158066364012550996100)) (node (lf 1351106279510458380) (lf 954857686116761644) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6510223439) (lf 1130488178260787212) (lf 6510223439) (lf 6510223439)) (node (lf 25636552798) (lf 855785093397463048) (lf 25636552798) (lf 25636552798))) (node (node (lf 6346382602072256233604) (lf 119853881704459) (lf 999895880608448560) (lf 6346382602072256233604)) (node (lf 11437512780695877238806) (lf 900822184887795766) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 1130514567479771162) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 101164465258508) (lf 3227941) (lf 3227941))) (node (node (lf 117108525670533) (lf 7822338307344378200092) (lf 130856782643288) (lf 117108525670533)) (node (lf 15235342531) (lf 8486529196882861523002) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041038983332) (lf 1130500274902138922) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375445) (lf 7674584206371291693076) (lf 3375445) (lf 3375445))) (node (node (lf 10625756950164884652048) (lf 116561923440716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933703852041) (lf 981901274113589332) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 134706147917892) (lf 974947) (lf 974947)) (node (lf 3473789) (lf 6494019610548032061466) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000375941) (lf 109960491499574) (lf 828755801064947750) (lf 10000375941)) (node (lf 3288719403) (lf 116553870131252) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 134706147459084) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 7674737322161552801800) (lf 3318163) (lf 3318163))) (node (node (lf 1433745) (lf 136348770959466) (lf 999907981276201030) (lf 1433745)) (node (lf 1126004372998013082) (lf 981894675969933366) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321435) (lf 138002265882656) (lf 15101321435) (lf 15101321435)) (node (lf 3178801) (lf 7674593209172499939340) (lf 3178801) (lf 3178801))) (node (node (lf 85231410240267290920763402) (lf 125355869110316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 8486457142587358347328) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394278) (lf 1103489672657010736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277151) (lf 891794095985967124) (lf 3277151) (lf 3277151))) (node (node (lf 12013854883) (lf 125359358771296) (lf 12013854883) (lf 12013854883)) (node (lf 8560226109437932765320) (lf 9150621008329054142554) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2056419) (lf 1103509465611436106) (lf 2056419) (lf 2056419)) (node (lf 85771235541020) (lf 882795691481792544) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 9740205138888510980100) (lf 136347495350283) (lf 882796792335859750) (lf 9740205138888510980100)) (node (lf 1450033) (lf 918844280247222324) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 936830094205911060) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 666609712812425228) (lf 3293453) (lf 3293453))) (node (node (lf 5436088337) (lf 7379472334386467536924) (lf 8191291221909447508030) (lf 5436088337)) (node (lf 106115691405471) (lf 1008926169741606966) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101313232) (lf 1130511269615927332) (lf 15101313232) (lf 15101313232)) (node (lf 3522875) (lf 936849886958714892) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 12482723894) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 918844282260521032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835916005) (lf 134702926594110) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457383) (lf 101166210138134) (lf 3457383) (lf 3457383))) (node (node (lf 125355869642884) (lf 94565113954348) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 137997836271624) (lf 1679437) (lf 1679437)) (node (lf 991351) (lf 6051162634893771505672) (lf 991351) (lf 991351)) (node (lf 1138740) (lf 104459510726688) (lf 1138740) (lf 1138740))))) (node (node (node (node (lf 1335429) (lf 15436177510) (lf 828753601907441700) (lf 1335429)) (node (lf 102815948431523) (lf 864785693569187884) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062962225558880396) (lf 1130517864806744072) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058410315284664) (lf 6493992579054663139336) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 42334217707533) (lf 981896874993221643) (lf 130854233178160) (lf 42334217707533)) (node (lf 12550824099) (lf 1008926169741606964) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 138003608223766) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 1044912086343401484) (lf 3277083) (lf 3277083))) (node (node (lf 29139004465171) (lf 9150422815860589019164) (lf 8560226107782356140102) (lf 29139004465171)) (node (lf 1597507) (lf 864793390150582330) (lf 1597507) (lf 1597507)) (node (lf 13134604255219359170596) (lf 1103490771497566246) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3408201) (lf 1044916484389912596) (lf 3408201) (lf 3408201))) (node (node (lf 4228112411) (lf 119859653066816) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 8412697194487219961932) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958062) (lf 1103509464806129726) (lf 1958062) (lf 1958062)) (node (lf 3375481) (lf 1044957166320730134) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483101701) (lf 123154362794036) (lf 855774095059959844) (lf 2483101701)) (node (lf 97318390292621) (lf 8486484153190006341676) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223433) (lf 1130494775330652172) (lf 6510223433) (lf 6510223433)) (node (lf 17249018081) (lf 101164197281800) (lf 17249018081) (lf 17249018081))) (node (node (lf 139275) (lf 1117012562409111563) (lf 891817192172601406) (lf 139275)) (node (lf 34638576115755) (lf 1026922976333217846) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021967331868874) (lf 137999715434528) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227943) (lf 936825693675978764) (lf 3227943) (lf 3227943))) (node (node (lf 1252030385236402182) (lf 9150539909450900865052) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 42336097181763) (lf 8486403099391829803072) (lf 42336097181763) (lf 42336097181763)) (node (lf 13208400238713586335782) (lf 1103490771766001706) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3490133) (lf 7305703368091958116372) (lf 3490133) (lf 3490133))) (node (node (lf 10625756967207516209168) (lf 136353133035596) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 114912455614661) (lf 1008922871877861460) (lf 114912455614661) (lf 114912455614661)) (node (lf 811059) (lf 1130517868967493702) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 792718202718519322) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 116557561364534) (lf 855785095410728998) (lf 13221666949)) (node (lf 4228243499) (lf 7113982004) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 137998641659924) (lf 1745107) (lf 1745107)) (node (lf 3482023) (lf 7674755336560062316552) (lf 3482023) (lf 3482023))) (node (node (lf 1433735) (lf 102265050841116) (lf 130855843856464) (lf 1433735)) (node (lf 35738356244535) (lf 954875276826345526) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269373598) (lf 134705744511008) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309873) (lf 7453250294686092181516) (lf 3309873) (lf 3309873))) (node (node (lf 102815008792731) (lf 442420) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747322053) (lf 8486484164185122619456) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 1103492971191943216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440993) (lf 1071971070456234004) (lf 3440993) (lf 3440993))) (node (node (lf 8338730055520019054755) (lf 126459138850916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9150612004428334268512) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 1130525566220091472) (lf 1859763) (lf 1859763)) (node (lf 954848888546885643) (lf 1044925280483049504) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 9731907717) (lf 918836583665713163) (lf 1071971071664193574) (lf 9731907717)) (node (lf 3288702993) (lf 1026930672914726964) (lf 3288702993) (lf 3288702993)) (node (lf 12544308434414017740820) (lf 1130525562193559572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244303) (lf 6493920523659648335884) (lf 3244303) (lf 3244303))) (node (node (lf 14026940557) (lf 9150359765465805717532) (lf 1071984267414536254) (lf 14026940557)) (node (lf 864796144299262110) (lf 1117012562409111606) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 1130514568150859812) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 855760900920426508) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 14227767350) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 8412670170690432434248) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117020816129425608) (lf 138001998348358) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391851) (lf 96762929217558) (lf 3391851) (lf 3391851))) (node (node (lf 10847144907794593103878) (lf 900814488306368556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 1103472077786349576) (lf 44535388872717) (lf 44535388872717)) (node (lf 974903) (lf 7231754255613330292744) (lf 974903) (lf 974903)) (node (lf 12483387450) (lf 936856480001851424) (lf 12483387450) (lf 12483387450)))))) (node (node (node (node (node (lf 548869) (lf 13422911560) (lf 108857557303328) (lf 548869)) (node (lf 1035923583015338118) (lf 1026915279751790636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 1103478674856214536) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 882780298318888968) (lf 2039929) (lf 2039929))) (node (node (lf 106507) (lf 1116994970222804999) (lf 7674638261661448142890) (lf 106507)) (node (lf 864788446912544912) (lf 1008918473160097844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 16844587030) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 864776894657511452) (lf 7674755369545411149892) (lf 1204243)) (node (lf 175926223028272) (lf 1035953265466703926) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459523) (lf 1103509463061299236) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 7674737324360576057356) (lf 3547567) (lf 3547567))) (node (node (lf 86321998758028) (lf 868406) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027736546106338197510) (lf 9150566955237920948296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830516477995) (lf 1130511271360757822) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 936856480001851414) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 16644137080) (lf 7674611236765148987428) (lf 1597575)) (node (lf 837765199679471754) (lf 8265042159511796252716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 134706147426312) (lf 5302214727) (lf 5302214727)) (node (lf 2105595) (lf 828753600028393480) (lf 2105595) (lf 2105595))) (node (node (lf 95118293082253) (lf 116555346771979) (lf 8560172052492199690288) (lf 95118293082253)) (node (lf 11363716796102272647188) (lf 1026943867054456884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248956297288) (lf 1130493676758532122) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3522845) (lf 7010456379322219577356) (lf 3522845) (lf 3522845))) (node (node (lf 10182981059645083369476) (lf 9150449837458353291292) (lf 999913472794493008) (lf 10182981059645083369476)) (node (lf 6644359235) (lf 8265042167208377647162) (lf 6644359235) (lf 6644359235)) (node (lf 130307766132933) (lf 1130517866820010022) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391821) (lf 1071941383641841684) (lf 3391821) (lf 3391821))) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 9150593979034708475980) (lf 48933703852101) (lf 48933703852101)) (node (lf 24696913968) (lf 1103496271069052996) (lf 24696913968) (lf 24696913968)) (node (lf 3506553) (lf 936833390257373210) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483200005) (lf 136347495333899) (lf 8560172045895129923620) (lf 2483200005)) (node (lf 130303739076749) (lf 1008900881645305900) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 1103490769752735756) (lf 123709085524113) (lf 123709085524113)) (node (lf 3187075) (lf 855758701897170952) (lf 3187075) (lf 3187075))) (node (node (lf 647179) (lf 1117015860944044039) (lf 891820490707484740) (lf 647179)) (node (lf 1414162721943142426) (lf 954868679756480566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 16845832224) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7305649320498383061004) (lf 3195179) (lf 3195179))) (node (node (lf 1507464) (lf 11543167020) (lf 1507464) (lf 1507464)) (node (lf 55531042054213) (lf 8265060184905422045248) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 1130525563669954602) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 855765298966937620) (lf 3359067) (lf 3359067))) (node (node (lf 3422871587) (lf 14227947604) (lf 3422871587) (lf 3422871587)) (node (lf 128106595147913) (lf 1117009263874359380) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007267) (lf 134706147934278) (lf 2007267) (lf 2007267)) (node (lf 3539327) (lf 8560172040397571784730) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 123154631229494) (lf 101166210547750) (lf 319495)) (node (lf 16040468655) (lf 918839882200645684) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 1103478675661520916) (lf 1728707) (lf 1728707)) (node (lf 3260681) (lf 8560226073697495678984) (lf 3260681) (lf 3260681))) (node (node (lf 2214731789) (lf 119857237147676) (lf 882809986475393086) (lf 2214731789)) (node (lf 34638576148527) (lf 1117004865827602486) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 1130496975964553252) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 7305703363693911605260) (lf 3522869) (lf 3522869))) (node (node (lf 120409073901723) (lf 14227767348) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377247941) (lf 1026926275271098432) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274569) (lf 138000521166896) (lf 7047274569) (lf 7047274569)) (node (lf 3424613) (lf 999883785980035094) (lf 3424613) (lf 3424613))) (node (node (lf 10773348927598900822020) (lf 94561624293420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979607107) (lf 137997837049864) (lf 58829979607107) (lf 58829979607107)) (node (lf 958565) (lf 16443621464) (lf 958565) (lf 958565)) (node (lf 85769020735499) (lf 882802288551657504) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 286739) (lf 14227767307) (lf 1044949469739221024) (lf 286739)) (node (lf 1400875) (lf 7084387488397454164012) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1103489669972656136) (lf 130306155323589) (lf 130306155323589)) (node (lf 1693419988130267224) (lf 7674539163777948139528) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1155211) (lf 981890277923356683) (lf 7453340383171314171946) (lf 1155211)) (node (lf 105564995944592) (lf 1117004865827602484) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254830104774) (lf 138000118136854) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227927) (lf 8559955859918876213260) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 1035913683047727132) (lf 8191291225207982391364) (lf 10403094675)) (node (lf 141300197744825) (lf 136347495776310) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 1103478676869480486) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 8191291194421656813580) (lf 3342661) (lf 3342661))) (node (node (lf 10537304204) (lf 119859250413626) (lf 10537304204) (lf 10537304204)) (node (lf 1035937878814244998) (lf 8486529204579442917448) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1630361895557480490) (lf 1130514569895690302) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457393) (lf 108857557303318) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 1116987274648551468) (lf 7010555471708161441828) (lf 1335443)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 1130484879725854732) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007277) (lf 7231916385199915925512) (lf 2007277) (lf 2007277))) (node (node (lf 112710479093893) (lf 1117009265149542484) (lf 1071967773800349744) (lf 112710479093893)) (node (lf 34638307581975) (lf 125351439925300) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1130500273828397082) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 693631314334793740) (lf 3277089) (lf 3277089))) (node (node (lf 10537312389) (lf 8412616103305648078876) (lf 1071978771064275024) (lf 10537312389)) (node (lf 15235326147) (lf 8265096210403906191418) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229092) (lf 134706147672102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 936830091722489876) (lf 3244369) (lf 3244369))) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166948361) (lf 1117004865827848268) (lf 48933166948361) (lf 48933166948361)) (node (lf 974965) (lf 1130525565414785092) (lf 974965) (lf 974965)) (node (lf 3391869) (lf 6272631660065350516762) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000343173) (lf 102263909990454) (lf 1071971071529975844) (lf 10000343173)) (node (lf 1062944631225090188) (lf 105557411676212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123159329734800) (lf 1103496267310956556) (lf 123159329734800) (lf 123159329734800)) (node (lf 3260675) (lf 882780299661443080) (lf 3260675) (lf 3260675))) (node (node (lf 1187979) (lf 1117018060974129252) (lf 130855038550084) (lf 1187979)) (node (lf 102816351084699) (lf 105560230330422) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087631) (lf 134703462531104) (lf 6376087631) (lf 6376087631)) (node (lf 3375405) (lf 1071946880663191564) (lf 3375405) (lf 3375405))) (node (node (lf 50029725442067) (lf 116559775957036) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681079912863791333380) (lf 8043735284817523802176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 101166881873968) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 882786896731209748) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 126458467762266) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 1026940568922259546) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023651) (lf 134703731114058) (lf 2023651) (lf 2023651)) (node (lf 774704900767711243) (lf 8560226083593100328986) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1630343) (lf 9329000502) (lf 1071961176059396134) (lf 1630343)) (node (lf 12819226791) (lf 1026926274868150324) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1103490770289606676) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 1071984263790657544) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 10469851164) (lf 7674755366246876266558) (lf 3288473609)) (node (lf 4228309023) (lf 1035944469373550646) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401054597152) (lf 1103486373316771876) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359035) (lf 855785093665898508) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539944263818) (lf 15435874356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8412670172896167502018) (lf 7822338331533634011208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 130853695823920) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359079) (lf 114354578259990) (lf 3359079) (lf 3359079))) (node (node (lf 125355869642914) (lf 981879282806980652) (lf 125355869642914) (lf 125355869642914)) (node (lf 112163810721930) (lf 1130480481410842632) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007269) (lf 134706148212840) (lf 2007269) (lf 2007269)) (node (lf 11543863340) (lf 1044931877552914464) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1044957166320730144) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 7379562415175108132908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062963875027697860) (lf 1103492968507588616) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303956185273) (lf 74772696530952) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1155085) (lf 918844280247222279) (lf 8191291210914331230250) (lf 1155085)) (node (lf 3557187619) (lf 1035944469373550644) (lf 3557187619) (lf 3557187619)) (node (lf 16510599366) (lf 138002265882646) (lf 16510599366) (lf 16510599366)) (node (lf 3162395) (lf 909804095509020684) (lf 3162395) (lf 3162395))) (node (node (lf 14161240211) (lf 7527109337371195686940) (lf 8560289157077627813956) (lf 14161240211)) (node (lf 140750441922744) (lf 8043645209526441345082) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 1130507971215212582) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 891794094777614356) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 109964048269376) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 1117002666804592712) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307430383788) (lf 138001460691006) (lf 130307430383788) (lf 130307430383788)) (node (lf 3391859) (lf 1044949469739221014) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 116557292929076) (lf 792723700276658212) (lf 1089541)) (node (lf 1351104630041640972) (lf 9150539918246993887276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395977) (lf 134699569905676) (lf 53331750395977) (lf 53331750395977)) (node (lf 25636552766) (lf 882806691161735176) (lf 25636552766) (lf 25636552766))) (node (node (lf 7526974222789667537028) (lf 119856096428122) (lf 130853695586352) (lf 7526974222789667537028)) (node (lf 16711688377) (lf 918836583665713206) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 1103509462390210586) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 855760899175350284) (lf 3309861) (lf 3309861))) (node (node (lf 954848892909928580) (lf 8265060165114212745244) (lf 130857453813848) (lf 954848892909928580)) (node (lf 14161633475) (lf 9150611983537613340730) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130507971483648042) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 7305658332095684329492) (lf 3391829) (lf 3391829))) (node (node (lf 10625756967207516225564) (lf 119860458373196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57729796874249) (lf 9150566961834990714964) (lf 57729796874249) (lf 57729796874249)) (node (lf 974931) (lf 138004682801220) (lf 974931) (lf 974931)) (node (lf 3506557) (lf 828755800259641370) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074117765) (lf 112155286749195) (lf 7453250308979743342630) (lf 11074117765)) (node (lf 3288719399) (lf 119852807667764) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 138004682342412) (lf 5704933443) (lf 5704933443)) (node (lf 3350935) (lf 891787498916200456) (lf 3350935) (lf 3350935))) (node (node (lf 1302667) (lf 94568469331996) (lf 130855172767814) (lf 1302667)) (node (lf 1126002723126591642) (lf 1008916274136809526) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025195679) (lf 138002668584992) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 747674509863337996) (lf 3211569) (lf 3211569))) (node (node (lf 85232590831888008332066826) (lf 126455380754476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 954868681233039424) (lf 117111747289283) (lf 117111747289283)) (node (lf 8781695141208057757862) (lf 1130511270421233712) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3318163) (lf 7674755343157132083220) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 126458870415456) (lf 15235080355) (lf 15235080355)) (node (lf 1044945627757707400) (lf 1117012562409242714) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056403) (lf 134706147967050) (lf 2056403) (lf 2056403)) (node (lf 864776894657298443) (lf 891802890870751264) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 9740205138888510980100) (lf 136348770959414) (lf 891803991590617126) (lf 9740205138888510980100)) (node (lf 4362477615) (lf 954873077803057204) (lf 4362477615) (lf 4362477615)) (node (lf 12544308436063486623812) (lf 1103496267847827476) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326221) (lf 6051198665889813790732) (lf 3326221) (lf 3326221))) (node (node (lf 5436219409) (lf 7527046286976412385308) (lf 8560226103384309628990) (lf 5436219409)) (node (lf 864796144299262110) (lf 1026940568519524406) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17181712606) (lf 1103490771363348516) (lf 17181712606) (lf 17181712606)) (node (lf 3244351) (lf 130854232883212) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236565) (lf 12885426230) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 9150503904843137646664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659657) (lf 134703329247300) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211625) (lf 101166478606358) (lf 3211625) (lf 3211625))) (node (node (lf 1368103) (lf 1116987273641361452) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1130488177992351752) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 6272523563778688778248) (lf 8121147495) (lf 8121147495)) (node (lf 1105974) (lf 999903577189629984) (lf 1105974) (lf 1105974))))) (node (node (node (node (lf 1597573) (lf 1138794) (lf 828755800930730020) (lf 1597573)) (node (lf 102816082649251) (lf 9150449846254446313516) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062963875027648652) (lf 134699301928968) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1121531563521933496) (lf 7010501413119470108680) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 42334217805837) (lf 112157300195339) (lf 855780692129726512) (lf 42334217805837)) (node (lf 12550824083) (lf 1026940568519524404) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 134705744510998) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 6051225687487578062860) (lf 3375389) (lf 3375389))) (node (node (lf 46732801122323) (lf 7379562406379015110684) (lf 1071971073811677254) (lf 46732801122323)) (node (lf 4765294659) (lf 9150449853951027707962) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 1130512369261789222) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162443) (lf 6272586620770541846548) (lf 3162443) (lf 3162443))) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 8486484170782192386124) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040902830) (lf 138004682752062) (lf 16040902830) (lf 16040902830)) (node (lf 3408249) (lf 765696601867157530) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630585349) (lf 123154631229492) (lf 8191210142822503530532) (lf 4630585349)) (node (lf 95119232770189) (lf 981879283881033772) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 1130496974353940492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018049) (lf 130854232850440) (lf 17249018049) (lf 17249018049))) (node (node (lf 253969) (lf 1117012563684425818) (lf 909831590682116158) (lf 253969)) (node (lf 34638576050203) (lf 1035930175722176566) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868826) (lf 137999849668640) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260711) (lf 76971719786508) (lf 3260711) (lf 3260711))) (node (node (lf 10256632915856606773254) (lf 9150593952646429409308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 46734412128323) (lf 900825485704495168) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608643271) (lf 1130512369530224682) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 7674638249566820237332) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 9150593983432754987092) (lf 128106595147973) (lf 128106595147973)) (node (lf 679987) (lf 134703462678598) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 855785094605422618) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 119855827861558) (lf 882806693175001126) (lf 13221798021)) (node (lf 4228243495) (lf 136347495350324) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1103472078591655956) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 909801897425715208) (lf 3383707) (lf 3383707))) (node (node (lf 1433759) (lf 105563585773596) (lf 15973417048) (lf 1433759)) (node (lf 35738356244527) (lf 981896874993221686) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 138004279394336) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 765688908372852748) (lf 3375413) (lf 3375413))) (node (node (lf 102814874558611) (lf 12482723892) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840344261) (lf 981890278997311552) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 1130514568956166192) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 1071984264595963924) (lf 3490145) (lf 3490145))) (node (node (lf 1351717) (lf 15301689444) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 9150621011627589025888) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 1103509466014089296) (lf 1728691) (lf 1728691)) (node (lf 981870486713761803) (lf 101166210138144) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 13490004101) (lf 981886982677020730) (lf 999890383050309670) (lf 13490004101)) (node (lf 4362477585) (lf 109958276907060) (lf 4362477585) (lf 4362477585)) (node (lf 12544308436063486509076) (lf 1103509461987557396) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260687) (lf 828743704692031500) (lf 3260687) (lf 3260687))) (node (node (lf 11879456905) (lf 900805692213329948) (lf 7674737355146901635140) (lf 11879456905)) (node (lf 105565935485086) (lf 1026943867054456886) (lf 105565935485086) (lf 105565935485086)) (node (lf 6913040483) (lf 1103496268921569316) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7305793435686459179020) (lf 3408193) (lf 3408193))) (node (node (lf 1279039888305635340) (lf 14630469686) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027628456416746422278) (lf 954873079279550536) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080093924) (lf 134704134553680) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441003) (lf 936853181466918934) (lf 3441003) (lf 3441003))) (node (node (lf 10847144912192639614982) (lf 918828887084285996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920104516) (lf 1130493675550572552) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7986798647) (lf 7305541231908302716936) (lf 7986798647) (lf 7986798647)) (node (lf 12886007872) (lf 107758045659168) (lf 12886007872) (lf 12886007872)))))))
set_option maxRecDepth 524288 in
private def p33545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35cc0458255029a06440d581a71bd6328465c8ce123d20194079922a829b188c0a6826f06010536670922105f6090c6b98d85185203bc11f8d4d1a62071403391cf02ea47b465c805723be023c05b8255011608a431191f505f20c0c14091ef0daa378c3238411081619143628db71bb2085401f8321029a005290bd2170d7136168e7817523da32e46c2814119c205dc6415241833604e28e7d1cf19c1488e2bb81f0a39f488c1378d3100ce488417d82431ae603cc8fa862305f20c0c0d98ca10d52473c91ec6470d1604ea918c7a90d71488691080d72481488662b82fb247633840738265010e48f46a692312482036c0d581a71bd6328465c806523d247d491080cd04b60814698524185f648ec1328623248148c617d923b04ca188c9189241a41e0bf2918cc5705f63384017921f197205e491e8d4d0c52093c0e58d3104b6019c01980e723ea021c31081ab07e637ac6508dd923d204342569230a47f1eac34c523d98ae0bec91d8ce101ce47d413280870452188c310823b044e342c01780330086487c65c8179014219b43238697247a0bf40d583f31bd632846ec810d095a055a91ec2fb241e48ee3148623049a0944049826b24730734113517d87ea18848cf840d081637246db8de300d2108c18f8393246a37ac26e84df22f948de3d48710a46b108c034819f019a48ce33e864d0e2a0dfa918c157019a1a64917c7ab0cf50bee17d8d84a45b191c913c6a9036948860868065244d48360d980cd23e21aa28f6c6230c4205be048816e886747b40bc808f18ad0bee311843305f635cc18682fd01a60a1a17dd20d1a9a0bec1158d0b045a315c2198ce1244230a403180f323ea095404592230356069c6f58ca1197247a4915c10d24530334913c67d244b1934347813aa447188c180522180ae023c07c81ed016a00bc0a08189243f069c8e5443385f648346a6808b0c46035406c80df04a609bc1328d311ae60714115822d1a16315c02b80b502ea0be41818ce1086630a40f68141005e472c0c4443381e647d403381b30d521ab4323864d0cf21ae433280cd03fa01ec039853706fa10cc01f8dc91bc645b46db521d8d221e1c35f521b827201cc90cc68b242f1ea433052158d561a163d58684a4270fd41f452118f7a1e52907c30d1b09483631181f5812607d2905c0f51bc5482620583f0a39f041c08691cea40f02541f952058d2607140fd92038caa1b02900d19f093147fe3df91fd8f621df28fdc6c1019a195434041f584d6088a0f7c1ef003a07d28fcc1c503f547de0cd8ca0a3eb065465051f38502033436a91f18f5219e28f7c62101ee0a0436a86470cf20334210842323cd47b60ba817702f2320c62b91eb80aa02d28f4c621085610a48f3cdc9233e37625f5c62301b6037418042fb85f62fac2ea85cd05b64794137895b229a157c2aa856512ad4796311830123c706ac8bd51e1a3b2342a8bdc5d722f5477e31191dd81a6035418051db80da09bc8ecc1cb0409475e036826f0396081a3c7c5a70cbb19743c751d58c5217542e2805100a614ca8e9c5f50c6e18268a58608a3a3014c8b551cfa39632e28e6c5fb0f7718dc32fc7bb0cbe1eb63d68624a397188c31091c9812205ca8a6c5f52299471e2eb85cd09290bee31182f9056e361217cc2fb01be0be28e2c5f106ba120a8e1c1d503ae17828e0c79d0cbe1eec8dfc5f50c711b863d886e0a36f189427691b70f5d46f60e880348cb31d2432c87bf237717f431c46e98f7a1ba28dcc4e90e6e46de3d8875aa36b17c422e8131090946ce3dd87bd0dbd463e15286e38c4a463c371460d8bca18328d8c63f0bda180c15b861c8f331e642e047398f461ce28d7c7350e8f1ef43a3476f8c460b4c16a829d0441196e3d186e288b702a40c543238c4a1eb43d9865f0cb61d1c3b78767095e146c28e85b70646012c29e81c108b546b6134822088b7115422d834d002a1c243d48644a35718d42d287bb0f7a1e228d4c4e90f421e8c3ae51a78bde120a8d2c1cf039a0b5a8d1c2d305ae024c0e6826b0441468619883eca33f025419883f297532ea42b0856b17592ea65d58565175146668cc8e63073a395a8ccd1991cce0e8472a519d8c7a161216bc62305ad466e301861ea3330ecc1cd8e58871f01bc302838ea32f1c5c8cac7870d21464e1c785458a7e15142f045218bce14848c8c6250ece463e3d187b283a3073c0e885e089231814248918d80de0e3a8c5c6030c3146262e785db0925461e300861ea30b1324276518380d60f3c041518180d603fc041517f80d60f34041517d86fe10fc38887a90e590fb604a83eca2f717342494497892e174424851798c4e13ea8bbc4f10c6145d6228917381a613728b8cc19095a308a8b7c493092218148b65167812a0cac8b3516d80de0ef4194838ea2d701ac08083cb010545a603583c5071d459e20383eca2cb0f1422851638c4a0c1c3d787b10dfd45861f184af22bf18943a3915d8f7a1eb28adc3e30b1945662f2860b0a3a1e7c3b2c7b10ec9455e11991558c4a1b443c887b4a2a71654318515187c612d28a7c44701c14536305863722971e748a4c7bd0f75451e08b816ca28b176c2e885590aa6450e1388204a28317942fc860c88c711842318034a27f09ec2d6513d83a609a4106513b84f608ca304c5e50c1144e621c843d174d) (ReplayFast.packedGroup 6 0x1c543cd867d0322037c031808b04ba0334328c0ed26350e1e17d87150f3619f40d3819100c6496c6738cf1197a022c12e80ed01990bee06f80db070e19448ec80d700c601c43108cfd233e0fcc67c831d06560bec1bf4ce7a606496c6734651870e4c0c33781a70322037c06d80d70c42081401983f319aa363c6a0808b0ca1496e06f80db23b10e1e06f80db00c6496c9508537070e47842a791d919f1478606f80db23c14a8606f80db041a16840e58d0aa4b70234981866f034e064406f925b0b42023498180630a6e0e1c2a78d8d19a2194469f525b9b3e33846a6865184ba4882062c66f00e2194406280ed24ee3312062c0c503224a8492ac25f2437018c92a87570d8207ec00780052435194606281a90322037c06b80630c464a8412f865125ce49543ab86c123f207ec92d8d46a4ab018c334869324a91946950825f018a064406f806301da039461c929f261a317466081090ca247e2973d2a104be03140c880df00c64b9c3c3867f0d7e07ec100800b0a6e03342d091e8a5cf031498e52a1818a069c0c880632542332407692e700e54c7e310862305c22ae298ec6910322018c09e531b8b3a3382062c0c50cdd4b2606980df05194a26175887a8cdf037c96440c5834e037c06b80630c42188c15792a1199203b403986610cc61ea43d586790d1619bc94480c504ae096c6a98d37254a4c341138229188a00bc050817502e14a260d3819100c64a24635810902754c6621480cca513069c66480ed035236640c880d700c61884311929f021e31140b8808702ea0334214842508564a246c753179aa60abc6485315821a066c04582bf055e055497a9239a49e1a6a366c7570d9933ae3118ceb1a6a024c91c5313a62632e2980c1cd26014c4e15f8d4c8e1b1e6c3865311839a093238dc6fd0e354c3e186828ca61b023c311823d04454c2e9658d30a4934924066530980ae08fc983c1cd03d94c1633d80cca607024c97153018c46024c11d8224a5ff05d40d952fda50606ca97dc2bf02a94be603180e5014201d497bc6650ce14bd60868138a58f01b496352f381160852968d2d101994b162f292c4a5e3099412552efa396043c0c752e38c464b8a976c11b02851bc63d886f0a5d7018c0768195036604e4974d24f0d5919de39986fd0ced4b9e33087a90d1604f233ac6cd0eae19d2972c2630519499e04780fb0486499a971c1d304d2089a970c26304094b7e30592dd8c4a1e7c3d887aea5b706cc96cd2250d594b5e2e685d7091d4b560668cf599ea01d2969c01b009a063c0b852d18f0e19fa967c62702820c5a966c59d19714b2e133859ca593167465052c784c64762962c5f50c154b0e27d84dc8e931ec43a447a18f461e82340c68101994ae6311899325720bac4c352c184e6053239bc7b10e6d4afe2f5829505494ae6311899312e24ae495ec29505854aee2fe8636a5731bd438387c70c6e17f44c352b18606188c56792b0a56b188c95a52b78c4628541708a1ca56b2c74567c2eb05c22b3a959c59d0aa94ac61718ac0a55f0864364879b0d7a4ab692c92ab8a6e1662954c29505454a96048862325494a9e0d38300a54b0894111802f01be472a951c10f02e54a7e04886210c464a7a950c0910c42188c01c803b188a31ac94fc10f030a05c294ec29b05d60b0a8b8d17117ed4a6e12a82571a194a66215842924f94a5e07c8682a52b09cc2ce51eb821e487a62dc0d301ae47aa61ad29518b630bc0bb8c3498b705f40bc8c5aa52b3174652817b18714a4e31182b705f14a460a6827323c94a3e66a8195192d49d693a8c850326321a917c0cd245e1b1a946c03900e54a2e3108d41233e34fa944c62107e249e41fa92878072028a942c79b0d794a0e35686658f361992939c06724e54a060798cbea4ff019409d527d9a46467c68f524b80ca492a93dc0f701991bbe3de86eea4f3188404a919f07e231242058dbca4ef03cc0778bfaa4eb06540cd8ca4a4e700ec03952718f5619ba8aec5c10c4a45743ca526f8cbe18e2936c5e50cbe46fa935d1490ec548462e092110ec549a607e926780ae02d2932c06724b1498e0c98179019a028c924c6790f5219b2341c08f009a02d232bc04d009e063232ac71b019a195c34146478d721b0432386550cc21c64924464d8c9a498633e80cca4bf033433c867d0c8e193433087152493492403b525d8f361c5292dc1bf044d49660e281fca413023c3109208870f0c941c35257a33e370a92ac073000604e2929c05123051b5e3d586d6a4a30254070524da49a0332927c79b0d1d4936347879b0cf9492e066867d0c9a1a3c09f46dd8caa1b72924c0070701491e044808b195949163d4868aa4570194915522180ca00f407691f180e636160668cf5a3e219825ffc26f0dab01b4102469d8f0e1a7217dccf517fe0e6467c414d8c52188c17d9221011e053436a826f1b0a092c0e98226a4870ef41b9520f8386022c208840b1b6e37640258321002947d629b8386a3df188c18682f8a39f0f1c24a46d58daa47d467046d58daa35cc6c2c623241e0be2328c6bf0ca21a4409c46d5829a34c4910808f05f608a4314862304ea092c1358227005e487c65c80891b0a1b540798ce09b0b188c1359221011e089c01291df23d203840d58dea8dab095c033862323e60c0c17c414da4420bec11f82431a9a)) (q (ReplayFast.packedGroup 6 0xb7c0c880df1afa06ac0a78c590562339c1c3cd9f057e32840318710856306ac10280c505be4c0c923819100c63254158810d070d31669818d3f19ce3532624cc4904ba36346738d9e98934c0c69b8d3f19ce4cba158cc951a7e363408692fa829f312496c8ce105be4c0c1028d4d0562031492380d300c605e4065814f02a2188c8f3843318ae10841f283df0452090c6f18b2d042e342c90786c90f36192a624cd7d03560b7c9818c4918b2322e9978d9e98b335f40d58c49018a0b7c98192470322018c066867b0cfa1eac3cd86c70d1e33840a7815102ea0ac406282df2606491c0c8817702f24ca462c8c3124ce322a624c175040a0ac406282df2606491c0c880df19ce334464a8d3f1b1a05e412e8c4924ce488467c4d7d818a06b40a682b105be03140d691ef040a037c6738d7ca64b037c310859d23d2370c8ec9324a3cf18848f352878c4236346cc919f095a363a91ed28b095a351a102c20503564cb2102c205250d322e6478c311916316c0e1923ca653018c09d420585be4c0c96c8d4d25b24cc406282df2606491c994819100c64cbc066867b0f561b1c15f8205042a08a499a420585be037c06d81bf04094cd6158933381a6037c1455331818a32e2997c25d1a994cb61bd92d6a65700fc1cc8074a6534b641bd82df260603140c8806308464c8465c8d4d029a378c9048d9f18ae0afc6708ca102f21c42993c3f31a810ac615880df0b3a35ca48ac17912294c8e12e82bf0022004c0ad83e704310ac606f859d0561497e031925e85634c8c67042ab85620aac8ae5325a33e374a991c2df01be16740a6862706324c8c98180c50c52188c6cf8cb91a9a4c6c12581cb05be037c06d8204a647037c2ce8d9f04f6188c4c580df0b3a031416f930326254c866e484271bb14c7e33c80cca63b48246c7531b860a0afc507530b85f6096469b52f5a48e32b4973c1c523f535b66b685411ab54b6e31084290856363c8cf8d8ca59b34c412f8d9ea4af495c6e951fba3f607f2337c2e303f50b7e16f866ea543037c96647978f621e5c2e0528781be16746cf42df85be037c98d525b8c4649561708974a47b08a410a51e385c64c7a65ec6210c462b241758b1685bf478c16f4c63821a04ea37bc06324b50b7e16f80ed018a06440318cbd0dee34146318cb11aa6043497a92eb0d1605d40bc87a9250e3114330807524ce00f46784c638dee32f40c880ed24a91bde65e80c505be03b40c880df00c632a468b810d25ea48f4975868f187a05d40bb879b18c61bdc62d92a11a1a09746c2c2bf05e132f616f8d8519794b6606f859ca54308a4031930d047e34446728259007a0a0403992998cca1b6291ec0c51952022416f80ed0322037c06b80630c4605e40d987110d5e0afc3c38d0d0ce6088c114803901411c4608680890e21361606280ed0322018c1578cb1021a3614900c17525b5361606282af19620224076819101a6035c03192872542364c91e8037007200f401f8c4519e2361c05a80b724ce08a420693171b1e095c21091f285bf03b4062819101a6035c031862306060b7c17c9201055e32c40449299250e4a846c9923d006e00e401e803f188a33c46c380b724ce103498b8d8f04ae10846c2807aa47b0314658810d01da0644031923ca5434a1c0628cb1021a03b40c88063254248f603a923d0cc14a8606980d7006e00e401f8c452542361a943c39125b2364c9438d87075e365a96cc3b51b2d4a1e0628cb1021a0224076819101a6018c09d868b0f5219b435492d9036a137c22583f508224a1c62252d981a6035c0bb817918d6311402a92a1882202da94cc0c50c460be41578cb1021a03b40c8806302ea4a6496c81b4a53303140c5862305f20abc658810d0322018c09d868b0f5219849468d970722137c06984e71b260ebc22584111b0d4a36076922580c601ea900c3030c460b7c17c82e31a2d1c460aa8387a44a1a6a16fc30301da03140c8806305be1c44654808925ea1a2c34887a90f0e198433f8387019a4804672925b807a01ca900c0ed01a6035c0318073006e00e461e9267016a344411f929a870f0e1c69581ab1a2e0c149858d108e2303140c880d301be3414388828d195d1c460c88d050e2203b403192f50d161ea433092c9251a310a682c0ed04ae486a675c5370b410b7e16f80c503161c4603181910e224bd434587a90cc21a443c386bf01da064406f8063243601cc12b825b000a00f467581ff261a14dc2d08d4c8e2303b4062819101be486c12b825b195e4c3465642df818a062c0ba80ed0322035c03186211952022408692f50d161a4434787a90f0e1e6c330867f0d3605540ab82df1a46467c1f89209081a347c6938d1b073e00fc03a42df811206442568d2b0356345c95882df07ca0332328c6210b9a175c045808d2402350217dc25d04aa354a106c0df0ca1031633780c50352069c0c880df01b6035c031862105f634ac6cc8cdb260603b46a3808b04ba496c682803d244201cc33087a90e2247646e9919f07e6370c019831d065608346d7853707320e0a8ecc0df084e370c6f58ce78a9e168217dc2fb018a32f606f859d1a610e1e310929885f7037c17d859d23d10bee0d3806305f61c443d48661070e00f465e8ce7199132f61c3803d05f61c443d486612606018c65e8cc119cf03b40394cbd85f6) (ReplayFast.packedGroup 6 0x4b2c32292090882093418c891507be284413d8b10922b052c0c586231aae310c66283991229191604480631a4e36a40e2803f073201dc33087a90c8a00540868c98841b0254310815307e60cac06284dd07e202240a586231b6e45f41068de307321104670818b1229221604a862107e60cac01383f10c52098c8f080e101f6107a1efc3a3073236b210bc225033a054c96b807b042e36e41ef8dd9110309c467343df992e097490d8d22842f054c11292d70c42031426e84df057e09740ce80890c4610841ef83e5165a22044428dbd255e318c6f1868b0d2211143d4878719c2038435486cb04c606ec10b827b1ae536f63118dbd2596328469882af158136f616d86270c464ac418c8b1c80f7188406284dd09be0674031837b084e4c846de859d19aa099c6af830500f64a0c0dd52d7844a0974044819d00c6033433e879b0d1e318c95792d698c7018c6318ca0a5c7098c2ce52d7844a0974044819d00c6033433e879b0d1e4bec0e282051afa328267ac06319e908160ce8089040936f61d18dd09a8b4abc6ec477d8efa1ec43df8634844b06740a980890c42188c96b83dd012a0fc41f983f500660cac6a2891f19fa089411491e70c42467c2118db7041a36f401f92f70149247e04a862107e60cac06284dd07e20f7416d814b0c4e4a2c69d8423073235346a192090b3a110461f818b04ce330418c81791a6a0c1448f4d458c4202541f9832b233e0b6c0318d4525c633f496680cd0cf21ea43308dbc9a8b188404a83f3063a0f74031928b1a8a1c543cd867d019a094c2ce932ea61b318c6474d4580c60dfc1d18d44a5f7018c6318c8ca5d7018c98b813d19214b9e310862709ba038408184faa5af4a1c3118d4d1bb2024c9718d3125ae0f9465092b1021a0abc6708ac102a24baa96bcd4d01264b8c69882db259a0674044820519414a1e94392af84e21672943c19d2596498c1c38d0d24cf323c90dc2af2435498e12c825f1a21497e0ce8089070e34341028c8e9a7f018c3118d1f1a7e024c1368227037e07f291ec3871a81081608682af2495054e0a982051bd5483e130930ca3c302543108103241e0fca102c621040a467c96b4dc3829a367a6dec0631b924cac6db4daf80720292102c4ad1bb2054e04480630c42054c1028dbd012a467c67e83f31b86351c1958daf007e0e648f08ddd24123144072859d04a6099c1388d691a5608b40e2821500ee199436451e18112018c07884230b3a094c1398d99033a4b526dec20502a602240318dd30b3a094c133827104e609b46b48d2b1b32351c07781c5033a35f41f292ae9afb018c6be464d8842018c192864c9a37018c326c39f0701192e31180c506010816102842d0b3a09b4138826704a60364256819f011218846de919f07e2482420383f3063a478491a80630b3214dc326864b1a3d1936031842b0c9a346a91ac0ef01ca310a68dc0630e2a1af41c0839924b2346a8f0c4ad033e0224031814f251634ec0728039085648d26dec26d04e2099c12980631a82357c69180ef0c9707142cc8537099e47ea102c59d04e6094c06c84ad0c4208149438d8f1b260fcc18e864a840b1674138826704a60364256819f0112188410291e1233e0fcc18e832b255636f291ac39925a936f60cf8089246a358c6de8da901de10ac1cc925ea46b067c044806301e2109432592e71a3d47860318dcd1a4603c421281c51afb4aac8fd42058b3a09b406e84ad033e081216fc6230126089c01282de966731341268433845a4c6a16fc6290c46024c111822701c207346be420585be4a2a0a9c153040a09cc8f08d98840b031431191e1060236620a9c15102a602240318b33086610b42ce825304ce09cc13682051a6e4b6c6a980e5007208b492480a0a41f009c0704433966602243108629241e02541f883f3063a0cac20f80970b3a094c139820508664a1a907cb33095a03143118d8f23df09cc1804b33895a188431182bf16660094010802701ba089c99351e1857e0e1c6a34b33857e2ccc1c3923c9afb03f41284cfd8c46024c1368227006618841f94cf58a6e47ea599c2bf02a60b7e21584ad0112018c31082df085a0e1c6a08cc1029e02541f880ed00720fd4931871184a616721c3c26d0b390b7e21584ad0112031431086290c460b7c04a83f107e600cc18e832b083e025c1c3864b029e09b4113464b811210ce078839f24690e1e311825304b2038411380fb1a690b7e031862319aa35046e680ed01264b8c1368227073e348c0e6825f19fa033401e8cf4841b315c9048de2840b36646c98c45095a4c720a7cd47187e350c25692091a81031610682df018a037c102814f1966339c998414f83221c440d592d9029e0e1c6be414fa5b21c440d5814f040a031416f9303248e064403186210c4647bc2198ca11b3e043415f8b3302b61a6c67091e70f3605e421083e10c96315c6f18b2b241e4782219d1ef25b2037c16f82050e2206ac624814f018a4c0c923819101a6018c066867b0f561a643638432a443001c03a51efa5b235f616f8cf9a6063532388c2df0e224b6406f8205029a3122388d2d905be0814992814f018a4c0c923819100c603340a6867b0f561b1c34c924703221c440ac8d4d057e367a388c19101a63534219cce11b3e10cc15f822902b6003c10a42b1993a12b464b414f840a))) (q (q (ReplayFast.packedGroup 6 0x192e8f18cbc87e722140a983f30c9635ca388c3051979192e31086271b860c64670830513390fce1c392871a6d0b7e6b18d3504da0b7a106c20d029a0834139864a841b28446e18c49142201dc94d808900c60fcc442820d26064c2c066867b0f561b1c34c81530c42188c15f887f02b60564007810b02ea0854114822d0456378c6418c571a16016c3884c49a536022403183f3110a0834981930b019a19f43cd868f25f52846957820c923f45b46c348f380061c8603180728e2303f405a420d841a4a6c966808900c6495a106d29b110a022410682fb0e221c845088d168e43022403180cd0cf61eac363869907e6054c3108623057e21fc0ad8159001e05d410a8229045a08ac6be8c488e2301dc94d8089110a083417d8a111a4d083610683871a6d0836479929b041a0fcc12c83872516343463183910112018c066867b0f561c840a9859d0b32035467a844d0026484a106c20d0e22221417d83f302a6022403186210c46033433d87ab0d321b1c48f8d17057e21fc0ad8159001e05d410a8229045a08ac624cc3d24d2339248fc67d0f361af403192ac8e2301dc0a986210c4624546c9420d82a60224031862111e60e1c3888d37033a0334631867b07220e643d58d3b0d321c848b3820d0b3a48f406a83e907ea1132479c3f300ee188c6938d431b26097c049826d044606741148d1e87e74a444428d73255e22146a9819d0112018c9318ce680ef054c310862300ee108c21091e707e64a5448f919f1b1e348c4799286923f108c21091e71b7a054c31086231b1a36e467e8915123d23ce64b82bf01770abc55c40779892053462480772606322c044806302a623cc6e1819d019a19ec3d587210d8e1a6433c87a90cc2316203bd29b1892370c68d809318924b340448063019a19e43d4866111e633ac8f380bb1b6e01da05dc08900c6033433d87ab0e421a640a98037000e000c01c83e902ae347c62b83f502ea08a405d4d1b98924b3468d4d1f8112018c0a991e323e5346e0448063019a19ec3d587210d8e1a6433c87a90cc23124479815318b3052c8f38d4d26264c8c62c843907d133ae4428c491ae5339e0668d110cfa1e6c34792ea9893031431191ef255e4a6c4798c490112339c68b838704ae284469b4ce78112018c4798c4904b2033433d87ab0e421a6433c87a90cc2054c310859919ce0afc62c815b0022003c21c8cf507d249f2673c8f30b3214dc2ce826d0112018c066867d0f361af469f8c630a820edc6a54c49910a02246a98d5b033a0e1c4408d351a22498c508c1c51af923ce479814d11e647dc4798a1126063122508c8f30112018c9668a1123ee0332508c67d0f361c5468f48f3a52a4abc479819d142123ce1cf88850112018c47982fb17d123ce44288f319ce498c12b8d1699cf0e7c0448063019a318c67e826d19d6346a631c0891a1a4aac6d148f3910a354c69a8cfd11e531266458c4898b3054c04480631b5931261cf808900c6033433d87ab0d3219e43d4866102a6052c03b80031b864c4c0ad4915857e263a479c39f110a0224031926319ce0332442c0c524ea01b413188f3110a31642ce8dc323d2054c06286210c4637ac15f887f25cd221648a826306f6109c44291e125964c82442c8851b992456211842123ce22044428db891e723cc93a826323ca245493a82630112018c62480cd0cfa1e6c34792af18c54bee031930ca5af4ba40dd529b833a066c6494d1b8cfa1e6c38a867b0f561a643268d1b041a363a93ac0c50c46086493a4cc7818a099431182fd061a331a8fcc25b23f149d66f48153018a18840ce92752536137496584df23c6318c3458ce10f522faa94dd2cb23d237aa93cc7130f561c8293ac19d0112018c96592cd24af033433e879b0d1e318a910c09304c203828bec09507e1347e031839f1a3d37a69658dc29b7b1884212842124ad36de1da8de89b5b056c00180749b5303ec0704da380c6033433c87a90cc201dc00291fa9a3f0dfc18e83250d723762596c0631659339e031867b0cfa1eac3cd86990e2a0dfc106c19d02a60224008832502b60afc91e4153818a08340a980e301da03bc0728cc9198a30e4132808f0449054e0a98ce704de4792673c153122a08346c688811b3d2fae35481ba843309941804153841a370c94a8153041a188406284dd2596245426f80891a2e36346a98cc9233e0e1c94d81931b1e324c69b8beb07ca04340e293290d161a443d487870d521b2c0da815104312fae106808900c6324c086819b24512fa606686790cfa1ea43cd86610e2a2cb6910837e94230e7c21180630b3a094c139826d1a6e345c0e28a1106fe0c7419286b91b1d284638c87570d824aac0fe491586f6471a479c14b24e91b1607d83228d731884903422597d60382106c20d01da03bc1128cc4864701b413180e0844b4b2c67042179a9a483c62b420d844a097415f821707ba083419183f3a55e479a191c0950c42054c1f9832b233e368c5f4831d07e20fd41ee820f098e02240a586290c46347c48a92cb1ab60c8c93c8097045a0934668818b02f223ca191c1c5007e018c1d580770cc2198c3d487ab0d721b1438581fd04320d3c2828561064524561ee91e6841b4b5c0a98217044a0afc12e8423041a4abc322c0950c420fcc195831d018a13741f882bf041e0b6c31386290c46) (ReplayFast.packedGroup 6 0x10ce31084dd09be189c18c92630c4634d4660830501e6192c2198b1d07ca497a219c19d011205440dc86af0f0e19fc06683e5159d0ac6033819d011218a4311824d031610cc15f81c510fe213c1588c39045a03a450a821507ca48ba158c2bf109e188c18280f326362c7411683e5056121fe15f86210c46331462180e702f2246c48c83e50d3308146484433833a02243108d35187e33040bc80e9060a06e449289210d5e0f94968414f8cfe033209fc0670c4e026418c9263033a02243118433029e0afc34c8a11095a336c18280f3163a0f94066867f0f0e1be409f8d848d3335a4341c4ad0c95053e04b8627063210b469a8cc1029e1c42219c6290c4609340c58683057e1a6442784ad19b610cc628484f8c42188c58b8a13060a08b461c46998c42188c6628c431ad205e425689188d07188469a8c3f1982351c0bc8305095a24820a9c1531a1a0afc04c8d110c42189c3118319197e0c1458b84ad258634aa33dc42124f50af62ac85988563081461841538132054c93186210c4e0c6415e92c301f2019c0ce808905f60afc0e2884f0cf61eac34c86c7042a08a4341817502b2055408682b0909f1b2c6b18cd71bba03cc98c46cb8842033407b80f519890bee31384f90c4234d46608d471a860c1425684e516b10af6313809906321884314841b03164b0c314824d0c42189c31184f9057a0afc44284ad12322cac5988b171426027c0d88c38857b189c27c8d35187e33046a38d4307f20c142728b4682a7008c60282bf0c42189c961884e81330264950815305f6370a0a9c2fb1bb20bec0a9809901be035c2ea85cd0c460af411380331226188c04c80df01ae0af4113920f2602173417d81530b8a1754313862907e2106c36585550a5e1864425cde318ae37c41fc8ba8857b026417d92cd02a6034c06d83f110960f1415e818b1a9a0afc3118d3119c2315c65082af02f22412425c3f101a6036c43f804d0caa242c15f85d50b9a155431486231a6232846f882af157e212c20b856707822ad2489c3f10d9615548b4420d895a0832485cd4319823434647842101ea081243fc6290c46106c0c5890b057e212c48982af1a4e32fc43f8c3c9227188c6438c9910fe30c2485cd431982343461f8c8f07f205e4157890a910b188c6288cdb1bba21fe0bc83f9122d213e31384f9004618843119171184630745fd84e51661212e310862315822ae41f18ab682a74b2c6e1884b01324b2c06980db0b9a17542ae80230c42188c6148d31194237240a982af1be214e455f8af926260544907818b121d212e04c92cb259a064499080891a6232846f18ce1055e043407a924a81330bec04c83f08d9703fc012801d0cab0f1c04140998132024c3118261044e0094319c0ff01c10f9e08180e085f70264130859c818b4924052409981324b2c94d8cb88133491c9658cb905f6370c6ec80c507e203fc04c8d31055e328209fc4ad05620abc6954099857e1884311884b109e2ae456083e519420f9c0868d31038a081409f86910d1e1e1c3cd864f0d961a6c00a821502aa00dc04c822902ea02d462b43f3920a0b8c48943f1804630a217dd2cb1a990af60268082842f18cc15e83f2841b37ac31384f91bc6188431182bf166213946704153879e16048ea8082818b031412e825b1a2d03161068d3680ef099c146402380464b0431180c50602008e03b8217196218843118091018a05cc011802f02a6345c8a18dc282a7085c6498153032a33220a9c153042e01dc6498cb10c42188c04880c502e6043c63582fb24e619843d4868b020e4ca210bc621042e467c8e3421787e2085c3108623012203140b9810f00e2050a322c30503650fc695783f10342065c64343f182a6191404880c505f6188431181730b3a09b4083926300c60fc46868c8d1a46022c09d86910f0e19fc32a80cc87e3166431080c502a6191404882fb0c4605cc2ce826d020e498c031853724ce496404581c50d8233d43ab869307e219560a980772572189c1f2887e8c8b498c03b8caf195203bc64281a124350fce255915c85f703b40778cc485bf0bec9858d3482a74b2c6e192cb018a0b7c1318153042d0b7e96592cd018a18843118217012205cc0a9810704c2018c6508d4d1a620684157920505bd054e310862302a50fc61128c9687bf089469842df9a62018c6508225855e04e210bc0771971083612f8d0c82a702448f681730046043c07080fb031d02ee91b866080f7018c04686550c9901de062807701c601ec05d9235011e05341398224817701ec03b80ed198d01ee03d8dc30c4618840a9891500ee03bc03d8d7300ee039410b807b80ee03c40778153018a188431192cb05be24546a9407780ee053494a8077910a054c31086270c460fcc03b8d7300f60afc18c8ce1060a2c5a03dcd9f00ef4abc05d83f3041a0324065806300ee01ec68b8d8d19260434994868b0d221ea43c386610d7e01cc92c803f0a6e247a03dc3f3057e188c0a98621131d01de05d8c4907e608340a9814b018a1884213842b00ee36646c784dd19920254904916707e211040c58c4507be05e44954077841a10ac2138077110a054c15f8c590c8a01ea62cc20f0c4218a43118dd324120934628822d142502ee1f9807702a618843118d93255e0afc69380bb193131264428d5302a62846313887f8632)) (q (ReplayFast.packedGroup 6 0xc841bf421580da03841388215078a4c8233dc09923da05d40a9930305be0f940d08065011a19ec0798305241919ee04c86210c4602440b9802f02a635cc33cc06d22850f96046815326060b7c04c86790d92109c1f2467980d20f9664a88811941085e0468023181249dc5fa8bfb00ca0684182821717e604241f281a9184610a491443e580462fd403283dfa40247b210bc023180a30245f386210c52188c94f810f17de09348e5822d256e286c0d48a0f0b0e085c611420d82a60264011820d07ca324c6068d8f1a2e33246a981950d32050404680f304ae31ac08483df23da06a46cc92db24510f7e2eb8d971992345c12b8023181a01ac0ca820d0b9a05d40c780f90106192c1ef8d928c9703cc046867b09ce48b433c43e58132083431381530632008c2e285d707ca30646918d5f251e335464b869902820abc079830518e61af434584851ba21ea456386a908ea06ec6d284e722d637321f2c0990c4e054c18c864b24c6052c95c820d011a0f9436481a10cfa034c0718711019919f604c81530b9a189c18c864b02964ae41f286c102821a6403583e30b8a020c1c8867d079e186415c467d841a498c04686c903421b2c33c867d0f521e6c396868f0e2206a438a81750df204246348c7918f631f4270843f01e6317238ac1a1041a0244310862302e2041c09d4711841a0244310862323da05cc0ba81070df11b2e04686cb019a358c0798cd68df3068433c867d0f521e6c354868f02720abc6888cbf25021912364cc871922065c0798305019a19e43d486a9037606cc64d84e302ea32740d491ec8d83192c0a592b907ca0234931820d0122008c31086231806302493b8bf517f60abc0d08305019a19e433e87a90f361aa434786bd17e6043c97f81708d7b042409c4683849e0af607d828c82a7054c03680990b9a175c970802f0cde472a0d7c03106ed054e6f48099035e03fc04886210c46054c9078261044e00bc0b8818f259e0a320a9c099035e4b2c966862702a60c5c34181af01fe0af234cc04f0d791a0e07f86290d060a3a15ec0910c42188c146869901be4a8a0a9c1af01fe050415e81530d7b0244310862325a5054e035815287bf0f1424a42bd835e05046ec8ca10342320c15e810907bd1a66146828f01be090c0c791ec87bf08340468ca1042a033433e879b0d1e0f7a341c24f253e0512337c1a9092508360328067191906be01192cb1851026604c820d196a32e44408cb3084e0c940d79303248e32c46528197110232cc0348cad04ba32bc07980cd0cfa1e6c38a83050c4e0c64138806d0cde072c8fa82068cdf32bc9818cad0c52329c125822b1291195e131828a841b026410692af1b85083604c8d45013201b43378683041a040467c82bf0cae054a17dc1cb03e108562108de2841b02640d78627063219bc98186831a9a0afc32b820d00da171431085d50b9a18a410a8083238e0f1c1e084fb0c32105c29684dd0716035c06f82070396092c05c884a842b188431380d32585083617d820d057e35a466d83050429195e31086290c46013c026865700a630d420e891912360f8c48b4683a55e0262337d2af07e10af69058ce0835f02640d783f101fe098c981806d0b9a18a42eb828b258e093c0268083041609e61c58494835f4b8c04c413f819a19fc3c3875509a5026609f8cb5013232c49318caf0c4e0c646528cb9196232a495c81af07ca1c420d7c0f3032e019c2ce859904da14dc97a413f827e02646c781af1b8508162fe915c835f354c6648d1704ae008c60681af04f2040410282b119e2070415e443384da1682158c06b05610af60c980670b3214dc0fe8c930d8204343ab869302750ac6028808284f34b643108627258506be66481930112366421483871aa603cc0338257019a19f43cd86bd1a6e095c03392ac827f04fc6ec81af01be035c3138099063204fc311827904463384114864b24c606740448d73060a03cc95a83e51a62019c8f942798c4e0c649318d7319c2192c0ce8089060a03cc95a83e519420194066867f0f0e1be40ce8d311a9a0abc6c242158c42188c58b84ad1bd506be09f8dd9013204fc6b981af19c234c403380f3060a067431084dd042a1ab43cd868f194208960868224842b137c0dd41af813204fc0d7862706321a0c66d41af8c4e0c646f584ad0e21054e0a991c6827f0e1c96c813e82a70f14041413f813204fc6a082bf004630640358d5f0c42189c18c8cd5060a054c07c804d035e137427d8083040b17542e683c5079e0af20d7c6210c462c5c3138dd3099213dc58c41539a82357c3148623166504fe04c9263033a022431086270c460c6409f8d0d1a2232fc15f830501e621e458e8b1707ca12b40668d2b0cf213743d484df17d504fe31380990632054c93180890c42019c09f84dd09be0ac407e8433057e07140d78699009a192c43f8cd9109e08144428279042a1b243cd86bd0cdd22163118b1d07c62c4c2088441199a166458883ad072a337c2a08cd0840b0814643487f80d6188c1828b1d07c62c4c22080828d33008c310862317f649dc1828b1d162e0f941028bf4835f02640a98067027e498c31383190c42137426f82b108660afc6628d670c96213c34c887f035e4c54648487f8c462c741f18b13082211046ab859916220eb41ca8d6c909f188c1f292b11639) (q (ReplayFast.packedGroup 6 0x3e0a660c0f101ca03bc7744cbf864a0e946584cbda48a19b2659c5ef03e10bc601f80ef076201d2106c259060a1a0410682f099630e04657c0bb00e932a665390ab075e4282653c39907464292652c04d016d3286133859a993b165420e4c9b896e1c4264cc0d50b3930c60508c310369325e07f8c9580a645fa649c305032e01ca648c46509aa12f2647c0eb008a0ff40524c8d82060a2a2a6c03d00e915262a4854d0bc1145628a85e099170cd419985e0990f0cbc1b84c8588ba120a589c2451625320e22a84ae98fb08a40f74c7b89be114263cc103051931ce1df918c98d7034c17b4c6980ea318e97b80a298bb0c3417b4c59a48a489a143c267050d315e0d582f698a30bd40704c4984ca06ac1f34c45835630a2621c45d238930f6273843e98730c7c1bf4c35836a028c618d2710d5530a613980e08d0f1a1c33846858d0a0492611c3fd014530860809182983b00e43904c198cc249145884c15806607c2608c2a30dc21bfc1834c0d89ce06d2604c1d103e1301693f921d0405300e93f91950c9d2fee123863097ef1bbc3d64bf586520dc25f9c3b524492fbe27181b525d249fa5f5c51903c92f9e23a8124975346940f64b3384e6167a598d27f2472055a48dc91b24492cae194918c963b170436f4b17863e0e02589c41301712c460cd810d24fd2b3e13982fc95830ca41df8374957f1cb421f41b3a322147a066c10d032619b433980cd0d5e05540d982bb06060bda55bc0a1156e19c255cc66524492ade3328720942b03f420880b894270ca41ba4a118ce224ae927927e924b1894490c70506110cbe197832d0bc1247e13982fe92371984922927e9233197c31a49158f66244e3af84e892170f1c15847bd8e561eca3dcc455068611da062c08701891ede03391fa8f6b01bc8c9407b884e01ea323c0690c8d124624884928ca3131c32847b1810e4be23d7c5ed23351eae2af91988f53188c8d146bd832a1af232ac06f0ca91e8e03783e68f3706549944799832a34123c8c0871b5d01e6031807880eb018c03a451f8bce147a0aac08902a907ee03381fa814b021c05241578112055a0adc08902b50e0e0348382870301a41c040a1810e02821bfc06906fd0e16034838482b302240ac41ff80ce07fa101c067040507f603381fc8403019c100413d80ca04f209cc06502710fa604683e88147021c051478788760ffa153c5eb054d0a962f582a4855317ac154447b8bd211ea23fc5e908fd11f62f4847c88f317a423c42a38bd60a8a305c5e50c15183e2f2860e88ef17a423b451b8bce146a28ec5e70a391e062f6918a8ef71e8c3cc47738f461dca376c7a30dd91d9e3d187668ef31ec43d747278f621c9a350c7b10d411d863cd87788d6b1e6c35a46878f361a1a38fc7a9263d1c1e3d4871e8e0b1c1c38246f58e0e1bd2373c7070dcd1b4e38386d28d4f1c1c353475f8ec21d7a3a7c7610e9d1cf63b0873c8e571d8439547758f221e023b4c7910ee91ca63c887288eb31e443b445c18f7a17023abc7bd0ef51bf637e87588e8b1bf43a247338dfa1cca387c6fd0e1d1ade3ab86b68eab1e1c3aa47438f0e1d0a357c7870d5d19263d586488e171eac38546b38f561aca312c7b90c491ece3db86248f5f1ebc31247958f6a1892329c7b30c4917063ca85c0802b194c00a464f8c9e0052324c649002901ce076806300e5241603391f8910b043403292408cff064c33f487f80da4b8243cc5eb2551213e04991ac909717b48c347158202459205cc08f017114be2f7852e87df02541f7420980da0822103c06d040d082e036820a844f024c113422181260882111c09304450b4e31182d28c3317b430c44858be2121225fc621097d130631084c08987188426144bd8c4212f205bc08f016d02d604780b48a5b17bc29645358bde14d2298c5ef0a6114ce2f78532891317c424444838be2120a243c5f1090d020e03580828c3717b430d461f8bda187a30ec5ed0c390b6631182d885ab188c16a42d18c460b42388c091228d05b6048816c82d702440b54171812205c2262c621098905ce1ee81728df701448c046f98202494a36bc06d22791b460118c208d97008c60c46c980463052363c02318211b060118c048d33008c601469780462fd2348c02317ed1a3e0118c0c8d1716443184073a5fa01ca33fc089021605dc0aa467d8f221b4233dc595049519be12c80f3060a0a021f2c6d70d8d0f7e320915285bf03542cf42258b2a105a10bc19d00ce089210ac4dd08ca130a106c7570df505ce04c826523c9054e33680cd8f521a5a04cc099019a054c1f291ca82a7043c0a2413b810e03a41188043014103360a980990046083498182df0276324c6068d8f1992354c0328195028202340798c6b0212365c06681a902e648a2066c099192633240a98d5301e6363c0468023181a1a640ca806526060b7c036809123da05d40c7864b01f2364c041916b078a0e4410a8d871b1a033419092328277054c04c80230b9a175c09d8c191abe33540a080f3060a19bc64b8c730212019466a928f07bd04ee0a9820d26060b7c31383190132085c0a0813b07cb06a48bd41738852476209dc09902a6189c18c930305be085c1f281a100ca1a6403680910c42188c8f68173031e041c07c80830722085433d813b0d221e1c33f87170d9645ac1e28ccd19a2) (ReplayFast.packedGroup 6 0x189437382e7257d1f6e2f280d9005602440a8829b1ec6189437a82c3055e1b547d947d3a11e1f843e985f91022025404987e50fb613b43f447e58bca16443f2856b25bd1f4e3e9829b0bf2179431287790dce1e7c43c82a510aa182c0ef811b0fca157c24285db0a5d026e3f7809b0536179444dc2eb23d9026e04288c511521fbc40892130f9a025404780911136228404f8ea5116e130492f809a913717e42f287790f3e1834320849f1136218622084fa90bb452431b4859823611f2276c21307c64232174c73d08ed0216047809103161fbc04284ed05d121560f0887889db179414d87e9249a47b2174c08f0122062c3ea40858fde1794408809301223c84042885d0c4a423c353886102a211741748fbb042621ba174c4a110aa471442c809f03020b9e08d81448137131c936408590221fbc2fc84df0bca02540478085012602443d987790ebe1e7c30684a11d460a6c10991ed1f6e3ddc76c908d05d20b9c04d81792456108421484ec9d4705d40478091244e226c847845d116e47147518ea49e571de43cf860e9e4312742f287790f3e45043fd48199e563c840bc8e7e9023408415b8827102220643f74d5386ba114240cc7fb205e17e42f2877910321e7c6a9502fa05e0c4c905c5ef0b2618c2817c08f01260934124859324ad3ed628e8faf8eb21b92772c2930549204640887fc9d67181413c4ea3813e228274fc22f04563b9240fc6e310f120469098e9f103e1f3475981511021207e109881e9d3f08a400c802b1f5e482c75181ed1d3d3ebe06c8229019e023c04980911d424a1c7d7823105163ed2751c08f012208bc1158ea29e533b14116902e9023491c84788109e3f140428e4eb381263c7c759817902f63ca2759cf1f011e024c73d81771d65408606c80d7012a0c0404c48b7916e1fa280dc3e30b113dce8108f73055e406a94dc3e3095d4a2e22a8478a11f0254048928aa0af32444304f7984260f8c8478f79055e415a947c479054a3ec6373873e9d3f023c04980911d3e3ebc1168fb0a517117c2615287803200ac0f65281851a092293ec5eb1091499e31f9266a4f71e5493bc65d0b4932ae0498091058e32ac5fb52759966093a939c7750de549a62f3878f8f1e1e52933c2eb10ed3e7e3ca87590a353c7e047809301223a847cf817d1e3d498e3ba858aa4bf0bac4375259849a0364067828c997f109c65f52578032494e01581f0a49b0bac3ea52499a0a162a8fcc7950cba16a245bc151116d3cb604780911e473c8c8fc8f2d02f63ada791cf231f450c6e37d831aa48f00a400c8136a4831e9c8a0523d88a2106a91ac295231d48ce26484b0a45f0254048922d88ca130a914c03900ea4bdc3c85227915212744625213811e02440c5520f8c061872906c77b0f81482e11480d9019e0a2a902c65d0f2934d669a8652a403359c23b51fb8c0618fc30e4f239e4605f475351f982ee05e474051f782f63afa8fac059017147be4e189b5068a26aa8f6c2130f5a1bbc16051e98c56189c8f3c1d903b617828f2c5e103b60b5a340c08b04aa1a028f1c32918e5478668d9206a3b3097c0d29260a3ab07040f151ad80aa08f28d3c3f707fa3be2800d1a709c2139c80051a7a22613947ff423d81f608f405c51a38bf618da8cdc3470a41466622a84b0866b119c24683350bc1464e280851ea317450c070809105ad461e1fc83f71d05460e2f29181a5ba45028bfc27b22c545ee2d3865d0f4945c60378496995f108c1cf8caf070945ae01c83f9014519d611680a10cea4bca8b2c69d0ce6028a8a3d2f701412f9e0248be6a287024c13580e0a27b137c25150a1821204347394fc384ca0bfa7c1c115239124ae03292288d37066c495869b02a93d9e0e1822f25e537c61428595015609321f2c25505020f949794deb832a493409e4de9834e0b346984de38b16377616d820f05a137663a787c50e9a1dd42c4828f8b6a18d2144c28f01aa0a226e9c0b3031d37464b9856b12d937368a486349b9310f48d54dc389fe14726dec75f0f8936e631f86309b6f043c0b54daf8c7a1e026d6c4830bb614b26d2c45f2389368e13582fe9b3f117c2414d998bd21e526cbc0fd089d364e31f82b70c39363e198918c9b1b13ec27b831b18920c5a6c3c51b0ece1dfa6c2c2a70b7a147a1bcc5eb0f290dbe1b7801f06f116b63ca865d0b5935f607e80b89ae701642068d6d86560dc26b4c2930dce0a8a6b3c73d0f65358e22f84849abf0b841624d5b8f2a1dd42c7432d8bb614bc296805f065a0dc26abc45d0909354e2b5860a9a9b0b6c1694d4b8eae1c923adc75b09d135160b184be9a870d848d34d3f8a1e00d269dc4c9096534de39e87a70c1934d639c84789a6309ac17e4d2b8f3e18323aec75b0eba1cdc3d084790b6e1832693c50f0a1a00d2691c45f0979347e0b18d1b88ca12fa68bc08d01161632688c1310909343613d82349a1704840c04d058eea1e5267cc7ad052a1bbc1634cf58e521d32678c1cd044133ae046808719c9339e96e860c99cb10ec2004ce18112021c0d8817e99bf1d2c3d0860c99b714042c74cd988aa12d266bc26b059a4a9a66ac7290d493346033871924ba480c930800b03f9333602c80b6999345f4903832b083d331e02d81f0998b331c0cd8cc4998f331c7b281a31f85331e0d0819d034a3d9a662c19f033a))))) (q (q (q (ReplayFast.packedGroup 6 0x102407782571ffe1134884819507ea1654209842704423c0c365909087770e8c1d28399073e008c1c891291bb64434318852725c64b9a0f3cf770b821eac27884fb1eee17043d584f100460e4403787991b7e079c89083b11c064402156c25b24c9079e3d5806f0f32401c07682ad03ce440401f872100de3e3c803819501da037406d86670d5e06ec1818c7921560c1417f90ec83cf157c03787991f1e3ddc3d59007032a03b40369077085a0ab406e802506764adc1dd90490e3a1bdc3b286e10cce1abc0dd830318f2079c8554e038c6232a606892ea8f331eac1d785c11eee13c401182ad07220374068806f089a380c7fd8da10f3232a470bd15305151e660378f85032a03b46d0806d20e2034422680230f320abc8718e17060606ec31886ad0826199460e8efe9c2f01bc06d891f22091b2e01c86ca9c0703441c8844d0b823ddc3d584f100464bd420786309bfb1fac13d87fe89e3037403786411bfa380c70b84f118f242b270bc06f253e42a41da90aa9c07190406e839f0746380c278929f2161380e85a91269bfb0e44068806d00c200940778dfd073e0e641d283a31c2e388488991271f3644cc95b844d20a2404c1fa8411007a06547018f109c43190406e80db09e2402c7c98799055e0bfc8794e17a0fe13c483d4dfd80de37f486990d5076a13c48684dfd8c7a190415c47ab8b8237f4037806b0f5613ec31e88231c1317d49628dcd0f39381e8e092c49bfb0e440688dfd089937fe72c83951ca537f62e0917125fa37fc6fe4e0384ae070411880c5014a0df4338928503f937fe037806b183e304c1ca8c0e9bfb4a9c1fa84f1238e0e4406e80d100de01ac03080251bfa395c7048e171c46393c0ca804b0c6210242ca84131cbe0a2c1108e03084e38cc71280e725f203126fed2a709e2471c6fe917700d601bc06e80d1004a1654209828b044237fc71892f90fd537f61c880dd01a201b40358395074238a47038e151c42394c0e081950c6210242c885950826392c2c0828b1bfa023421385371c5e039c92352a7a38e005c01292a7196645da97fcc85026d4bf62e09171238e0e4420792f522ed471e03791c6a5f706540dd4e2580da01ac12b82551c494be611682311c354b8e97192b90af94bd601380170be217bc1ba52eb881e1132365c22d018905ce0b986ca88130344204844ca5cf009c00b83750b220dc22e0c2ad102507263708ee4838f07240e385c0915b1c5c92e919524c2002493f42ad89be0ab41c880d108a222b28d4c50b0a5d39a62ed85cf092922b621e92b101ba01ac73192e70b3e39a22adc4b909b90ab62ad855f087a22b41d191a883cf070412b803d01da1e6439082ad0cc2198c15292310d66079c0fe84ff0a354b8612f921aa56f14ac66348ada5624b84250849b115a4adc42285f310e63b946e686dea5c310f41c892e0a5cf128424d88ad25c7181495b52e181a201bc971455b887a0e44068806f0ab64b841dc92e388a2446a970c39101a201bc228911c8ab70e8c1d2843d0722034422891288aaf156c2e78556a3534ac441191a90c1d4b6e03581468d0f05f434352d38bea18d26f5c2af04be37aa968c5950166107a967c32507d148ae0cd922a99631b84151468781461a1c09240058026001465852cd869e1c2c33152cb8cc248dc1bf4c1185263042961cdc325833ebc15152b581b601bc95a52b98c064ade037845d09294ad624a846509b942d663c90b4a56345c406d806f09ba180c2328494922718e448987c4a55b0b8c8dd92ab860e4aa638287c6a54f005c01285910b2a07ca951c16303114a8637082a4a53f0374068828ca51f164c29a527d80de01b4933c50b0ab12cb63338717073e2cb2923c2570f6d191e32381fc82a703ac0cf817b095a308c0a99246a4bf0c7c1ca837e81970e0406581fc8e4710841fb83e9069a1c34391524d86560fb2923c10b02f6055a25bc4b72391489e8e186d4a3f712b40ad467584aa19d28f6c46706721782846c4b92341415e12d8202a05f068409c502181f2020a7ddc7950eea16227dbc7750e993dde03581429ec701b4103802b01c13c863cf87650a35361631186308e7f1904318447b868e1cfc23d85bb0b7e147c7d782a48e7f1cec39f87590dce361276cc3471d47140428d4d878b6e16e49474cab899232ac2dd85b71adb1df42c44cab8992376425748c58b7611cc28f48b78316062402a80b88fd3142c3f448af8a5e14b402f8d6c9153027c450c7950e52101244dc5011b0e1622257c4c9095d1e1e3de878690ef14142c4486f8b2a02cc126435586aa0d9401a41af803606ba433c2e30611207e2f5881e8f1b1d9c3c648558aca207241dc63f0f011fbe3fe881101b2035c18080d90ff60bac2ce90c48c37142c276c38b0ab10b9e31f861a8467046c153409b8ca6196c15140858ffa0b9c14d80851022408404a8093013620c43f7908f117e08cc45184ed11a908ce46a883124fa084c2f8879523da19f416d92670c620c542c88275109223440f082328fdf021404d883105ce22bc3f088d48fd315dc29647e58bfe14148ae47e18bd21f6e14d889a8fab08c476c47d3812a024426042e7810a21dc04dc81123f5021604a87ef010a484c04d87d510ce415c2f287ad0eae05444378213195616f42c5409b90221fbc909809b0fa61f6c847883b0bca) (ReplayFast.packedGroup 6 0x34fa3b0c76124c14f062fa9396a77f4aac9bd53bd82c612fc2ed85df0f5214cc206818aa77717743d452018bd248029dcc2a9054a16fc2dc847d0a32182a6eecddd0c6d4ede16d82d0a76b18141c5848ea73317dc9cc53b3852608129d8c1e1275f0a4c15152c3869217a43d9865325861cac3b38403045e3ea238ec71d0c494eb66b48624a757027c3d9872b08054ea624e8d878242361a9d3c057016d4e961498f32a74706c4492531785c624926c3cd87262d4e863d986e3054a1cf49cfc5bf08f93cce0ef82a29e4f3c9c79981791d214e762fa9368a737025c12853998ac6182a98ad31508f94e5e2f58ce692430cc41f747c792421f1a9cac2e315d14e4e16881a702d94e4628091910a393eee2808fbaa71f18142f0536d81aa4db29c6d2bf054a0a4c55e538b8efe1d9c75153898bca179c558538784c2089a9c2c031240d4e0e06f936c85fb069c17e538186be4b429bfc027240d4df62f6863d0c614dee2fe82e30c6d4de63a787c50c694dde302855ca46b17ac91a53758e7a1daa9b9c26d26d94c0e98185b10b66163c7db84b4a6071eb46ad874726054dc69038339065614b29b7c1db039a14ba9b6c2270066481a9abca9126ae2a6266fc5f5093a337c9a752b78aca4d6495b87c0a6d7127424f8b8a963b0a4c58e8ee4a66b1dd416d93348fd30d7c3f45369893a339a98bc60d0f3e1b8439b9316a6cf12748a053538aea142c9a941838362060a9b2c4ff0ac23e7a8d7d1af08f94d8e6b3847ca6c3052c16d877b05220b4a9afd1fd26bb1e2c2d2535b887a16929acc5fb0c694d5e6558a92a6ab180c24753538c02154a9a8c4c9087a44ba9a7c455095d4d3601a829f269711a42f0534988aa33648d78476a68f176c08c5345a29232e29a1c01f03e14d062e18630a67f009406e8226a67b0a141284db98bda36e299dc2930fc94ce62c693378eea4cd63e18636a6630dac0f58532a65f17942f48a9aa65b0dac20f532b8ad64ca63bc879f25894c9e0308834a64b126c24e8932a647180c2f0489980c22262990c5e725854c7e2b68ed8a63b03540698227005e05aa98dc10f026d4c660e681f0a62f11e498ac5bf05494b0e2808d5aa4eb17d467351fb8936127454051d98ac24b0a618c0e718612fbe0cc8bee9e43158c7904e2181e6388261ac0e718693ca631792748a7717ec29d4b2d81e22cb2391c3210e4519d607486749d3f3a7c79451d580ce4762657c0ed036930a60788cae80f703c403d48f3811e30a2204c04311e5079e0f38408a29b067c8fd4c23807a4752075c0eb18451a6e086869a8f6300e43d84e318bca45321f4c42107d1156e0d4855a9c0706a47184dc38082380a32bc0ff0cad33f62b08dc299730b8c8dd4cb58356247a589c0fd16251af603286bc8cab03fc32a479181ca1e42656c089011a32d40458cad19fa32e20b7c6210c4605c4018816f240e069c04c41178352045a989c63d241d40860269020993706a464d47bd8f7a4c2c05c530da2fa0fbc22f832b090d4c2e00f83eea60716ec25a530182c6130297ec163097e4bce2ef82d68f7b0354110803307dd08de3f985eb0f7a18b43f98237010e02349798ceb1186100421684faa5f310b427952f581120234229845f096a22c2979c08d011634142c652ed83961b52682c5eb1a0908de2f5808d011608dc2c8889f25d734142c64237846e17ac466880b9a0a345a11bc2370fda165440542378116021c0f082370da64b9e2f58624a5c745bc27952b78f424b12953c26304154996017801b03e1491e0e58208a47317742ac51f781de00128e0d21900e9452e18f83828c8f08ac3374005800a191a893c1ab09b9415e0e29056a227016c09b4b358ad6159459a4fa98692464a714ce2923ee3ea286ac56d21a92f8e2b685670ae22f8a5bec565136129f607f828c925f29f45be8121125d44164d790d58ae227824d4c349068e26a25c7c5610ada15ac5ca4ab7972615945c744b780722ada08bc117096d30a603580f9185142d690e813ca15b070412f81fa994b03e46524db7835236da854c5e1065e424628980348c1317d4304863487d30c841fb83e8a0ff0b5c18050718a824632427c1d3109d2ade0728ab6a0a3012c1d48519069d412646b88eb03c22362809c6050aa5056e91c815a9e4317dc27f8f210c153e6e149915c9c4305f47104f778ce21ad40f24f1188aa11da77fc6352296183261ac04118693abe0e092469cbf046c6ab4a11808204245084e33831e05b2718c4b902d938be0f685328d034bcc36686809c5305f40bb8eae9c0f0b6c7034a11832a28447014e25832a388e084927e8347068c93f4e218462028270bc27b0615376e0d092e080c3376c0304e0382fa039c0514ddb80d64bb20a9c04902a530d60be8c3499530fec0514ca780de01b4302855891e708c405247ab80de1e662ed85cf09311c8617191a28e3b1b9c15446cb8bbe174c24c406180c2131c8b845c181de095c38f892b0cc223ca278c3a1075a3922204c40922020ee48814409875e0ec489041e787320e941d1911480c33ddc2e087ab09e2079c03084fb07220e641d184f10046102406e80d11c2e1132030cf770b821eac03081e6877707143db406187220e641d1840909e201841dd4409a5ea36aa030c3a30732008c1c880dd01a201b403080250c6232a47c49075194e)) (q (ReplayFast.packedGroup 6 0x4d5a99dcba728de2f2c8a88be0a65b17ac5db8bbf25672f1ca228b9aa46711548a851db803a00cc1b851d396760d0c5a24effa8e61ea42974d738bea3bfa5b7d27509422dbc5bc944516fd2f7e31286e7054616e46734b9588aa48ca3d3c50f0a1a43d2307d4730b2214b42978359234a43d2304ca9326b629da2b4c56928e61644304835f0a662ea4057805b031918262b4845b28e616448da860908ca130c228860f175214cc6b9818a8c1f1644057932c8c13164491e856928e646d45508ba90a6614bc19d83590b0618140c4811b0c12114c30789c90bd24d8a307c5910ad251cc5508ba90a660d64297945b05b6157c71846098bde188ca1694668ad351d42c88163154218243d5852d06be0cec29791b52906476c16d82f317be15a44b991fb28b2183c8e945698b2251d40b18aa10f561824296852f2906476c1798bdf05b60d7c19d91b50bd615a44e487a728f61154900849b239a2e522b4c59128ea058c55087ab0c1214b4297948323b60bcc5ef9425061e0b6c1af85690bd617d49b492b30aca275a959c59921c115a629781df236a15a45efc605256515a62fa85690c6e1efc3e086e10f420a8c306829328d52a862c8801f015e0daca28460f8c1e1e7c3d287370cba3c4454e8a79154210f4a1547a78bd62c145ef946f26762f82304d47701221eaca42835906be0cec2af815f02c646d42c1860528ce114ca4391fb0c1211dc39e87a70c1e25ca304ca9115362a4c2648608a90f1eac04883590c0a057ca33845306be0cec8da9487139248044ed849b1365521e1af91b52782521c24e849f1359521e4e084a1135552162c8853329074c1c0f69481853a0b42a3fcb0509362b6aa3dc5eb239a2f52a3bd47706be0d6419d82db0f56157c0af8091236a160c302946708a651ec8fd91d308ee1cd439e91490f4e183c95d8a5ea3a7474c54d547ba8ee0d64a3a809106be160c30287ab02be519ca12830f28f617ac229833b28fa063c08d9362a8f751dc16d835f0abe46d4a3d89c1135612844e4547d830a40840a4547ba3a62722a3cc2930bf20acaa3bd4770f5705740b180910a1e14343d590f4a8ef51d4179815d02c602442c8853303da0094019945101520382a3ac643284951ce2ee850f27ed51c631185e1256a514aa2dc2d305aa008414e945a9777037417f456997762dec2b48e30a8df2f2c22a8bbea8db11f45df51fba3f62a04556849b153547eea3691fb094229daa36ca7b093e2a4aa35c4a115a54efe575849f15ad4ef606b93bea60316449de9300a47b023c04a80cf24790086048802128ad44ce9b7945aa02b44a480a84e5226551a6a2982d0843f00940ee821f01c1519e2f790a900da01bc06e859d0ab9516ea2d90f4a6ff024401593f681a303449bf8451082d38be019801f0a1a38ba41fc83f107a43d2a32c43b087a29d2a31c4c915455186282858aa8bf17f48d5545d887616923d5c4dd0f55516e06e8220a8b315c44b1545785a60b540499452a8ab024404982d4a1eb514c01a815f27ed3fdea2a90f509ce3fdaa2ac4e309c23fcaa29c29d053e00d28c7c5eb231d5146903841ca89f107407e8450a89b291c8bf8b64a897083c16a4125824a48540da54498f5a1d1c8a8544786560fbaa22c3e3095d510e2f78623053a143c2f0544187c632aaa1fc5051bc6468aa1ec5b705b6162c25893cb841e4f2a30fc5750c3d50ee32f92d2a87304c4244543787c61daaa1ac291054550ce2cc90dca5574aac31b543187c6456ca0e8589041e0b6c2dd82d5029645425a3cb4726f62b829ddc52d277614d2a17c3e325d61e543d6820f0eea452416882db283950b614f85e0a85715942d25429a2924d62a13c3b307fd4efe06f81ab0edd4e56574827b272a4efa3f4c5910fd150962f785911b09508e9bd82e3255550862af85a6895f1eb43a387950eea132469d84af029616ec2db858f24de4fc610793f0a83f2bd42c6941d0b12083c16d85bb05aa052c25a541d8b1216d431b541b82421c72795c4a10ae23caaa0cc5f9272d4d465af9351167d1bfe37f830aa82f09ec2d44bc5976a503c5e250a98c4600d414e90a8a82b291c5ed941383c215ac2fa8cb0a8230d9c241540f89924d62a06c45d26a92e462b5857117212f3e5af8a3f179e2bec608c27b03c230428acc367190932c696291590f3e16f4658540b80aa02d2a04c4c924dd501e0f093ac89d706c4275451f83c2147aa02c083028d500e0f08952a80329049d88afca7ff2bf41718b60a7fb132465c53fb83c24f8a9fcc1e112b54fde16b82d304d608829fac5e519cd4fce0f08950a543046c95053f185b60b529f4c3b3075a0e8487f451f8ca6196c3b382a727d2147a9f2c5e50ca6196c9f28ee4a7df046c0c053ed80ba0dca9f5c21d049d4fa619d811b090d27ce544809f13e53ed67da82a8a7cf21dc5ef53e5823612126a6d1bf029635329f1c5eb2759458e1719162a7c321dc8ff91a2a7bf17ac3bc53dd83c24f6e1718c108ed721dc8ff935885d33a8c174876aa7b307844a453d7866e123a9ead1911d453e6e28085e91f3628129e2c7470eae4f129e9d2c3151d4f4622a92009a571e5c69548c5918a45729e7c49d27814f360bd8402a797052c16a53c983c24e429e3c5c30b8e154a9e2c87715424d3c55453c3841e336a43fc01d10fd34fe29a852f06d6) (q (ReplayFast.packedGroup 6 0x16442f58aa110c6052ca398ba90a660d64a2d82db0ef222963df92bb11232beca078b0c90c717ac3d9874f172a27423dcc59905122d5c51a827b213908d623991b104690d2e149832d89da0a9211ac7b910c617ac11a87790f661eb43df874f0eae0cb468f84c70c6a18ec2da82db06950cb65a394311121047ea39811f065921665169431147108d63dc88630bd611cc5238ba516ca1de431286530f7e1b4c39c827b114a08d468f84c719722c0a11aca4716ca09ec8da8bbd28e617ac5e484551172083c8ab823503be025c298833b10b2063245cc5eb118e0b52452c55f0af616b421c8b8a8f7311cc2f588630ef21efc3dc9301098e4ac49ac836b0aea18d42fe8b008f7316444318aa10f7221c69dd836b06b2036c06e82ff28b51ee6550847310c617ac2c887790f16229432987390c4a1b4c3df942528e615d45d485330f720cec1ac845508fa516c08d82db031a468c2068b6310e22912452d1b5114a28cc5a8836b04f65082307c55f0f1d0dae2c893bb06be0dac91e860e90eb254c13d899e90c711cc8d88163029617ac8da88630ef21ecc3d687bf0e9e1d5c43a88bb117122f60e58558917717ac3bc87bf112217ac3d9874f0ef21efc22a9151168d22e65d89431173121d62f58b6516060b8ca26486382c617ac23994250ed21de43df887510c622465ac937b15e9218e2f581630b221ecc3a786250da61de43df878b1542052c0488cd907ba218c56588910bfa1e9c31b852f05b6520a431d37b10c628143d3887184f621c243ac5eb0f661d3c3bc878b02961ee466c83dd10e922de464827b10e2142c46087a690eb16442af857b0c2e1694216947d083521c62c885a90b4e10b42af841b0a5e025c0ef82388f7328e45ac827b0aea185c144859921391da68da89c08ad31e2c3c491fd229218d431d85b51bc511ce106847312e5123e9de876888e746d4106932f0ef21efc239809c841b15a404e8d1f098e123c3dc85eb05761de43df88b7115e1eb43ab87790f7e1e2c5738871141a21d421d91b70c7618d42d481970b6a09f410683e10b1122de58788af8bfa18d23dcc5eb160a1e962fe89188eef17aca1d4769916e033c06a867985fe1dba2b9c7790f7e18ea284c27b087647e2247c48f013913b608d8188891f17ac3d6914908e72dbc68f432d915e0cb4261434b85aa083c2c5409d813a0d2c4b444598f4a1da429e434b813a0d2c5598569151e0f8c55691b5265e12ba22bc50b091d0d2e2b4809d236a4cbc2838210867f4e7454c421195562a1c0aac7b30f5a1d3c8a487572861047e77f93bb053a0a7c1aa410b8c0a13b204ec5690f72042c0aa8ba30bd62f2c8da8bb7013a2bf4149811f08e2463a08fc5fd0f5a45245eb87e522ba2f5427e85770c0a0e2c2ac884f0c6e18d416d84c7177e0b4204ecbd707222bf408f8453013a142c2bb86050716510c2ac81238cf2404a04ec39117ae29042f58afd023e116422b85bb05261eb43ab91490f661cf439588bf117651ec5ea82ef05da232443b93590b160a7414f83e1098e08441aa809d08e6463a04ec8bd117211fc0918649260a400404e8404823f17f414985eb0f2a19743d9873d117a22e428b920108f21f948ae834b067e047c28486490eee10ec2b985a48ec31d842b94b7987160f620e3c293231d05560aa89e508aa17ac3d691490f661d3c5bc91b50f5a1d5c3d9874f174e4cec1f1916102964f9c26381c696f34d3c5bc4155a36a4cb2085c10b13964f3c0aa4f2b8c5a14d269bc8c916b92e7e4648b9e82ab46d44df410b8ad205549e7810a99cf077c29846e98a1614c2247c38b2025071ea398577071618142ac848f109e4bca085c9d9137217ac3d9874f08aa45440ba82bb0d3617ac3d9874f22a202241f186530cb61eb43ab86e9229205d415d85f5283e0a4c15a82a3231e019c0e3804702152efe2ef848e97070e2c24b8b6f898e4b4a464d1cd0a0a378a463c2db289905560aa85eb0a0f1eb48a485f5119105568da85eb17321ecc3d6874f22921d5c463410ba2c21dec8a8819f0a0e042c0aa48c7a36a50c45de47b98ad21ee48da91fb118e2e0c5478a8115362a94559845507c62dba5c1c7b90ad246d446391fb265e2e0c5df8a57a302295a5dfd32f177e339c8c08a5099cf11541a18b6f1e220f8c39e924114b91d6e22a8343086e2dbc78883e30e6e518c3ad4bbfa302294a5c1c7b9236a47ec99792dd22822952463d1fb150e29ec52c8aad1526231c54e47b98ad21ee25b7c343086e11dc1ff87290e75231e1a185f9118d1ee68da8b6f0f7217ac9e786250f5a1b9c3ab8b83170e2bf45eb8a411746126c1a184370526480445085bb054608bc2c54b838bd61eb48a487b30e9e2de45c1849b26d12e0e9a78b9696f32b9c2fe88c9899218d23dcd1b516de05d43dc48c79a6e3c423dcc5eb05761ecc395873d0e9e1ee45828ba7171a2324463946f17962f8499d8293068617f48b0915d07c6100ca36819f0a12141c020811f02ab055434e864e8f7317ac3d6875722921ecc3a787b9093e4dac5b9943117051ee62f587b30e7a50645708ad70f722bd25b7c5eb177e2dbc5bc8f2b176d2dbe2f592b30bd62dba5dfc5eb17322efc5758b7b17622ef41f185f919ce1ecc994872b075a509aa15d15f23314d3e1f1934ea6d30d0c9e8536395062a449abca9907c6) (ReplayFast.packedGroup 6 0x17b4301922f08ca130c95883eb1122228645c94529123188c8f293f6911b4ebc438cfaf1e3d217e0f0883fa5823c7a41ec27b227e0844183483b8ada26aa41bc42d083120d61a3856d08aa0ba23dcc7950a02498a3d5ccd91f6e16223d3c47d26ea3a8a04dc1e101351e4e8da8a3487ff0f8c1ff470195b228a4a038a7e8c130d1c9e844cd87c60d2478893490e76052c3ba93c305ad123e14991d888ef10ec2d644738bd246447d4436b8686443488483f91e05047e1389226813b11dc04e8163023e46d423988371a3e123c263836b0abe15d42bd8609152e50a43c44477813a058c08f85e908ee11cc41e848f284a0dac31f857514b229b455484af85c6473223bc09d02c6047c23984af284a18fc958836b0abe185c2ba857b0b3211dc24d90de895f0274247c1631a3e123c8d8847284231974380420d84f6266a068c5e524e9027608f820d15560344257820d013a03442bd811f151a10ec41d811f236a2a642f489f50eb629c2106c11f041a2a7406884af041a02748da80d1023e15ec5488a850bd210ec41d89ef0eb629aa106c0d1023e08341088aa1013a16441af857b0a5a143c286883e842308348da811f152617a4108420d81a20834257c35f1542164404e857b0f564eea106c11f236a4d8c2f4845509921eb48b09149115e294a068c0d1013905560a58b9481a3047c8da80d10abe15d40aa863f284a4d8c1068a8715562a7453d83e308724f143c485a4841b12bca318a8d14fe083455144af92d2132425784cd151617ec6e444afa88229d20aac0d10aea157c08f91b5095e29b454989f10bd20552257c2890b3212bc53489ed14ee10f413d8d6f0b5912be1448599095e29e4535879313dd12be26484ae8f27126c13d90b6895f166423b849b226a45d421e912a88ef17a44f48a6502ab481443140d1823e46d48d881551542164491e80d106b211dc5558a6d152627c441e8a9d0bd20daca2987ad0ef218940a587470eae1e2c3698cd907ba22da23bd1b102aa2a842c8923d01a20d6408f91b508ee27b454c8a77152220dc534843d04f61324a2985690b5111de8d881550b2248f4068833b023e17a423b89ef14f229ac21e875a88ef1154257849b08ee1cd43a38b952562052c1b544af8bd2047c41a836b0992052ca15415582aa047c2578a868ec31d1c25844afa36a055408f8a8302aa047c54285e902aa46c408f8a6709921eb48a48cb914a505568d8811f236a12bc5558a93153a17a40aa44af895e27bc5488a7914d617a421b875b8ef21e2ca0b44afa6ae13342578a7e899b126c3ad44af87c617a425742e78ba60b9a106c343086e126c8dc8f10823f08348d8811e85cf0adc17344cba8be28021a5c75f0f2508d602c818c823f11cc8da87b9046a058c68f93bd25620dac45285df0ba6130c04a8891023d08d63dc823508e646d41a587a70a6e142c30088c70bd61eb43ab87790f7e1e2c303851710be21c468b88a1072222ec50d8ac9168a22342fe88af087618dc26684cb0b4a16a4176827d0ec122863d687570ef21efc3c588bb14362cec5a291d3093610f445092010b5216ec116858a91774dec5018a4515bd21c65189395169d217e2f587b30e9e1de43df89cf11751e9e1a587b9046a11cc3d385eb0f5a1d5c3bc87bf0f1621c442f85df0bba0a7414f88c90bf614149ac86370b16131c16d820f05aa024446093550f0201bc3168a3d86aa14b2460c8c908922302464caf926f62d72460c59911822cec5a2843b0ace44c2460d37b1406230456a4871895e13241f19359169632e4572485f973e34dca1f8a4514791e9e1a587b9046a164455088710122057442f835f1c5e14b489985dd0f4e2eec168485fa36a2a84438814b0122034451f835902be05742c888c90bba514c297885f03be4f8a464c5eb0f5a1d5c2c88aa122660b4417f80dd1a7e077c9f188c915f128fe2f587790f661efc3a784c9172a4d64577937b16a90346550859101a21e9c29648bb895e2e5426483e3168632e456e434b8f7208d423991b5069617ac3d9874f0ef21efc300850b139e22ec5ca8b5f26f62bea4e7c14b0bd6189437388911dfe14bc1488f32918f11cc300927d0a16164455087e906d614bc296923d02ba0d6487a94830396247c2aa48918c5a18621a5d1b50bd6231c3bc86250f661e2c3df86e70e9e2f1451f889102960d2a463d1b50b222a84438814b139e231a438c59110e128fe5ca8ba116be28fc522c43b282d273e1af87ab8f5614b2463c7790f661e2c3df874f178a2e545e98b5f170a28fc460c56710c522ee5da8b5727fa2bc23dcc4730f7215ec2af82350bd61de43c585a5087610f459c886314411ee6239857b0bde1644a12923d0c221ee40b1930128e622e45d4853306b21194a3848b9815e062a452c2d71b460b4a3dcc473284a18442bd8591247a1ee42ba855f046a46d42f78aa11172052c45285df0bba0a740f6853306b2514ca38917091732a8423994250c2e15ec22d9404914b22942f587ad0eae1ecc3a788c9172a273a452c5eb129e1eb43ab87790f1623245aa886384f6169a3dcc4730aea17ac3dc8d1f098e22e23dcc4730af61ee42248575046a17ac3bc87bf114a16644318891098e0b8c9a847b988e617ac3dc9301098e15d445cc7790f7e218e457935916191ee611a91b508e615d4a1286170f72)))) (q (q (ReplayFast.packedGroup 6 0x8e42ef8d110136076c3bb849d15322bc49fd8a348eef20c40ed472791421ef204dd1b50eee1c9c04d849d2826253a04dc7770e4e08e4148809b2832251a3bbd1b50e4e1ddc467c49d12cd1dde3bb872704720a4428085e70bea25a44b384551a551dde8da8d1f098e1c9c3bb81630472177c26183dd1a3e131c39389b713da279c4679366936f2a1c39348cf8f3e1e748fe914919b64fc48df409b8bce026a28fc5e70a3d2316243818d081a4c3211cd1b504711e4e30285e1067f14448484239847227643c9833f047227044a9882f8bce0784329865b0ece28ea3c9c33f2782076a19fc96b04731c9c417833f118a127411c84c90f2617d42f381e124de194c3d982db0cb61d3c16982a3029616fe2df84b0909318343cf879d0e9245246a684b0867f1c9c2f38239236a0cfa11cc239105f46d44178a830e4e2124462c8310e4d212624e89be9063179c93a482f8e4e20bc15391b510624f3c518483194ae4fec24e8ae8905f1c9c15389ef105e46d4548482f893a295a153c163054e347a393d1b503b50a9e26d88a484670bfc139826f0aad076e09a809d03b62f745e18be50bd20a9c2ef87790f7e08cc284cb0b1a8a131c45742a783b604d404e8bdd17862f94153823384662f42153c8cf02c60b4c16b93f70066347c23293bd098621248a141db826a076c5248aad03c24f8c58241db826a2a342f38509054e27dc526850103b6177c50687271482115455189b68e4f04d4526850102c6351426184c7277a0f744628831105e0b6c17991bb01c21efc22d8727145e062c1a480970805076e09a81db148211542648a4502962e543a58a0d15470a4c2fe877a948b0b4c50682db052617f490691ba83b704d4418816305ae1ea49fb884f02c60b5c0ed803305a60bd423284c3043e212622d83ee854f142454682a70522177c2f3809b026a179c5598a5f0a0217f44248aa508aa1dec4dbc74b0efe1f045224849826a2acc28081631a8a130c26393bd07ba4f4c422884908b6038417988c5a8962a4a153c509151a04d42f38a83054e2f5c26487790f5a1efc3a38b9502960b4c58782db23750a9e28081350bce2a8c0f086250f5a1e5437387470eb21ee410789b715fa0a4c2fe88c5054d1ee62f387b8954704d452f8aa509922a8c0a58b950e9e1f144574aa38992140416b820f15252a0e0b182d7109e4fdc3d4937f1506062c3de922c9507058c16b81db05a60bd422d821e8a132a3409a8509150629341198a409507142409a8a8d0bce18943738a83046629da54ec38b07a12a5e23981e11549142628488b982c6177c2e98d45098648bc26d867901ba228445c4509826a27940b182d7041e0b4c16d8d1f098e142232cc4c90cb22e52549c8af23fe162a546c13515172a6c51b81e127c62bca33bc677087d2a1e2b58a58950b17748094a578bce295c0f08bde95072acc9d88b0e94ef179c55286e3280129b65598b6d18222c3a52cc5e70ef21eb49c8878b0eae169c11588c0947f4e2c4604681838a095434045638ac6275a51dd19308ea0aa245bcfb108f9217672f918e90b321743c44135826a02744ea813510b2291c55581e127c62c0a42cca3f116e179c09a8859147628e451683e31f7528ee642833b0bce1eb43ca91490e8e1d5c3ac919303c22a74a188a8690b3179c3d691490e8e1d5c42c85e70f2a194c3ac865b147629647d4875b03c22a7252cca8727622b8251dca3b152528fe8d8813512a604d44cf883703c225aa41bc5e7106e3eea057c0af031d28ee51993b115d522860b183eb114104d68d881349117052c0c446d38af21e02284c8c123fe18ea09ac09d116e04d4369888b0a1228eca2089de9477132454485eb0ef21efc65c8ae292a326dc107828f851e162a284ca3b173a2a7c2f5850891172d9c5a48b5b288a17ac537475b87c64b0a369c5e7026a22dc445875b099208e453685e70c4a1eb436986e70e8e25440f0913b041e50d44dbc4c905a20b5c16d814b24de16de2db84b092a313243bc87bf197229723adc8b7026a222c4a885e70eb610ec4db488b911608e44d2488b8bce2d145af8a6b143607843ca875923263ea419d8c85169d04d609a809d116e46d44458a3f0992296455785eb0ef21efc65c8b0894b313241198a950bd61de43df8cb915d928fe54f85eb0ef21efc9bd8af691172d6c53784c90bd61de43df88af159908ce26485e90ef228fc3df828e826b179c09a888b099208cc52c8a6d8ef21efc65c8a0a94b3222c11cc5e70ef21eb43df87470eae2912119c88b099204d42f3827b0ef218943d687bf0da61b9c3a38757197229148da89c7172a052c52e81e1227608e410780970465291626485010c7650f431a488b916e254409a88b711162a8c0f093e315f5222e2f38fbb106e07844b44135916e26749588949099246d409a8a45134904d64458134948b179c2808a3f89921de43d687bf0e8e1d5c31d8b950b1615a616d93ca826b04d45388b5703c2310c6428b3f067615b429041358bce180c2f6899b188611746428d57025a04d41ab9453215215a451f8a65167a15849e44a3f8ada4d6a41bc3dd04f6179c31286d30472025c3ca875923260cec41b875a84670b5c0c682910465273e65c88c9a3664eba463d337118314042c548bb8b72463a45bc163116e180c23284c31173248424a48b782c6) (ReplayFast.packedGroup 6 0x369439a44cd813618f409a86030c3214242af8831099a1c043bb853f83c2466a266c09b0c7a180c30c855f0a1213340f08f1f0eda1b9c15484750a7d081604d863d0bda08140a584b1107b131c27b44cd8bce133441dc34727a920c62af809b0c7a21c44a8883f052611ec569402585a64fdc01282d68f4b18142aa4777967e20f456c475b8c46026c2f886410c6213ec2078c848e6b0d7422091c508c213ec3169207082d1c9e0f08cb0804b00948a14135a36a04d2380ca7113ea20f452e44ab961e2db417184aa8cf3035406982fe8c1327dc23d8a80895729b452642058136188c45293bd04090cd6012822085d30e2c1eb4135906204d2102c7270315076e1a481da826b04d417485cb0522179c04d8623066a165c3188641095611e430486eb08aa4f441a48baf15ce14041024609951e2acc4fb875b154912ae04d86410bbe058c6a284c309ae02541f7818b0cf2007c06a80b8866b0a4404d88a1066a190423c8861095618245eb44ab813622843208861118911e62f38bc715e62edc28082050bce1de47dd87bf095622ba19ac09b1142172c2f3862315160cd4375845527a21ecc19d83470e7a1d3c23c811b0312063c0a584b119b2131c1ee87270c5a105c2208a2b0e021ddc3d247278c62104c27c46eb96c2290457e93ff18210cd65398ab313ee212455242e98136188c9be8597013618f42e988a10c32157c17483352362142441d8870866b18f44fa8a5d107a46c453842e9813618f42e986190abe2284311937d05221c9c28484fb09ee052c2168413098e063c08d83350dd6217c17446eb8dd6132a19aca0512d2115439a8334940b517c52a49efa76627f24dbca25263e49ac9bd483f8abe18f44a8883f03c2253a4a8ca6914aa20f44f6483b90762d7c57d82e3179d21c65ab8a3515322bc413d93dc9077115438046eb83c20a8c41d8870899b294441e8a64866b1bac4f441358bce026c09a8335114225442668baf17ae0d246b38f10899b04d419a8951013622844db84cd137926de5208a971745254609a833501362f1c5cd88a1176e179ca1748a189aa347a19ac09b0c46165c9be413581360cd409a8a8312a22f1c5eb88a1088218263048b9692a304d4541809b1172228422088c5909e115437589b29173179c04d8a37153622842208b810ada4f22450c2a70135213e153842d08822e1c98f856d106b1d949ae42a78c8213ea09ac5e701360a9c4e4813517ae115432987ad27a21ce43a3834708f22e5c08d8441031211540a584b1098e13d209ac95b054e272404d8135106a212622a8776906b0a9c53b41358bce2d8453987a508aa04d422093c924020e2c2af833b07a11e965b0883516811cee2fe82e30f4911ee2b68a58866b46c419a42e988f61154174447b93de28949f9847a8e6b115439d453f8bce4f5219ac53f013618f430186190c4617b439a8849088213dc19a84530e03179c90083470e01212604d87618c7a13ea39ac53f054e026c31e86030c32157c311937d0bda142427b84fb098e1f9420988a5031e052c08d833508a62124174c2e908f20d1c39a87611449212608d855f0e770ba423c83470e761cd43ac87471e3e12c40f08a788a7f14fc4e3483d84f60b8c956883d105f131c97c453f813618f430186190abe253c2f393c912cd0cd62f08495066a14fc8c647e582ba4ef23d2c27b25551dde41b92010a3229622c3c6010b0d1c9e04d863d0c464df40c5841309f51bae1a3856d05d1161e31e85790c31142631e886089db1efc31b42398cbe4dea0edc34716ed04d65b68b6b0ac2296204ec44501c1026e11c809b013a076c5ed813517ba13b42ef82910ba62a9c57f918f023614242428bb88a13179424f847117121f9413c8bd889db026c04e81db026a2f742768aa715fe141e22e93e489db08e404d809d03b62f6c09a8bdd0bca2ee424f8b89154e1de43ca87bf0eea50fc5ec860507162bfc2f287790f3e1bac3298293258a463c2af8471154613f42ac81f7109e4edca3c4239813602740ed813501a22f720edc09b026a02740ed8be5047212748da8bc08473027404d81db026a03445f241dba36a027411c829103b6179404d84ed0a0e14243bb84c908aa161a276c09d04720a440ed809b02c61c9c24e8a9509da463a393c1db0472347c263922f0bea18342ef816309861e748a4863905b60b543b7818b01ba1c9a2c3c5f50bca183466f879f0f3a47f43cb91490b0e0a3a11cd1b504722a0c0ed85e5013602743d28507893a141c5d947a58a1213242fa877708aa21223bbca9528322bb2284caf728322a7a11cc1db0136027428488b9236a08e2284d1b503b6026c04e82a7047317943bc80d10f7e12745768b5327fa2eca0edc09d013604d455885eb0472177c1488b0b03b62f4426487a483b7026c04e813503b6058c28484c30f7e4a8446242398472026c09a809d156217ac5418bd109921de43ca87ad0f7e1dd43a389508473026c09a809d156217ac5b48239161617f417188b928122f4211cc09b026a02745b48ab10bd60a9c5e884c90ef21efc65c8b0a8137026c11c8aab026a2f8404e9414847308e42ef8d1111421ddc0ed809b136e20bc5198a05147217e422a8f9a936f22843bb809b105e08e42ef816309860f746a284c703b6140404d8a050bf235b2417c82f27f62baa450c96b0137)) (q (ReplayFast.packedGroup 6 0x5ec0bb8c3696972d2c0bd81771d712d2e754817d1f492d2600f8082968f3a2c79281791e612d1675a81771d492d0e26a917c968305ec7d04b3d93ba2cf259fc17d02f63eaa59ec9e10ac2278a59dc9e127f225ca4eec56b0aca277236dc04304623ddc20441b983721abc36d4b3980720282597c1d1198d2cb60868156962b095c0fe4b0989724932581c1d30a86081a580c4a902d92bfe94c828095fb065c7b24afb864a109c1c04af981a6113257bc1a902d52bd604580891d412bc60e1822b07c91c9e01980310e4d04e60ca92d702712bbe02881f103da2bb62c9852c95d704041e7845095d303d46064ae58a1615d4297426983a609a436a4ae181fe4b923dbccd10702003400987b695bf0e6c61e4adb95ae130ca238530856b019403382b495b309c410541f380be07ca56bc5db09860ce41f74639a41a18e256ac5df0ba6124a3a9c4d302ae48fc3a94ad3834a0bb45594ad188d21252564d1a324d633f2563c5e526512ace07b842523e52aa628087590eea2aa428e4ab1a6be1622557c40b1b2d2ab631e86189557095c8fb487390e62ab42f58aaa955b26644d2899d286e268a555c7790f7e4d6465c898490e725c44b48965286e25ba3b7c2d30b960b540498d850b2a1dba435c5950511193e190804b0c9d21a60c2816c90bb018c96a4853a3860822422c3f720a1210e215925e9083108c92f4813812609a40704805884e0c941bf475d875e0fec634473789c6066465746bd88164c2c05b460d9b8632f435e44e981de01d20e4c1c90f7d11fe0908ee480c3180c23f8061108a180c439829310b9018623f86050ba213a403093e510d50186302847f09d20184306873710a5183606d917109ba367c19d83610c1a1cde2e893e48c1b3c8443444e981b6210c8b884dd1b3e0cec99383611e42210223fc813155601848b884c70be601bc03581430236203424e875d0c1a13a43cf842d0e6e11fc19d83d310092aae3018822955323040ef820f04952a6e0208e209533108c5964a9781663272548c595266123ce0d588f2881303a42044a458b262912546c5eb27112a2e0338dea950f19046c648ad80ca22b2343c0410d0d2a0e1d5803f00e92a06044922a94ff01448de4a79850a0a0c0704a7780ba0dc2539c21b05a929c69b58b7f09422ef2536c4c923752986053933c94bf023c04a841c94bb024404a84c2918b079c72788c51cd529668c6849494af17442e981188043035c06c82ff0041293e07c80b890e314341ad852c8e6b21c439a4a4d9a62069c0c54a4987da0262522c50f03d214ba45cd22f117200d2520c03502be515a51dc21322b528e626a8d1a94370a5450d4a358c0a4d2a518c09101260b5a3ead0810faa407a511d1c90315280e04a8a02943f06ac1694a1d943a4224775822f206d287650e822b04623b7a50ececb045a40a24fcc2e305c227e250dc2e10585285e94880988a1305842844a158c624bbc0c54215842a1302506c05f0a5903ae02280ea9417069c8e44a05a38e062c0c7809113ce043c8f5805d0132280e195803490932124593849f165d212624e884893eb49fc004871e93df09ac11349e7806600bc90f89b78d7202624a8c33707d921c69df84a110e1232695a9170918b0e5c72b48b988da0584450c3ef098522662e9927d28a521c65698ad7093a2b6a3b6c03d18511bae375876c90bf0b8455a484f807601d23bdc77b24aa25da424c4a1164520fe0d58496907703546354837944e1274511483180b228523d3ca2b1492126c51b477b85c60bac4c5477780c220122e0c0670b811db658f82eb15a104b62318035025a12123adc0b308351d2e2f58cf88e6b51fc579472785420cba380cb1505d62b1a375c2e305c22b0a304c6ed0f8115be08881130bc114fe464937a8a3f029c0c5450988da12fa265c2e112bd11e652782eb14c10cd626c84f4840b0bcc628402788d60fba00bc017004e01ac037837707ad009604d8135040a190427d84410eb6009419a85f5172211e424f8a990e4e28d223cca2915b24fec53f43358136190427b87e5098e13ec2208445085a1d6c90984790ade127c5028899013a0bcc19a829110be132a23cc09b0c8213dc45087e5098e13ec2208445085a1d6c23c83350522172c6c284130316063c0a5811b0ad6142442f851e866b0c641688261066a488223cc56b1c0d009604d82050c8213ec220875b004a46c45e38a4d15662e5c2b6853e804b026c102864109ee228427d87e5098e1104222875b2362009414885cb08f23614427841308aa062c0c789b30296046c1a391af0961009604d88a1004a22e40a5884f08aa26cc258874b0ece4c7a28fd45f13f9142628085e712d2281422a84b10f4e1d2c1a3877b0bfa2942266c1e11f6912ae664841a840b081423dc5e7265508162f3820508f6287c11c8a0c88f712ac280809b099a1c04304847b0526117428f447b88f62b6a266c4ab0a02179c04d88a1151613340f086eb08aa194c551883715a11336539823914bd08168da84cd013618f42f38205143a282c2fe82e3107a49ba102c09b0c7a228430186190a12157c39a876d0eee1154102883b052220c241dc5010bce20ec4f748318a02179c4f389e9263e17f490847778e961d3c3b387c51db2285c9bd89fc8edb286c4db8a028e6b27b45008293107d13368da84cc8e03) (q (ReplayFast.packedGroup 6 0x34ac93081970332064c7408e8d1ce602443374eff81ea108464b91871d162b7c695872e9607094c12a82571cf639e45818e909d9700f47654edf861a39fa711c02b039639dc71181d3003a020c1e38e8f03ae0f042988cf91dbe0c8c1e28e891d1639d4273833513a93b7e73d8e771cfa092411589549c47074c0ef810101fe39f412481d31cf608ac7458e891cea139c6178c2d1c4613d44a94ed98b4639f2765c0f100e93ad61cd8e8a9d530684738487f90fe020a752c3c11a6d0eee04583ba9cb7101ca234e2f8972467a716c1951ce138a690d8e70963749741c2466f9d22326462241b98cde0c140cb81b8959b090c4184abd877e41c240cc8191c9e0e7c886481987260e6473145038a062062507c2e1131927ee4fd8acd05d62c6a4fdc2e305c22af24fcc9f913f60bac5074e23891612348e14b1995960bac58c4e219c423d5c1fd8e889c430ff41fb8e869c3b303c5db8c1685f717bc17d4e1b803e4632703c109249537e60ca813c9bef4ea44ea4df580be0dda6f5c0e52451378e02a813691c317c44704bb780b217bc2f88bb69b93017409b4bb786562eda6d2c49d13a9368e0238de491c323844d54d978bda0ae46c14d8d80b22e72495c92b115a35be008837e9adb0b5c0d382d09a9b3c8c47c4abb85c20b8c55d421589ba0854070416b822a05aa42fc2e310bd34fe4b093d9134134de02980829a370ea488d41f386ea00cc0f94b47803a00cc1ba486782424e7c8c7480788ba4e3a401c3bd0a590a96152855f1006036401586d50716036468d42a5900e15c415244ef887613ba42ac121231d200e42a82a48ffb38a45a347fb86c236b23fac0f715e11fbe4338cb88f9b0d8464242158c42035c04a809104291b7e04780930c5a093a173c5e71f750b7636a8554854b209c17380d901ae0a943fe82ff28a90a9617386df0f9a1fec40180d901ae0aec16e82f7054a3cb236fc7ef054b046c3fd88030fea0a4c15286df1a6345249bd47ef811e02440c342e78fde035c06c855f01260244a2a82e720fd34ae92e880494bf164491e835f14bd347e29c8e5a99b7336c68f8df5045637e268fc22d045e387268dc59d0aad33f62e9923899f339dc28c8e8299bf05e40da4cdb9bee386c1188e2c99a3164469f4ccb8b2214b2664c24f04a24cfc9104cbd89862bdc25e4cb1883e106c19d83dd1135328e12780fb016d327616785e099130a6408e82a498d717942b2878e98a330946288dde8f234bdc3c84bbf873e0eac5df40858b9618bc049808f146209340424c698242236a5dfcbbf1b8931461cf8dc4987b0d244b24c378b9600ac0498019011e28c47948084979317bc2e185ed0b922f2424a4c3381e203bc6b04c15864615520ffc1c103fd30462f785ed0b0a360a606c21b05a1011e08d804702852f8605d838497bf017c60a837497b7500c4ea4bd98b7a0a8a5ebc075250606f25eac5ef0bda15fa5e5c3c30b091a1e18c82b88ac703b403a40478ac6170c31585c9008e11d43438bd51b62474464f84fb1bbe38940ca924f0d5a2ba40ba8bcb078212525eac5c30b92473c5e74bd3a49e04843568ae8979717b42f891fb02424c9449f849f16f51a1e2f785c30be2172466e8ccb00a62b0424a40478ac617bc2e185ed0b92011c66e8495078e1612023c0471796139c2b185c30b9212545e99021179e314c6ef8c9f01ce0404225810907ea1a1a5e9c3c7078a377a5e7c5ef0bda1612092c5ef00a207c40e681ef0c5e408437d824c808f158c31584df09f6011c0928cdd0df232ea092c10117a60ac48108083187600dc073817d024a3222023c62b09f6137c2b185ef0bda011c5e78bd32042161462980e702fa049464f4bd38ac60e441e784a30e8249147128c9e979f17bc2f68cdd079e16125e5c5f113812f261c5857e978f02ec4024bc581ee0a025e0c5c30b92136c2494bbf9b62017c5ce4bbd84ae35c25ddc1c116292dee5bd812112592ee691b8708976f10341bb4ba187ae0f645d08bb5882233325d9c3bd078636c25d8c1a11c452ebe27f8f9e950703c45414ba98c56136427b4ba580a6284a5cec5ef0be2284a2b1cb9d174a127c24e8563173a17bc2f68ba9024237425d4c5ef0ad623aa470c963024223822b1c62b175213ec2f789ad13aa09e42b14ba98236170c2e48495031e050c1e29020974b17bc2f68b3d0bda17bc13c8ba3a1aa26ca13cc5c30b9209e25d0c0fd01f20f625cfc5ef0bda2cf25cec5ef0bda17c44e1856b13910b1e14a8213058d1e963d29377071616125ccc5fd05d61eea5c8c63724d63c7a5c4c10f1c052aa613a8aa8970b130c6db84bc96ff15748e18bfe96db087416b4b6b8b2614ba50fc1a9143d2da62328950852f0a5c1524b6780c603bc12a814e96cb072c6634aff95fe1bda5b1c6210c61049608481950249293e0268a4e96b7015c6be4b45936e0cac04c4b419aae017424142c185d60a6c160450396b62d045a243418462004c00386bb24e21acc20481e50a060d047cf4b618b2214d25afc40b00aa35f25aec5610bf646aa5adc17d16892d6612f820096af00fc19083fb259a2d524a6c22f07f625325aac0e500e92d4e13682268c6b18d43ba8589283a16c432f46358f861e542d786368b6f13248a487470b6e18d2433d2a910cd2d462f48778969f14e47af417782ee328c0be8c3282ef) (ReplayFast.packedGroup 6 0x40473a806b01b608ec73e866f01c20b661338e908477474437c810102723a1403580db1d060e5411d8e87012a038413a8e771d2209b47908e7a855722b41bf423b82723a147418395160639d4079808d084e39c40ca892a827304e400f823b1d1e308412dc01f0caa39f45818e7501e60cc4743808d06523a0c74484191c42108474584e7074e10fc44b872d1c5a1c7a11dc13906623a1c1948e83063a08ec7448e2108423a241d482171cea3a2c273843f0e5e1c348288e770df63b6211dc13902022d2209cd18d02723bfc73c4139a31a04e474782218a823a4209cc22102723a2473a80db054a08ec12982570c6639f211dd18d0a6e39c40ca81f91d02085c1dd8a811cf6192c739422182723a2473a8e71032a122c8c6853700d6036c6178c2d08423a447438549012a07e47408c4504e60c0403e945283f30abc85a8b58827339d47388195231a14dc03580db02023a4483892951d1e3a0415282af01c204f413686931cf6480c82b40db83f237cc09c839101b63a240698e8b1a6e0e9c74141f98272036c74483b51d1504e674582ab1cf2036c74481f9084a3a340d58e811ce20abc73a81a92142085c273823b027107e606d8e89032239d40fc8e81034e06ac73890a11d1a1394745927f0d2a1d1425384a316a217d427641f981b63a2410b81f9044239c211dc0d301be0c0c182828d1cf908861558e7901b63a2410b800b84be002a10bc0f51ce907e629b82171d0a036c74481f91be639d419383c707823a3c7418e8b09ce3a4416c82171d0a036c74482ab1cf2019c0c882210476053c38f87550e5a10fc1fa91a10952136c2698e8c8477085c7428331055639e412f8e81034e06ac8f0422181b63a241558e7900ce064406f8e871c420c8421f872f0e5a1c3438f884504b6095c73b8e7b1cfa073411d8220864f39d410b8e8501b63a241558e79231a363c19483331d0e106404691871ce22a2c74081a7035639cc2628e8d095a2dc20fcc385055639e412f81f91d023cb419343858a6e085c7428e8b070a3a0c8f18e8f185600047944385807e3ca216cc08b086639ea145c3931871085e7388e8b1cea036c744839b08460aac73c8067032203d427382170d2a493c38d874506fe0e14253800d24c2095c63540db9cea036c34a8e71042f0aac73c8df905b2388a06dc71b01b6085c74785c11be60aac73c8391078a0f2c7428e830a72452a06dc5c11be6034c041801f00360ac410b8e8f23a233e474180db01ae2be466889af075a3a2a10bc5c11be639d41558e79185e30b41458e7d04ae03cc10b428b879e034c06f828b18f211441ef8af8842f17046f983cf055639e410b8e8d120a1e6c04480091ce6069c7388e810dee0abc3db42179ce206a473981ab1d020aac73c82af042e1ede90e87b6920b10ac6508e848f6f3a041558e790b8237cc37c90ad1ced1e6e1558e7900ce06440a791951ce239d41558e790dee42840d38a8b1d011bde0c8927e8b83241474081a71cea39c485085c1232a1e6a2e0c7b71d1e241474081ab1d1a39c40d390a11cea03b47b285c11d0a32847398089055639e403381910cce1bdc73b898f029d32862148e911eae3a1a4c7c2ab1cf2037c12d8257194117064828e81034e39cc0448e7501da06ac7468e7121420aac73c819101be10ac0d185c12456465473e825b0cce39ec37b898f1ced3d961c883c91d0600fc8e081a2920b24147384f57866241c2482c2ab1cf20abc0c8813d0d26480c1558e79055e064406f92e1215a24140778e77194339ec73e898f847632323dbc7b701da39d23dbc98f055639e40c88ca11d0a14e41d287b704be3a0416c8f2da4324892650cca11d0e02344c78e8b18570aac73c8c2b1d1a0ee491286610cca49148ea82d91d0132861558e79131e3cb41de8e83007e3a4479482571cfa0e2c6504f29855639e4033819123e2022473981a71e513cb619882ab1cf230ac06f8c2f185a363c1c785371e5a3a0c01f83b100ea198491882ad1cf6467c8f0846502ce3cc68f382269e5b034c796498f81a6030c6158e8d08523a1c4c7839107623a0c796c4070899263e061898f0cc24892615c2ab1cf206440d58c2a9e5338a47404e23855e3a024c7d24501860aac73c8191131e30ae74092e11ce1263e0d38e751ce242843cd498d81e639d216cc191034e0b64738488581de1bda193c1a7110a39c2155c2ab02850b66850927e8557064406980df185e30ac616820b0daa09a429b801d03ae07547118e7b01063a141c88e711e5206ac0d48e811ce6428416c82bf24fe25d434a880709b61c6c4c6898f0706115419382aa9e53037c36a8e23092d22164428e7290bb03c442e4f25878a2d248b44c058d861c6c8a54203878a3a22007c5a31d11002e0d08065055e002c930924b250a003c101400b8012002c6024f21849208ac4a54f119db23a2277fc54f1d21317690b80748c970b3403781ab04d6192c73e8c5d1cfd192e16681ab2286192c74384b926d9192e0d591431d160194166864b02ea4c72009c011002649fc90e81fc8e331c5c38c9195240649fc00781fc93eb1cbc396924f13e93ad61e38547231919be00c8095019e0a947438e8f01060f3c74483c70cde3a12319c06b0c650976045825d24c1080690b82009a57485c912466f9d6a03d40348421011a01ac77f8e7d1606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x463a4c6c605092924ae282853c906b20d4751490590b21692464c45f09aa32441958490915b0be486048978bd234d2434c45d1aae120c02e837306521252422c5e525bd20764a7849d0f92256c40e8579129520764ab855f0bd21de43c587bf0b4a13849ac47c98936253a28ec5eb0f2a18943ac86e717b214723cdc19503691bc62a18ad88b7f0d7c5b042c38f7e1bc43a485bf05851d6e3ad879b13751ede04b822d0fa91e8e017803323b633441ba479ba3de1d6c1a189ae8f1b08c411690228eb726a48f7471987fa0fec87746f7915e1afe9358ea28d6f19046c24693875e1cdc94185628a972ba490a8be689cb062c02a8188831b016c02b818c898b043c0b643e780aa02da061cbe30185055e02280e702f245940ab43df9fa640fc271903c87770d2428d438588ce0e3424a4381870208b4117903107fa40d21c0c3810462420c1fe90868703408c1fe902681b7036c7768ecd04563b8218bc641062d0d7640c83ab1cad0c9e1f18dd909650c362b084ff0b4a1e3428d42f186ba122216cc5930a650b062e88d42851b057c16b823f030d09b60868b3084bb0cec1ee8a968427084c16042218252374a10bc595013507fe20e80fd016907ee2f88630838b16543ad406180c2232209cc10f10d1036e06d908b045e40e206dc231045a40aa061cb8f156d01de20691f4800b001464c8e908027035436a400f855e07ea002c1391d120014742806f001e37cc00980771cf2263406d80c31d02450c73d81c50a6e0ab4918866117e63a2a0e2c38501873aa40618e7b01260014742806f01b603841368e90818704e474480c3000a3a1400980771cf2095c0078df3131a018c04583bb24c214dc3328a831d060ca48c6800f1be6004c1c884e48273030c0028e8500de004c03b8e7904ae003c6f9898d00c6036c7488139054a03841368e7b0116071493083bb0cca14dc178916d1d05071674880051d0a01bc06d8139054a038413983268187030c0e28e888187030c746801300ee39e412b898d001e37cc1f38e81000a3a1403784211d223a1c04a8c44838b3a440618e8d002601dc73c8257131a003c6f983e71d020014742806f0a963112061c01300ee39e412b898d001e37cc1f38e81000a3a1403780db08523a44743827324a100160028e8906f6004c03b8e7904ae003c6f9898d1ce2030c29b8e910272157c15283a5038a10ac74681ff1d0231147348ca683ff0abc5ac86bf24624654330902f000613a2061ce91000a3a2400980771cf2003c6f9898d027214e41d284331cf634ac1564005802601dc73c8257001e37cc4c680db073e108c74880050a6e07fc73d809304da038473880c30f92085a061c1a1018507fe03b8e79001e37cc0098257084626341cf80050a6e3a440ff80c2842f018c5f441ff80ee39e40458423001e37cc1cf801304ae26340318ea917d101de03b82711d2101de03b8e8900da1a4c06d82a501c101de009827500ee3b6474740778d6e036c7b140139cfa01dc03781ff00263a3c06d82d901c2088440e407780261a4c03b407b889a0f7c22840779d0a07fc06d8e89042e3a1c03b8e7b01260c8c73c879b1ce2003c6f984c500f6097c37b40779d0a07fc744807704ba39e41868e7084bb004c74780db07023a4210bce851d12108c0078df3073e085c0ff80630e321e6c73d828d04ca3a041938b1b04b91e6e06d929f24411c6606d8095064639e474281ff1d2239c418683871cf50c36211800f1be6085c0318e7f061a3a0419382af04ba4a1482b46f79dbe3a0235bc5431d21191e13492c7049d01de03b8e9084b700f411dcbc700e9080e35b866883ff14dc2cc8e90837707fc06ec03d18b9004e73f81bb002603749874013801e37cc0368e7900263a0412f83e6837706ec74841c5874a00120ddc2a50375003e12d8e8f038a003c742825b1d1e080c73c85391d220a9403580db047639f42d18e8923a20384741826d072e39ec60282ac84773a4412d8e8f054a01ac0ddc0db0375080e748825b1d1e0a9403580db04e2038412d8e8f038b03fc0808f10801f096c7478e91047639f40e28101001d0716748823b1cfa096c74782a51cea01ac06d80e104a609c413682731cf239ec74081c50dee14dc0fe92850db2191c73b85a304060ac237bce91047639f412d8e8f0caa003a337ce1b010519560808f2484b71bdc74886551d0a0f1c12d90708cab195473e8b031ce21bdc7448e75042e3a2c155c423032a0e6c155800d12550aae1cd82aa8cab39d43378e9101b6195237bc55f0d2704e4748465584ce18ca155c1950555192e2118393162d13964c68ab887cf39c40d08e2882733a3c0a18c21079e007c8388139092d0e0613885431ec5030e5998e8081830ca455e40139ce20a944c68e7d042e3a2406d84e50f463a141d280c3017e03041f3806d1cf214e400987190701170608181ba8a9700b404a82a51d0e3a3c2138e850a820f0c8c644e5931a0b6473e44c5832a39d21c2ce8116663a42199c54b0aa21782193cea91d010c7626a91c88477036c133863300320a9432a8e8e8377099c07041399d16040409c8e851cea01ac06d823b1d1e0a941d080e1063a39f40798e91252a09c41368e811cf239ec0cb83050a720ab435f86af18f606ea18ec06b0202036c74782a501c23a1419182671cf22d3c2ab89b08477) (ReplayFast.packedGroup 6 0x1f400d81410aa22e743378099066621fc249818f098e1b5406f82910132093c24386e905420b540b684d5083a112c1808db9151a05dc8fd873506d6036c3c68653231e196c9d8892e86d71e9c742894e82ef28740bb843708e60dac47a8d87145511ce5178d8711ed10de51b941914010c061808473143a252c3e484eb086e44aa275c9ff143213ac47b47c994660dac51644738fc2252c3e48a33148628b45238bdb08e51f8606d878d132e1ff43f08b7316f6027c00247fda092273c48447e1836233e2180c1770602036c3c68a5111fe29ec3f78a648f1b0ecc1d68f010f1a428a180c9ed13d2126c4f84177943a27b44f4836b13d501b60ea801d17fe01f400d90210282346c5ce866f0dd218bc2e5818f00da09a412782d1233e05c4a2887e102ee41246798d071a020eb4470406d8b9618bc1808bc100d90c061688cbd1242317426a8451083d07560ea802f002507565ce81410106040433780ff01a6035406790210aa2346c374806b006a07540e982490602124c26387fd0c420ccc31785ed0c56107c15c831912421f8416d80471cfa36ac6f285191a011ff6124854f0dd2467c20c88f9066638cc3fe48f9829a02623fec1870fc205dc02390491a011f866328c71000a31b44a68c5e8603074c12481d50912153c37484650916467c27a8ec30e220c0483f8b8e8603106427a82490602054c15b893d07be152c1c08f271e462d2c3f089fb0a323b3a1efc249143a1ff41ef88f887030924494904907e60e04762493d89ea092489b80db0a9727e47fb8d4c82a7092427a81530a961ff47938f230e6a2d2c17583ad08ea2c8a3f0c17d02f63eb22a5ce1b122224f447e89430fc224720a9ccc502a63d7c89b91192262406478a8b3f0212152a761c187013647225cec66f1a36014c1e08329173a050476f918c973b0f041948b9d23193a761158ec2973b0f04029866f1a3601ac1948e9d0aa2153c5ce845d1dbe04ac77091c3006a0a948704ee1829a2d1276fcd571d3b0dd41b885912351346e02881cb1d3a004a1cbc3971a353b6688a9121072644a2764c19503423fca755c087011a3aaa74ed2471d3a3b249234ecd985a121a764c0511d913b2e6db824c9d5318842f0846d88da11ac01a4e9d9d52072c02881f10a162bba0a9cf8b1f2e3a747b48f1d1f3a054c7c84ec98396488a754c3cd1d513ad64ad827b134d3aa61e081cb00d6491c8a28eb29d4701440f84afda2263724299405780ae07c20cec19d033606540d08fa2833b2bf40c9819d1ed52bf657e8f60807701d4409803b00093a462f5941a9d1f15ec3d74e8d82d2046623681188cdf0f1c75a8547006619bc06a8206801f068415790b5001d3a2e0d382cb02d52aae1cf8aaa9d13034c22843dfa0920fcc1ef4e87a04e3b2411690349d0b127c24e8a269d033a0480784e12029004e00980829d0701ac00d807d01c209bc16a82a09d03138c80a4e7f8c0615fa73eca8d24da49bc2fe8b0a9cf70be4a2988a49cf3465c5884e778206114240ec81d146539d64c08989093a25f26dbc62d09f53016602927910091f1e3e391a2822f045c6db848498f706a48e580310d7131ce059859528a11c9e3c0860308ba321463d872718e539ce2f387789ce315d43c04e578286020c07f8101216139562bb91a89c5b142c16c4cb9857205120e4c1c9197138a62fe87ba9c47023c1244e2192e604844e44e1b8ad644126fcc5dd268d37ce2af8e08947b291451e48038786200a6eccdd90d592b0630382b892a346844a88494920f017c2958ac087e7241c1f94dd9a49e2c42483c2e105d6241a60ec0e5183936f622e916f090536a64e0885511d1350e23284929a6b2fdc94e41f9834207e2695c60308ca13542494cf9a022168c7f84a698bd217ac53449358bd217ac4b34929926a24dc24d8928954f2a9c48181b114dd13ae2758cb899bf14cc1df852e994311945c28d5698f7180c24a4c6b999a092262ec465092130be2e98494985b04ac099803496a3064c5a8492b8bf624aa349c03f0d25003e12f800e855703d415548078be2201a5b3c08b16cd30ae07792248d7b03f435e40258a2e009209ac5170269301621392ce97e70edc7654b558c8213da145c423051521fe07f887e850f040c14346c5811e1b12409c03916a901b60368812804300b40104af5810e2bd25f4c45d16812f9e2e685d50b321564310919f252a02625f1d1cb021e05bc8e38091006226dc0c782651b512ed607e8bb494ff01ac53f421f853a087a5e3c33127ad2e3e0e99480954717ac5514b7181de32fa010c01900412a962f285eb15492d8622e91b5097a05b25acc05b23792d460738cde969f13ec3168416967308b459c4b4980b20cac20683729033069c8a14311862218c21a0c34110320e8c1cd83951c990d061a08b49075e0e9c72a4b49a1fe0ed4724434186824402598c35f082d2c6e1e783cd25a12c5e137820a96070ca49214abd8d66026a275cdbd09d52ade28b857e922713244894a818c024d4c93391a904e24bb24d8c0a702091fbe0d887ee86c704cc1b184868cbf197c9ac49af86a6120a4d4d17b0c15263e08d888a8d77367c72d8d228d6716546c2435d88ba4b8c241434186ba446a14cc5791095078e2c883eb06b2107208ec1c100ce08c402180870d760d0493886b30c9204ec0f18299023a)) (q (ReplayFast.packedGroup 6 0x2a1c38a859d1262155c1198b8f0da924f62af811f135e4b6449e49af854a157c1198c0d01c1250e24289af11e90596018801b10921ffc10d816501c1047e2e5811e927b2a142ab82691ad922b63bd88ac92630e2c75985df143e125a47fc455253522f64908e5b07ad22a64f481ec91330a7c746482f88ca3aca38ac5e50bea1dec3dd461b917a1c52275c605071613aa283c6050c350db6149918f11d604844e1435d88ba3aca068c0d114e9084e26a835c82ef0a4c42a40d18abe05dc5ac80d1148a164c43882a5121105de109857101a20a943038a250bca1174538817714ca27f48bf8ac4842703448da82130c8203445678c850bca15c43d6914901a2157c3038a25140e0cec1b688ff105e4b4a1b6c50701a1084e2f286250dce2b3c1b685710abe03443038a25140e084c4a18a2114525104513436d83be4ebca2c42138ae2157c0688607144a281c2f287ad0dde142c15286e923520cec1b6835b0c5222a444c8212915324c45ba8a2b1151084e1098b271642510449e4acf8ae225e2532c5e50f5a4f948a4937b14c907ee2ca81fa94e3142c302845d17d232141ad8332940f142c592492f89b20d72486c5f1125d242647a8d5691332264403483d940e24344548ae281a32d6428580d10abe51642b88b6b03be17949d6897881a303442b889aa906f24246db45d983be0cec37440d181a2127c5ac855f107a25e45679459274a1ba48d4862d0676127c2f286250ca61b9c37a8739262a046c0c4814b14e2176441b4a7189f62426418818e8bb3181c538809b058e176241ec0d116b2157ca2c849f0bca20f40ef8e910c4a35a4484483d893e12742f286e923520cec31686250ca61de437387390f7e4c545bd883d25a52df6232879293a30f8c9d54993a5222d12161c9d9132623bc16189d096e70cfc2aa4b598c0e036a5a5d17f12892cfe1ac8cca9663237c4c5815113392c961b38cca8907077c241411982520462591c5930e7d29062318a4095f315944e24acf8cb617943294ac18aca25ba241c5310bb6120a523c565148e275a554c593117129e62b28a7913ad098e1318c8c950f03542274a758ae22df251ecc9908a127ce26b84f893d3006c1b68a3d13e523fe4f48a75115223fa51ec55f10e217bc152852d0bb617542e78a3c91f30d8447c4a7b834e2b3a53cc96f11da4ea44e248f98abe21c4152852d0bb6143c47c49f3854a157c29a852f06da226a481c9f31205298e090889694a3479c1254a47893a2712521c45f1709144e02c818e8a23144c2ed8511148323d424240578496015c1264a3d91ee121a519c1ab01c128be41183188233058408c4a2d88ce1e4a515cb8b08762dd2512c0db158d286621d88a885870bac53684c902a20b0a501c4c706b9124624b8491071a363a4ffc0b3031527c60a88d3493db190418c49eba4261f224a6c24d03a2015a4a5c5e71f3d24f65928ab5127a298a4a1c9e9144a24f622f93e4925f11743c946838d0624bc1fc83f71de124be86483fd1de51a0e77a90d907f6432a180c6830495005e00b83009253005c75448f9802e3b32199c017066523de00b8b5891eb005c61648e1802e39ea45cc0171479206600b88188f47005c3d1433f802e0cfa3c9c0170f25170600b85c09137005c6934215802e085242fc0172699212600b94689047005c53c481b802e22e240bc0171481203600b8a02840b005c102412d802e04b204ec0170139202600b94528fff005ca2b47fd802e42a23fbc01719a10d5600b83548fe3005c91047eb802e450a3f0c01723151f2600b8a868f4f005c622478d802e3122070c01701c11dde00b914e806b005c01a4463802e118a38ac01722891b961f182e68d732be427c46878b2a36e22ecc849165115462ca80b3049d146e32e8aa90b4d11b61f1889a886f445c88584ad1f8d076e5c081db1725084670b821110c50d2e1a5945c8647005c97e8d45043a11b20dec357090501ae0818322802f005c8d8806a80df0c7c1a6406b904601bc03541b78b222cc205fc1bd017e06da037c06f22e239a4263843689d739a42ac406b903601bc24b84c7256d005e3bb92db1582005c41192b91019005e28d87f725b61ffc03580170abe13ac2f685790af6185c0a1811b238e09ec3f8881b0fd6205c772915309fe1b94404875907750186059859504a1005e28d846f238e01bc03583d909d6018422080171bfa152e2c9937c8a3701bc24b84c70fee4ab43ff44eb85724b6a239c1990369116627f8458886f37cc653441d89fe158428d423580ba08d220bc5e726c9047e2ee85d30bb2177c2ac811f15090f7e21e843b16410e062bd83610c3218b46d6436b8af63cac2bd86190b9e14c2199c5ef0c46510c9a643018be215bc2408b5883ab143c0e5852e830f013c041415397b625aa03ec0db1b0500663378d1b173a1ba400c884b01b6153c87040198aa2153c68d8b9d0cde1ba40a0902103aa007400d807d17fe00642ef887f04d21b5412480df09121194245919f05a247240c38153057218646d7862d07be1c5420b854b127a0e043c68f2302ef217c4cb4153830e364c0a98b5508a1036e70d8ba280db405c273912c803309a40ea801d17fe154433780190c5a186443f8686803301b40ea801d0032036c8cf86b909220ccc26d8e2f1d05036e8108d1b0a9e01b40ea801d17fe) (q (ReplayFast.packedGroup 6 0xd141a38b9a91f744e447d493d8c7a187249dd0f31c8e0e7c87649398bf62412497cf310491233e6458494917318843148099168a22e2462c38d023d22b62088e89144522a645489e4871f0ca41c744f1895a39821d9c92f119e0ee41d683b31c99079e46281e709e222b2498ca35145a00d2497c8cf125e0ebc1d38e66925f394c1da9110921f00c41ba4903887a10e44dc48cf919e240c1d483ab1cd5240e73183b1225123ee5bb843b171923e692680992476477c9d348e59a3e38aa101c2031845233e88a910d076e393a464c05d06e907ce29581f2917b4074768822f20a90b0e16189869173107c8be4315a5220c52456c1e71bfd186e2ed85d10c3522a64de83e313a5219e86b906d0a724382430c6212415217e220938090b7034456348498126023c92c483da042094241bc5f901a2182c698879c905f310c3fdc8c919091fde0988a3111ea1fa614e821d05ae35b426247d386aa0b623e6c34908d91ede10e84428aef28d43c941238aee048a3d1c24f270e09423cfd2d1101a07123ccc0a701c1193e072864e86471f4c191478781ca2ce22abc02b0aad14c61c88530890703d4241475d8fee1d4e2868b3e8e7b022475547158bce194a374c62310bd1aee30188688cab01944fa464f808a1d720cfc19f0ea5087e015821e8bcb15d454045d9807a324a146c29f0519159613a87b68aaf00743d141b981e606e2298c3b7177d141e0778afe8907108c56f4471811a193a22bc603178d110ea2a884887c3007c058805d28a10d761f78a42865f01741bb42f18bc20cbc2408a7685d30e342ae427d8c4248bc5be413f831e043c0c540d18aca04fc4c280d10abe09f409f856b130504fe17491b5027d0ba617482f10e2a0ba42b585e50ef21efc969937b098e2d544d042f185d2181ca0c8dd085d3110c06882e90fd2157c23885ef054a17943d6875706ba460c283838b08ae048c138811f01361b5400e802f03aa072c31486e90f260cec23282f1093a271c4da83e1137d0bc64dc895313b2264451d89ca85d3157c068856508e22b0417482f088e30344238855f04f911c609f80d108e21f3457c447195820a4c2fc855f0bca506431281c70dce046c23893af22ba077c27e8b6b0a5e20dc29842f18bf2291c9fa417b8c5a092a0b2c20d129d04fe0b28ac102ca236406881650c0e37443f48971027e17942af896502462a744178945067627444b4416586ba03440b2856b027e17942af817b1306277c47581c727ca0bc43d687b30236114c22f89bb0e8e1cac24489cd06760f8c9e6915082f736dc3fd416582ca2be42b2879e82cb05ec068835d027e17940b286250dce4ebc0ef8db71ca905960bd85e50abe236c4be8d6702c90db6320886086bb0db41ae8ac086db0db42b280d10abe0d7417489dd06bb03441ae836c87c30f8c3c3436d86da0f841b688cf12d50f868c1895c86db29e41f080d10fd20db21f0ca7906da04fc068855f07c20a4ca0c8a9d02460cec6d485e5093a23944a78a1913690f8630385e5130225ec46d8e7512fa10ec48a8a63098e114c9da436d8ad6155a174c36107c226120b2ce910bb2219a09fc36d01a204fc1af855f1996143c2df859102ca22a41b680d1027e1104174413f86da04fc221c7cd01a10f862f2862505261b9c24182a2827f0db4068855f027e09f4560413f8aca05941b6842d01a217942af827d027e1ecc3ca86252832071c395865d0dce4ebc1f08939127623ec23a85a9046210121f0c47f138904fe2af80d106da09f4221856502ca10b4487813f161909f622b92af0a0d04fe2fa85e50f2a19743d9873d0e561eb43ab914909be15942af92d30c6e16a468b81a504b21954500885b15ba09f404f840107c20f8c09f46559d22215443381df0b7a0cec2c586e904562822221ca870b3a0db4068855f08ae29e21b6c0d10caa310c1b642f185e2071a1b6c65502ca15ac21685e50f5a1ecc8a4872b06da25c452d8a89120622bc20084c707c61aec54f436d8caa05942b5842d0bca117464293e5067620f20bdc56b0bca1eb48a4856501a20db45c18b0682cb03443cc84430abe164c3fd817b088e15940b28123138a1e7e4768177130905962b2859301a21794152855f12de257428588b91732257c10281648f33110c068817b0c82111c2f282a50aca15ac32a845d125e084c6428823077a0c64102898d166a2c1c4a089f1179919562b586071ba223ac4e181771305110e068855f0886164c09188f914f1110e068865518862a1c303859d08862cf2178c11b05e11c562b58da513851956303856b1ba2155e4e18df711d5110e1c586050abe404c9e385570bb6175491342e98fd229e20bdc17b01a2181c1748b3d0b2623e2174c17b0bea2b04174817b0c0e2cf42c9855f0bde110c19d852d0baa45dc8c4444381a2181c0bd8b3d0b2617bc15c855f088619541e5852d1af245dc3cc44438c0e0ae40a342e9948e4e5a0bdc0d106ba05ea119c0bb15f505ee068838b02f6110c49e871482f7157c068817b02470e2c522850b0246141a0bdc0d10716181c15c853704520e442f2855f1ba208cc26f8447127a0be43bd88ad0f6618943bc90bd0e7a1b9c3cf817b079642ec8a587170e86128c23a93b9271905ee1c5839105d222f45d08e35035e37246488eef02e23d0c3d8817b1f7d08ce068838b0abe) (ReplayFast.packedGroup 6 0x1a1e14590608cef4bdc64745d187fa19dc07545c1993241b22aac10d1ee90fa62109062862b418c25484210e0e0fa216ccfb31612418a003c0070ac509f6060906c84bb05f462c8e248443138c83442078ab63eca0f4c5e70f59078e6408c7f0c61076628080b3196210b412e409d870e155203dc2e1155501ae2f780b300f6374c4ff810f00d61acc8a98861142a282c4f380df1172089c49b406b9ba627fc087809100f602cc0ba8229040e154443781eb03d20fcc3cf92c90ea6170437c806b1cee0e442bd82b903b101ae03d8627040e21bc2a889ff01224b240f58dd3021e07a43cf806b013a226c1f98359152e02cc0f185c1233e15743a9885f0a96160a103c09d0c4e374c4ff810f012202cc2f7820707e60d640f18a9723da0b3c9c18f82840f374c4ff810f012201ec03082071542226c16c8359006a0874110420780c209844ff809d0c4e01ec2f78163040e3cc204ec6271ba627fc08780910bde17442e985cf152202743ae82d90c220d7c3c9858284434b248e4409d8442374c4ff810f012202cc1f9835903c62a5c04e9383239102766e989ff021e02441f987530c2202cc0f1822100f6057404e86428443173c54885d31ba627fc087809100f602cc2a8886f03d20fcc964879f03c631e447391c883b338fc3d88ef680f707649098dd313fe043c1f982210a564b442c985ef00f60adc2bd8db90c7e09f418a407b816607649098dd313fe043c1f981e303d607a4110852b152e148c2f7807b10be156c198849680f72a5c4ff8dd3021e4b442c1827d10de0d1403d936d059e24c21a2c6232706472a13ec28507e201ea0ecc221242617bc05985930aa2374c4ff810f015e226c299835f06b2281401a873f0d0e08740ec858304fa47244569383083508869098220861711540908a20830706c438286a706160d140c1498f837a0b4c52187fe92770874012490587c618d241bc5eb0f5a18943778836918f17a49d048378dce263a41ac5fd099246aa3fac6370f8619744638b910fea2412391c5fd05d65022368c5eb249216f48c746c9906e260a360c0ed17ad1a6649d869914f117de3a184a6897312e41f644598bee11649cc4699876a0e8c875469788ea1c8a348d35917591a3e41a89f685370a5414d895c87e31a3c00f88c5006200cc34883f10b322f9c94a854101321b24406869687e3007c46283f08d2f1b1c1ca86d08d23007c462803313a91a3e00f88c50066277c34786f107e11a3e311803100661a641f8929516a64b6434786c123961a4415f8ab5055e1a5a4efc9d517ce0fc24eac6d504e20fc2462c6232042020c08091dd117100b601688c51261187e0d587ea8c13180430f409d84360874550809d0f3d0ace2fe82b30c1246ea4e6c5751b5d26ee4dd89df13aa51044e64a95952a26821f9c1eb03d200d2183c307061627740d883f2956f0e4c338870d24ba0c7c325834f0a6e2ada567c62d083d04760e0811d16292b1624a849708ca45ca560c24f04a2098453e4abf8c5a0a2496487f1049d2aee2ba8b6a9563026c11147198e32469c77d41e7a31a079a555c5eb0c6a1de43d687bf0dde18ec2568a1a953f0be404c468b8bde1a2a38ec5eb0e3910ae246848b03a1091e5ad824722ed068e9229237085635bc0d14a799c860e6c722490f8036243a477d1ed07d9239e13282d091c7179c53c48d791de237447388d711c63de446d4a9da0c210ac8344a9584f6255249bcc7910dd07fe0ff844884431d4c11089369513476c5384937948a00d40f5875c925b24dc4964a718b26143c0f4853293e313248dc928a90ef074453845ab97ca27c443b44058e52197420282310b552a1e2829248950b08bc8424a818bd625b250ac591142929e62f485eb15292996152945d0b4e228c13a859514c923f62cc90b8906b28dc09088fc84bb20d412e8ab094eb48042dd894a89df179c277486389fe06ca35fc6bf0c6d216642c886294e3479c4d7406f977201ba532c093011e0932531d0210106014c20f4a5b843a5202521c5df168128ee0498e2288c7118c4a14a2d80a60dd2515c15f05ad28a697b8812944f057c512c129031117362e69340815f04bc0574a2380664d0a4c7d2bf131e4af235cc1a90d711c1e3838abe93e70d2423e49b58bda26d2230c64113e506f623081bc85830b041c047278bda1c9a510c5eb163928662118aaa941f131c74041578326055a504c56b12a9144e097851286bb32846b18d9f06560d7224cc931006a177c1c68498827f04fc5114a0781a2211245bc121116e11fa3c8c7911839280630286e893fb19045b1420798f212ec0e241d783ae226c06c82069253226c49449f58126023c06780d92501027e47889bd013e256a4f8cbab17a20f8c5f2451583a214524f4d2a7063126e6141877709f513be1a48bae86970d2c2774059831e01640c4434584ea4e6a0edc34503b506ce2f381b2926f10f421c893685fb0bf462b84be8a7b13fc29e405980b226e24eecabb163127662f38bae8feb1fd42d349d18712125a4e5ccf1138f0b446b682fe938b103c2cb49bf879213ea4dcc18f0172034c8e449b588ce4c8a25bc22d096d0e5e1cb93e9136a44441cd9102872f3b641cb910d073a44024dac3a7072a44724d7cca3049525062be80c321f90d161a2894117851c06507870092830d0c1a38baa868b)))) (q (q (ReplayFast.packedGroup 6 0x2c4c121823d22ee407482a90690096070c42187130aaa1922052c22909be17046898d1520b203cc0da86ad24ba1ad44219069048e45dc80e844d0482012c1e7905520d6070c5f5406f800e3b447ef81851f66064c0ba80030b8201bc208813d014a474471340a5a0c2137c07681b50d5a1abc33280a5203a15341d19066814b20c42088d131a2a2b3411f824720b2415454e8b6680df4194037906108463f7c00184df02ea03d4833839b019101be2e0806f1d4a389a037c0071da23f7c0c28fb30326000c26f817520ca03d40da86ad0cca01bc94640a387ea10341f4843e80df02948324007800605d426f800720be01bc7138fdf0146419405280e510260b6433390690d5e11ca051c0eb1f663f7c0378e27000e417c0019067012203940ba84df0b82028c09e90610746204c331866724e21abc0da8737032e41a482e88190f1a41543c39058827b0ef422640a3807203946898d1507ea103c05191770ce641a4357873681d7025c0a5818a814b0ed4833406f9fbe01bc8328003000e417c13e85c120ce05d426f80a520c20e6c21180c99eea06543cd80110d5102961e084b880df001c82f85c1079612e2003c27d20ce3dd400189eb008a05d403787170ce6001c07580a320c241941fa83fb20c6468425480a51f66066c13640a582ea170484690691fbe1a4c456844c80df05d400184df0d5e1e6c7ef4007863e0e5402284df10820e0c1bf90650a6e03248368fdf186208a41439059045a10cc82a4003800e0e4409e832520be000c0378175014a0fd42058ed1008a088471383c520c23dd41a680a30ce219b492781a31622081c834434d827a0294001840b1da209f60738fde8443204c0728c62814b217c09e406f800604f42e0806f08160f9a037c13d064a417c00383911da201bc71383cf078a41ac8308fdf01ce088480e8519063e3b4402285c1089e0fd41a787090e1a48dc3388383014a41b429b8433117908860378e270b82001c09e83c5079e41ac0278003012a0c946898d15089e1ebc7348ccb167a33f430d857680df3b44037810f1f66001c1c888130cc24914252406f827a001c037911307223b44409866324e2170480e844f07ea37ac2048229117a416499987f08007418c192905f027a001c1c8800307860f3c8308e27007e201438d866b0ac63f7a001d063064a417c003839120d6419c0018055009e016c7688e27203a14645ab40039eea418c192905f027a001c1c8827d078a418440287130e2e49c48ca8b111f66000c0ba81851fbe3b4402280e71951000e0038391027a0f1483088050e2e46545888fb3064a417c7ef819524fe000c11083f507f632947684221800e0e4440287170e861c4c385832520be0c84602834f095211ec26284a70352088213ecf7520c60c9482f8007072201bc713803f069a01e43309245162209f203cc0791c4d0d36192905f007e001c1c881750c9e3b440c28fdf1f6630642b14325827a001c1e583bd1c4e4184833832510bd04f68329067069a04f482f906720ca001c1c88fdf01ea051c1e083cd20c241ac7ba84230556065412980110d524bec2d1830306e329f482c4011a46e49141bf801124fd0c561fa840d20c610840b6843e85b303d401c88130cc6199c93886af014645ac5a883f505b105b655c872e827b419c832800707220c548348fdf1eea066407a842509c2112c26984a9027a3ecc0868b1117de1a540ba873306e210fa09ec10f093a0dc40b6843f034e1cbc32a905d249e0bb409e449d82ea06142e88ed0889703d43aa86fd0e621ac421f844b0f350c567ef8f7520ca419c27380f5000e0e4424e83710aae3ecc08781a91c060c540b64557a0ca001c0388e2720ce139c1c8806f16220a2c34a90610e8a0f1c1c584a7148e41aa24ec19520ca419c0ba8ae90d5649c40758ed1030a37647d9407180e2051a225c17506e10a2e73c828a86e317041fa83fd07ce3b420c3c58501b641aa003c06f000e419c8fd811b00de001c83381c70e69001e3039067000e417c2e0845120ca0e9c0c38e271506199c3a1834d094d09f698d8fb2800f09f4830906706e2389c22583f5064a41947ef84230746120c397925d0cca001c1bf43258822101c768832520c5112e13e9061074601bc2e08a770656418c19288051da21c5c66681850d5e3f7c0ba8fb303262ba4225906486e301742e0808284fb01740378d131a2a284c13e8dc902222cac2858a3484fb01bc02e832906e2284c52f812900de01741948035093a09f42ab449da0ce1704483906b1a6e389c1dc89ab135a12743d789b2897334dc0a3406f80de051a1a6c4e71fbd01be03781878b82061a098c5c1074e0ed482f8e2700ba020a037c45d1a221e4c098834d20c2310c1c8906720ca11bc2e083e71da201bc82f8353079a389c54c8325232a1d0c83184a309c241a425c86839f6612965888f7480df0a2c02283fd00dd0d36621839120ca11bc2e083c7077e389c82f8d9f287200fc54191a107ce198c83186830e160d32098c39120ce1e4c23785c10262310c1f38ed111ce12943a186671026389c1e08c84894b216c25248e78f5e117483583d106c23acc59e42258832089494b48ad878a389a3c9c79310bf170422747938b82354c642475384621e421a6c32106991c1e5888fb2864b0e8c19284272596204a37cc3f506dd) (ReplayFast.packedGroup 6 0x25e43389e280f341f429c911e80e326245cc899480b3180c02c8ad100b21e0431686031b5e01e404b8d1b00e1025e29a8ae50a5e0d940eb407980b2180c3d787810c5a18fc03c8141092e39a424a852f0a5a028c2ef846500a20d7c527924d031e326c98387a905f2235c17c877b1e4501e602c86031b5e01c61eb835f07b22b1422740598c0601c46a1807900b21e0431f877a80f31e04316807100f2025a052c3f3013501e603883650f0218b431f86031b5e124c56a918908d214bc05187a9260e026c9c9405980e21e04316807900b2025e8c4852c80b3025c0ef8603070224d43c0863f0c5a01c46d7833b06be1494249845308d2028c02c811b0ca6196c39c82a908fa4d8a051c8491551025e03887810c5a029203cc7810c7e18b41c5919f00e236bc301838100f2028c04b81df014b462466f40a38f0218fc17c40978c0e16641c8904321f243c4923808d085241bc03389350c4a1c1404b8925060e03cc0cc84e304ae17dc0a7409791be2584748899a80f3166417c90fa80e30e2c1c487af0f02189c3168603070218fc6d785ef098e122c03881df0856029426e912701ae06a403c811b0282016c47b87ff0ade04a427e852507b610b405180970ef60b0c064897f133a273c4b440c9926a03ac07880c9236d03c64c089c113ae25ac2ff830a81d7236446f8aab11b903260d8899b16620604351869f0cb61d1c154919914d501e60a183c100a201e457740a58bde122c301838b0f02189c3d780710856077c1c48daf0c7e0e442548a5d014a05041e083c514fe2bbc6fc88990ab6058417c81b7194a1dec2cc90e90e32032407580051df63be477e80490d2d03ae7fc817d1e910326480881f122d02963c0848b14ba136c2f786030716189c038842b071218b41c0863f1b5e02941ed835f0a4a0d542f081151141029652e84a90bde0e448b688030bba02940f689290452041c08c8143263623844528ad7098606741fa8aaf0ef6032475b8e931bf603b448d40c98f22390470981571c15029602d8142814745cca28844e80f3035c0d48df9006901c6245838b0f0218b430183810c7e36bc29a80710b7e0f041b2807901462b6c98d81428147131c43940798712206c26e80d70352289401a40718a1e337a037c0d504ce3052027c2cd13dd01163878688802312a4903400380060512003c0f30c89000e7ba801120be013c0878fb300de000c713803f183201e2001c04f00e2011483085c100060044003810f01923b4451c83e7233e0892038c04f02260444018804520c2344c68a91690a9241b2037c113022200c402290610022417c8338d131a2a0e441d6806e809f004400380711c4e013c97f40459eea01142e0800701463b44a05859506f6004482f80031a26345424b84d509b204e48bb8fb305164192051c37b000e000c26f8f75092e135426c84c51fbe02947d940458146418c21385c1000e0f9c768801120be0fec022831f20ce0e5400184df18721c4c38b870b0e860d3c23d84a68147170400383e71da20dec00184df1eea028c54e8fdf014a2e247d940a59bb22d42051d0670022417c1ca800309be30e407887168023004483280a520c2419c8e88e270746004483291d11c4e001c5da8ed100ba204c3308667248a1d0c051846f026e043c34140a3a0ce44f40014011814a418483384230736028c3968f751fbe065400840a3814a4184833839b0006137c0758e2701463b44409866701e31d0c42d84a681d7029483090670736108c216800309be3dd41538fdf0556065407a825300221aa497d827706e1029683380070006137c07580a51c4e0f046e4846f1eea03c483284f50262128c3a0833509aa4914262870681e303ac0038dc90006344c68a80f11b7a103c8bb40a581d6001c00180a520ca0ef49898dc9090203c4a08818681e30ef42e0844c814b03c476880eb000602941fa83f920c602548d0906d085a1704060906b0b46416413380e108c24b22052d067076a204c33587330cce1abc07280070006137c21f8425084241a48318e03014a3eca078d067000e2ed4832813d1c4e03c41da816d014504f602e85c10782020a075c0070006137c2e08107021e3dd47d9819b01923b441f38bb520ca03ac93f86950e66028c69b8e268147001c5da90650b820f9c833800309be03c41da80a281d70e441e08e2701e20c52064cf75021e3ecc0cd81070006137c93f924f0d5a02965a88fde80df1ed48354007a0ce000c0038ed1019201bc82f80a520ca3f7c0c28fb30326137c0ba80f5036a1ab4358873324ba0e9c09e868701d6468421f83f720c504f60529065000e3b447ef81851f66064c00184df02ea03d40da86ab247e12a45968f7481d710844909062819301bc82f80a520ca001c7688fdf030a3ecc0c9800309be05d407a81b50d5a19945418e270d621ccc355923f07ea419c27a8b4f0906418483688f3070e417482a82bf02b212a48cf40a580de417c0038ed11fbe06147d98193000605d426f80a51c4e00fc07681b50d5a199403a83af20cd02960038ed1030a3ecc0ba80030b8202941e28f75089a043426f8d131a2a102c209906322ee41a42568429033d02960038ed10006344c68a9061014a104c8bb8496814b01bc82f831f20ce01a40038ed11fbe06147d98193011201540ba80030b82344c68a80b9014a)) (q (ReplayFast.packedGroup 6 0x234043808b19ca1c9437780ab1106357c44a4213811202340458889113e16346558785113a1bd40b18d5f10f90266109809902e506b69c19385239102660468087011618846568099187e06b46264099995a279c31080b30432013c8be8098843332b4046808b1a82194463d8d46842718f40468087011605cc65692a5187e35049048c7b09f107ee043808b22aa34320e8c67d1a1906b69c2824682e708dc9be417182de32b20a8d1b1014502ae0468087011633946a5858c8147211c2f5808d01164bac469406f80de13d46de806f80de456464280290ff64934109835b0b262fa46ab91b508ba17c426384d922ee1314051918d091a142c43b856f109200d2051c85b015606b43ff86eb014615cc6ca8d9107363622055c85b011e329447087ff0dd61a64051cb2916ee2e1c4998b9702a20c9a037c0a3105e1654642802900de2d2420384aa80df00a48da80a3105e355c0e8817309b213145f481bd011e23844c780ab01c2084c0fd859510b61bac11c85110c0a355c01485f10ade05c48ce806e82e73214014845d02e5074610980a30b2a17c420d917703a1084e3118a9e83a3028c2ca8dbd083506b633c883f089a1fac7e18eca833b0ca49f64173892e0e3c24940a39aae3214546802927da0ca424b84c708ba263442d80a282e311742f88605100e0a840e78a50812f2534125409383f600a490586ba80db4c441284029990a310c1b0806d0052216c0b891b10126025c5aa864109b228ba04bd1b508ba05cc1b0817104ee0cec42d91b1151a3acc4f18b3d13b2025a049c30b062e024a0b9c06d06a611741b1945508860874520417180da0d4c22e836302e21edc62191b504ee493442d806d033a117475991b504ee310c0b8802906c20cec1b181730be2479c4d7862d0e4e2cf4155419d8c06084a0b8c02906a627d4484402980da0d4c1b0845d06c600a498c8442805305cc1b0845d06c617c460491b5005204ac52b8117092e0f040a140298c0a180c2f98c43236a09dc926817300da00a40ef8361067605c45468a0713c6084c0e8819d09b206b2109c6eb057222a485f41d18c0a180c4f18361067606743e48641047a0c620cec863012f2c2c5ee8bd10e462cda014c35306c20cec621845d005600a484794551d66025c42d819c812f11742f88096833b0a9430188a311a222fc23688d4812f0a8428a4093951a0a9451d88a3119609d423b4071806a20245b6406da36a310c036883f00e20864036883f00e2355c8da8c4310b6025c049819d2362209a04bc12b06a611741b1817311ea202410e890d012d067633c8fc318d5025e7348b1703b901c622e8eb31aae025c03883c900da20fc1b0845d06c646d40ce81d105f20a9c26e41d18fd207c20cec12b00e20d4c1b0817308ba17c48478e7f11ed025e038806d06c250342bf407180e21ebc03691d71666216c04b407180da11746ab8c2f06a60d840b985f108ba145430185f300da0d8c8da8c43045205041ec9253092e0894599878d037e073415c8303061e2cf4038821304ee113c15d80e311fa0f9484c4071967a2a343fb884500e101b61b0845d06c6310c581838b077e0f040ce83350356050c2498603167a01b20cec19d06c2310c22e8363160624841a981730be2494c112802f039e074421581cd0c062d8469182d7151a2384153807108f626ea036c11b00da26040e3896a844b11744a1419d877e216c0ce86df0f02209a0cecc43236a089410c845d06c6118c1c58361188611741b183bf236a216c19d8229043a26bc316878113c608dc59e882113c206744c44219a3ba086466687eb04910896621885b07820d8422e892106a606ac6918ad50926050c3fb8603151a01c20b9cc4308ba188c3148621090a3214926809923be46d411283e704a205cc66442258c42493404c8623044a08640b9c173078220fa14ad18f052a26521a6ca5b01350d1610282d2864b09a4953824a863703542284315877616ec4f940b788ca1c4205ac0b50cf602da189cb1713d10c2ea2a8810860f179c54042f38f4e0c6216cc3f1136d0b0e2b589e2857f23ac20b88ec84a7094c4c04203840622120d9c62503661b9c5ec42b790f22642155ca8d10b6278c4ec87ad0eae16aa145c547248d0a1e66080f701d2380213ec7a101a2182a13bc45f238a0d72136c4c90ae5094e4bb81b111b5001e0cb8006827328c409c42478c420d12121c50b157508fe3028498847b0c4c4dc42398b322502112c62111f1088623388ce840f050418d41f380be07ca0b6c2b713d500b6311850b0bde164c522816d005a28020e1c2070386265a103c97912c607662f5823883af18841f88a48838746c44d980d1158e26ca0dbc5eb0ca6231c32d833b19ce0aa20dac5052035068e173927b07ee252a0cfcc9b1939067620e87650f161d8c8a491a3061a4d643908ad30b4d00ee0729147007501662bd80588327132448a41878242231a0b6ca0d0a5d0586286853282b30bd418c415792ba251c0f08982827b41240a981b11a7d04e610282d0826318c42e582d08233011c68040b184a205ec058821d006904562ca81d8822717a42f58a54822312ec38840f58bde2c8a078c21b05e60b52075c27b12c103260758ac7019103ae064856b134215ac36440c985123ad40f78b3b057240b2051c65f13c501b6507806d2029) (q (ReplayFast.packedGroup 6 0x17bc2c281c30be22ea40e88de4821717bc2e385ed0abe042c06d42bd84f20ada15cc5ef0bda17246838eb30b0909960e185ef0be20ecc4648142826304c417a862f10924b242f682b70bde171c2e482650c6631e415e86470f4a0b1465a93b482630adc2f682b91aea17bc2e385c50c5618bc42d86eb026209a41c387a485eb4b242f682b90bde07bc6768d3f02ae3f0c1718d74858b17b42f780c9045217c40e1858501b6377c6298c25075636c437c8790856f17bc2f6857f0bda17bc59e85991bdd0aae06c82a50b3637ba150c2e1124909de2fd86530f7639cc93d89190ee61e2c0d2853d0b4e097c0bf41a38a02068a135c5fb0fe9091ea32896a847b1dfc3e08ddd118108e607482310501074624f81d0846f240c0e1408b8faa022c74e8ee280f301e4898421982a60862112c8e51cdd086615b896a8427078428e414f832e096400386af029d005e43888f50a1e14b400b852e83f70e8c0e141d1894227020e4c83b117100060008c02835b00047034181800221720bfc001156505ce0008eae82e30004545415f800219220a7c001029d0566000871e82a3000493040158002005209fc00123e5049e2d18d7e818f0f7c4c840bda48e0c92055d1b10afd028e1a68816813316043d7408d845a08c4812408b8faa1594117902c81130cc419c855c810f0e6c0e14045872a070a013c06d1d4500364c4897311e205dc4e4400b81be0bd40ae81590312062c3b791ad05a90026320818b0d7204fa000c85b00020544400400180021fb40048087011600340d8881500160744352400b8ff2002404480870016203c68587f28017028c31e80090016022404384f7098e1fcc02293ef004d01166b1811b0391003613d80090dfe022404386a102fd002600587d1001605443eb85eb000207ec3e74001801a000400480450132270405180891162023405584b325ea131c301849281570034000896b0bd6457a04cc8b1011202340438cd90ea21a9c685896a8003028c31e80090112023404580990f061d3c055800126060024046808b264222ca000c009008a028c31e80990f061d3c055872b0f0a1a9c3ba800b02e202f4000868b113902f604c87830e9e1d5c044808d096a16cc3d64099814618f4004808d011602642c680ab8112023445a8cd90966280c4534099811a022c3a380990b1a07a446640998ea21bd4051863d0bda0544044808b0b26345c44a8d5f1b0a220a022c00d0016023404587e3008a1d343ba858d0fcd0116051863d0012002c3ef81710112023466c80930fb9003600580450fce002c004800d0fbd01160048089011a0114670869f0d4e1d1c69d92e7107101160048151111e2254006c08d19550026051800b02e2026406380ab001205cc461400980160234045858d0f0a1e0c3ba86a70e561f0c9bd88570f96000600680090002022404680870116100c6cc840106f24c840c0843906a2011409340ab82be02ac05e87d882bf1f9c44f8ce119aa33aa05ec08d0116338435286a70eea02f2063c09902a222544448151014602ac695889281330544046808b013222542c6877506f220ca04cc0990bfa16d42d7808d0116356c43640998132131c051800b02e216549be800b011a022c063877d0b19031e3f388c319c2373434f40998146180c6a1402789f612242428bb522ce13dc64d873c801720940a880990016026c00580890116009c41588291abe1bcc3ba808d011616344164027804e0234043808b018e21ec68686cf22921d5ca0e8882818f009c044808b058a1bcc3ba867d0dea031c043808b1a1a2252063c08d011602f62c785b10c49009e01382e32511009e42882e11099002e04681ad010e009c785815f004e06b439e8219011a021c53d8ef9092e02340438e9701163b7421980bd018e023404385370a9e002c76941ad8432057c1098027035a2bd411b886f2592089211bc08b010e30fc11b4225a39200c40878dd307d906b60af821326e606b40138089010e3ac210cc213004e180c10c81a90e7a27fc4a84219842613720afc2130432089426e815e844b05744ff415f843227fc10c815f059a3f0c437415f94b6057c013821304320894968879f00ba063a112c225080e115c6394225811a021c0458edd043616747854219844a009c10c4225842645f210cc087011a022c76e83871e15084e013821302c6062a109d1b5042601ac471880b0112022c441874b12e1084e8da80270112021c04582a1042608947508a4d1d4e08641874225a36a0a8411282138112022c4c889c11abe17a45fb4027804e02cc044808d011608f40468239113a32ac44f40278426091c15580ad01660224046808b04ee0a8418583171f923ee47e0826b004e0bf218bc089011a022c21d887d1abe1bcc3ba858d113d0c2e059830b08760c3e170887c861702240458fb9070e3f42155caaf24590a86044808b10f61d2c41942778646131c13b88890156225213bc08d011609dc44f88570bfa0b8c99c427799d602ac392934510d9091e046808b1126230c2c6877510ca1f0c9bd421381120234045821302c6091c44988c3132216349398d5e848f058c059822484270224046808b042608f646188b10b1a1e0c3a78cd90ed1084e0598213047308e405588b4847302240468d3b0e9a1ca46754237a34217b430186cb11dd089610982198112) (ReplayFast.packedGroup 6 0x4c40628ce917e6108c5f0405d8abe14dc02a805d0b4637842a78dbb074a070c1ea809f018b017c17d409f826230cc2f785ed0c5e33fc01e8cbf1b962edc62782510462282459d405d80aa168c60d40558196017402a855f07ae0e2c06240638ac20b0a02ec05d1cb6373c065805d183e04c46b282651a0200f41de8dbf00aa2dc429b80c480bb032c1de813101d2027c02e819101da330a02ec26501ca01542af80cb077a2e8404f80e900ba057c1c882a500c600f427481b90cce1abc0ba80fd199e176439b8d8b14663702031c0ef02ea03f403183bd02be0e441528cf7084e32ec615814f0cce33bc3578a330e6e340a072c107013e03a4132805501960ef40728191027633dc61d8039037104ee317813104a217bc2f881af072217b401e84e90cc649c40dc8c47046204ec0ba8dc910b61a3c63741b98bde17b418b8b708323099402a81310bde17b46ac8ce9007a0c5c65f4107813e03a4132805501960ef402e815f072204c41fa841101ca041c6ac825b19d1041e072810719ee30ec01c823a820f00f4274866324e210246238b710a6e168462a409f81d2032c1c882650262027c1fa8407082233ec6ae830b1895027e074826500aa032c1de805d02be0e44152855f0262027c07e8ba1176e05d467d8d5d007a13a433386af089e038426f8191195e334a04fc0e904ca032c1c8810704ca216c317813104a217bc2f6809f167630ea04fc85b0bda027a083c0e5026205d40838cfb1aba312c2a692f70275041e2f785f106560cbc0c740e984ca015406583bd00ba057c2f785f101d2305c1958bb7080e0cbc0c7810682bf157c2e385c304e2154c5cf40e981d201540988c0701960ef4152855f0c56057c07e8ba11062113c07081750452137c5fc84f7037206ac605415f81d2032c1de8c1304ca2ff40988c07072201542f785ed17da041c0ba813b0ce2497418b8afa820f2ff40988c0717da08c431782510bde17c40d785ed1b92216c3478bf081d3032c1de8c1304ca2ff40988c0700ba0e441fa841117da1024338925d15f6309c29b8ad881970bf402a40c5973e015202ec0550abe17bc2e385c30bda074202ac26704ca17bc2f680551bca34041e180e90afd0156162826704ca015402e81070792098c06283910472198491b923103ea0e44098815f1ab2343c6aa831f0195057e1c88bbb0572452c68c40c584ca099c06282c500aa017408383c904c6057c0e98bfe82bf057c33083910473158c09884e91985057e098862f04960f241c8923703ea057c69c914b1a7907d61c88cf7229633ca0afd237072204c40af8d59229635520afc3910bde17b40778255045601d433486dd05020c0c0644107872204c46b58d0707ae3714077803d00ea198491b8afb1cb6375202ec055058a099c1c8826502620f0c1de8d6b1a0e098c07780750cc248c45dd8d2d110237ba02ac2670722099402e83bd04c60b141e18d07026235ac07780750cd21b743318bb30a6e018c06285c70b9618ac31782ab0712011c0f182f501fa015411c8b171baa34b419082570382057c0838d97006a0c0c10281dd050208a40fa42f59a0e04c42f785ed0c5e094442d8b3a847304c46b580ef162e34b412b8d9706060a0411c822916be314a02ec2c504ce0e4413281310c5618bc1928d6b1a0e0f5c6e280ef007a011c11d81e31baa017417a43258a6e2f52162c5ed0bde30942bf827904cf09942f785ed0b0a30946838de504ce0cd215cc1311ab22eec68e40c5818a09e415c40e9872214dc0988de5183e35946df83c9007a03bc6d58075063e198491b92311bce150c69480cb8382032a062c2c504ca17bc2f681c3064a03142c28de4818b070c09885ef0be20cd46038c0b182609640348395181e0dbc203841107ea305c5f68427008603a411880c5032e2fe219ac1c3026217bc2f883af074636846ac836f08220fd43a98c46864b2ff467b83a31a010b1615c82c50bde17b45e542c5984a37941c582678c5618bc0e18267058a0174191c04703c50c2e514840881cb04c407780e518810ae62f785ed0b3215fc6f7426384c6303c0258bfc84cb0ae418585ef0bda2cf418582650716157c1eb43178a6e2cf2185c265072204c4315862f06160f0c5d98c251ad600fc18b81e309d21984331866924e21b740988d6b0bde2d94696825701de0c8c1818c7d05010c8e92281311ad6327c2f78b651a5a33740778ddb1b3a06542f8927f1622041c65b9113030a37a40ba8c530f0e352218bc26506160f0c6d1430b84ca0c2c1eb430f80ae07ba185c5ed0bde15fc13c8265979e070c17e8c2504ce099217ec5ef0bda036a17ac5ef0be20cac2038376858b17bc2f883bd14250ae602f81310bde17c431781ef144632cc1bb841100d9080612b820109d10a164e483491379099e1dc83af1b6109966d583b11bc9098e01f803d19e507462ac8b3c826304c415b85ef0b8e17b461b81d12666098c32b863304ce1e92131c5ef03a207bc15b85ed0be2172413182b9167611ec96289c30f3a09948a48b6f2769098e15b85ef0bda157c06d810b04c62de2132c5ef0bda070c2c280db093e37920e8c2bd03a204c41428c37056e17bc2f6858501b6208c5d484511bbe23ec162838d04ca18bc53142c58386171c2e182c50ab107460988c3701a20af40e88822858b21fc62841d18bda))))) (q (q (q (ReplayFast.packedGroup 6 0x8a48018e530f621b04782803d01d2411a03fc14100fe30847a88f8b2006389497480be84cb1b1c6d9807f1841098e2638b5484b7208c4f6423fa5460152096c369025908ee2ca810a847334ac02a42339a7e25dc4d08961091e268a110ce0d095a392a04bc34107a6070a01bc037012d067e01b819e840300dc21541fd806e08fa0fac03705e1078e01b822083a300dc49741bb806e15120dcc037157906be01b8310834b00dc35b4191806e1ba20c0c03716fd05fe01b8b2e82e700dc8a9415f806e214a09dc03714fd04c601b8c86824f00dc2b74125806e224208cc0370ff9045601b8d84821700dc39f4107806e470a077c037244d03b601b91e681d300dc5fd40e5806e1ed206ec0370c61032e01b85e0818b1c740e38156817700dc320859500ba374c8a980b313fe27f41f089e703e21e8a04fcd4f0b5902162b381c281030bbc176817e80fb17f49ef82eb09d901d621c81c280ab25fc02a81d912d1017e1a381c280ab01544ce405d806e1aca02ad1b113a617d48d88aa504fa194a023c115004900fe4c489a705c617f43dd85eb12e500de15e85ef0bda2f3c06d8055006e050401f862b0c5e0c8a01fcde70b92170c2498037007e050402e8037026218bc02f883d008d017e0928036808f00dc8108037007e0504023818f00be01d408c80470bde17b459d40758262317c63382310009017e0e180370bde170c2f685f10b92292c51b868f068e31b40298a130929017601b8081026218ac2f68cb9010a0bca023c05d00be131c0238d7280bb00fc01b85ef0c5617b4317805d038605042b8858503c5017601f805d00be00dc098862b0bda020403a82a50f4e0c6465c4075807e017401b85c30c5618bc2e491cf03c5017e2e185c9092501760a08036807f00fc5e48d830bde17b413c8b3c807f017401b805f1b0601d46bf807d1af600fc6c0407d9afe070c03e83931aed01f601b85ef0be218bc029836f06ea0cac810841a80eb0404228405f8386017c6bd83a11b01017e0e1805f1aee0eb46c0405f806e17bc2f88ba480bb00dc2f785f100ba35fc02f81c300ea0ea41ce8d77174a35ea03acc1100bf00dc02f8d83078e170c2e4849480bf04c46a8812700bb00dc2f785c70b8617b402a83cf078a360c0e8803700aa0f3c6c182a504e22ea43bb40558bde17b42c285ed0bde01f201fc03701820f1c6bb803b874e070a01bc03f00aa04c42f785ed056e14dc01b803b180e34cc6878c33055a48c43309225072243542c28d6a807717b401b82b70a6e00fc02a81310bde18bc02e81ef00ae06fc02f8c330076349458a92310cc248941c890d50b0a377a01dc131186601d40e185a30c5e04c42f781ef00ae06fc00e824d1446499429b92250cc248c458a803a80eb17bc2f683910b0a14c202fc0370c5e04c42f7805d03de015c0df824d0bda0adc29b803f00aa306c60085a3162a309461386c30b0a150438d8391018900ee1c88d2d0a6e00ec68c8a830cc248dc325838b1a3900ee2f785f1120e2edc6fa8d1d1a4202cc32681370e363184335884e806f027c9848055039a32cc02f805b006e17bc0f78229056e00fc09885ed01760a1c01d8c1b17da303c2d18c8f07fa30946138ab70a82304a01dc62f083e14dc2f785f10bc6032c6928c4f1b4e31dc12b875b072201d4100803b0cd205f436e93170501032e29b85a3019636c468c8db5143215046d040cb8a6e2a0c3308663246e49c43258c8f18a631542a08c46817704c46b08c071882355433b8a82813f0adc01f813100ba027c0858d6a813f04c402e8ce9007e343c0e08c07007a01546198d610bda0adc29b85ef0b0a0e442a68661246207f45de85411852356202ec5ed007e0adc29b8055026217bc317809f0176306c60085a31776309461386c30b0a01742a0871b07220944062cc1315f6192c70e40bb856e17b401f809f0a6e015409885ef0c5e30cc05d8d250b4634b4697858500ba15041c882511a3a153433092370c9a192c6908bb71a3102ee15b85ed013e00f429b80550bde2eec918866109d20e4486a80cb0b0a377c17a8a831b1a36c204fc537007e01545fe8ce319fe28642d18cf71a0e1504684405d856e14dc2f785ed0b0a0e4402e855f007e0154098809f180e33a46878c3303762cec2fc89a8813f157c29b809f17fa338c6848a190a8233da04fc0f70bde17b459d8e311c12096421281a502e6300401e818080bb00fc02a8131183634946b08cff186603745dd403f826217bc2f6862f03ee00fc2bf8b3d0dae017404f8d0704962cec4ab845912a9027e09885ef0c5e072c187405d8bde08a40f781311ad6341c1158d48807f017404f805d017600fc02a80c4819701542f785ed0722161462840c58bde07bc29b80c50a86377c6e2876d1a0d03162f781ef0a6e3784684803d1852371a05dc05d0a8e153c6f7403f80ba00fc04fcc250a86309a01fc05d007e37142a18dc6807f027c02e853700aa04c4317803f0a86377c62881c307aa03141288d07176e00f427480bb1ba900fe04f853700aa17bc2e385c30bda154c2c28391019637846da803f0c961c6c33584e8819704c431780c504a22edc0658cff1b9600f411984e8819734246eb803d09d202ee05d864c813f04c402e8d6b0a8635c202ec13100ba301c02a8d61076e070c2af85371ae2153c6ac83d5076e) (ReplayFast.packedGroup 6 0xb520d7c00b02c60284079c2410315028616d814f02c60b5c2ef85d30bba0ce402a83dd1242048c65a93e104de157417a400b814227fc050803d05fa053c00586e50559002e0a7803d05fa14042f384c9288246d416184550016083c54982bc8017132416a82d705b60a4431c85fd00150286142814b046a06e4321814b046a02cc2ca862301420874a4081af00d90286181814b046a132404880a1115e079a050c03d05fa053c28084c905761efc3e187c50eca1d2432e875f1a7646641ee8a97038a0cec050842d23260a1c8c285a9152603cc5784235829e13240059441115e1efc3a491b523320b0a078c0f10a3e09740ccc07300a9034619c83dd264100f6068803d029e01ac112859304aa0f8c2f586530f661eb432d874f0eae16248ad85bb0b7a083c8a882a30296077c16a92f1060104c62f591cc82470b540d582fe81a300f4010814f0c46058c11a920b098e190c19784e50316029c070821b06160b5c16a80710bbe174c94a826f06720f7404480d0807b002401e8163046a03c428f80738656085201ec009044a053c035803d098e46d403982ed02460f8c3b5839a8247048c17a85050bf604c2039c06b029e0aac004803d236a01ac263814f00e603463b582f480e7048c12a807328822702039c023190633d41ff403da36a00240358225007a17cc03981230bd6053c17a850501a204c62f582ad057a0b0c149845509921e5c3df82f280e7181417a8599073100f6035839d151201ac004839d05da11241cb82f50606053c2c981750c46289c1c98513101a04c453091a90106157c19b83e32096448c8048e5d033200f4039439385da1124285814f15da157c19b839500460e4a098c13117ea14ac08f439d872e0e6e09182f48733112417685370b0602148984397801208942f5814f00d60954068c3e3036a03443b54395938220d4143439387c60d0c8834337855a20d415e423582c60e440748055012a176c19b859300e20fcc11a85328723058c055431d82c627fa0d4c14b03510bee1f7833885570f8c12a428185fa2cf415582810452179c17a830304ed0aae00d82fd05ea13fc59e82fd048a13341124205898e006c2f588bb123106a691981628037397c00d91b1009b0bec155401b96aa046c0c481a9031e1904153801b06322f8c0858b13009a050a00dc18f054e03f40c481a90012484c1028391088235f400d831c8723063c8108142871f39b42788e1087133bd484d8231207506ce2f381b2870f19e42284385930a15844c1437d810a26120e1c37d03850cf619e81c287070e4c0e14381885e070a1bfc43103850dde1cc81c286eb0e7c0e143718756070a1b6c3b703850da61d781c286c70e840e143618752070a1afc3b103850d7621e81c286b30eb40e14357876a070a1a8c3b903850d3e24d81c2868f12a426e4343895245f21a0c4a92391015625f80548673130c02a416782ce015219ac3eb00a90cbe26b80548657136c02a432589aa01520b4c16900a9058e0b18054864711ac02a425d88ca0152073c0e704b90c7e3028384845b48b426e41fd867e07f2000c0650001067e311819e836b14142fd81b507c611543bf87ab26c24f82115cddd0b150236116808d1db608ac773408d811a2a1218bc56d03850c4e0a98d3f27464122188c3d1072e070a187c96b1322054c40f422da04a3b1c116903286170a7c515400b90b6002a17ec85b13c100fe42d803e801b216c00642fb90b6388214ac85b05290bd642d89e285e7216c34842f190b62992176c85b11f50bae42d86ea858b216c58f42c390b62e6a15ec85b15cd0ae642d8a8e856f216c5a642ad90b62e9a155c85b11e10a9642d893e850f216c579428590b6276a140c85b104109f642d8b0484f3216c561427190b6221a133c85b124d099642d891c84b7216c4ca425590b626f2122c85b12b5089642d8972840f216c4d341e790b626220edc85b1221072642d89c8834b216c455402590b60094a1289e082db29cc070414f90b62792096c59106b20582074c50900a9036e079814e804f408437d802681a313244e040bf8c46072205dc1e7038502ae260805481430d5c096407fa4ae27d203ec4bd00a9008e1a181c280172c3ca208ae6801305b48da800b001202ec011803990b6076a011c009001646d405d836f0c8205b426f822902ea0c0c06d8585200636cc05f810b0d5a1aac33292710046063c78280e70142010c01c9047040e394a011cdb3204203a41228e53208e22148534009801619042c980f500d621840d28009014e11348bc400b8c82008c2af800b0b2603d44309371142d002e0b682a7088e002c01180d11ba2265403e89888017484c320800b040a096a011c2a70c82008c2c980f50b9a175c2ea88030929008e011836d236a05b442d828513c1008e1c884df02ea0c0c01180bf0d5a1994946817509be0c0c01180bf0d5a49745aa89eb054e0db41c88641044a099403f826701ea02ac1e185371c922bec5a18e4a844b0e4432091d11cb626fc1de8e591cc22bec29b83130b320892011c9eb054e190426f81750606008c12a91d1137e386212ac07f1c29008e320836d072246d411481750606008c3d8810b01ea09c475c80e9048a09047ea8fe704aa3f8a138c17504520e443d88513137e0ddc7608a23048a09047ee8fef1fca095612a850684cf)) (q (ReplayFast.packedGroup 6 0x13e01e8225043a013c102805480e700f441185d30bbe00f431180f5050208ec00480ef13da3a2c17d83390b3a0222031c07d00c601cc070803d1932053c2ee85d30bbe0024311807705fa023c0bd83191d160ce402a83dd1242131c3b5818105e9023e2ef820f059e034203ec823007901ce03185df007a023c19a833900fa0b3c6f88072811f01742ca829f104602c203bc5dd00ee04b4548880880ef177414e829f0fa60bb45b5855f044a17ac93d4063844a053c004806300ee0bf428085eb06f21de43ba87bf045617f40f340778bd6164c8d48e2d1caa157c93d833b06ba0bb41528367030e2702031c14f007a0c0c004822905ea14142fd807700c60bf404785930bf6157c0428a450b7e4a3c1b28355135e05a410782d3266a5182047c5930bd6169c13a824b041e023a031c2f50a0a17ec03b82bb047a018c3b3877304d624ac78f85a50b4e14ec0338257178a03dc21186d9027e4a1417790ac80ef1e2c3c491fd229208aa01ec225002e029c00485e90f5a1d5c3bc87bf044a02b4090918f0156053a01cc49100f9009604a8025012a026c0648077014200e401e85e9029e16443d68757057211542f4944902960f8c48293f10b19028600b81c880ef005c0508287012a00e401e80770bd6026c064814f0b2218b43d987950e9e19746db84f7085a131c47f9417056d032612e8325016b058c02a40a1812a00e401e829300ee17ac2c880170e76266c15b87b3231e1d3c08d80a0815b076c0ec8266812b02b404a814e815b005c0264095844a17ac3bc87bf0f5a1d5c04a80ab8b7a0a442dc822a812b463c1124071898e02aa00bcd570236005c03840939f9e44b4256912480ff38147ac83511eb501c611280298bd61b8c77281e6802f355c014801723620254038863d0d76017404982f905b101c622e80ad131a46c400b8095015a01fc095813308ba3444301838d092601c408b8119190901c622e8603092646c400b8095015a01fc1c688f5025604cc688802900e20be44db817f01da02d41168921190a16545a4824e816b037c06992c9016a0742056c45d0052180c05681bd14b1031e72e84ad1cc902b601480170d7502568d88289002e0c1c0f7812b0266117468880290c0646c406c80950f5e18640a0862d092a32144348329247a2cac08c82f90ef60c4c8208e1f06a240f204ac0d9002e07bc095813308ba344401486032362157c64280950676160446292970282020c18f8493092a483c06780d50cf241c447a80ef0232131c8f4877b1ff202b4129813d1d3e3dca046ca1d19b607ec04640ad92aa251c37b8958812b051c00b802908ba34442c08c8501b204ac099860310d2124c18f8095015a04642068c5b15ee08b2056c017005211746888581063e03643018493092a025447a8c850c2e157c18381ef026646c44c980e501ae2024076877b0626031c0648a1c812b024404a80ac81b300a400b863d190a1aec27d8993081e4df206bc029002e067420780dc8193336c1ab8e86818f25544a38945111a2562014c60308ba00a43c08495077e3212014c029002e180c8d8845d0266046c6428353018e3acc010890923d20c1c2218233018a0b6c5a540c7990a0cec31e8029002e46c422e8d111d660c1c3bd8233061e4e8c15f40178c0646c40638e710aea142c31686271aae005c2978849250d031e22e82c10c0632141ad8a588187240453387ef14a502e60639235048d02b606b822c8143053c0d48188811f0bd4543814e804b00f404d80250c5a023c0c584e51afa13ea047c03d0012026c0a780250296058c12a8263064d00fe2f4834f032500f631180090136042c01f40398012026c01c8025007900e6311810b007100f6004808f0b2e00f2047c08f057201dc00482fd026a023c0f0871d0366046c23a8d570585023e0a783e305ce0bf2012c62d0012009203bc009048901be1a481b2807b058c311803d012a033c06b80d900420e440858214807b002401e85db0bba173c092403d807a097419c403d807a188c085800900de01543f2818b09ca01dc16b81231012035419a80b880ef1ef422d83350fd61ffa037c0090bbe0c8c16b87a927ee0fbc49d845b05fa062c03b8532807b002404d403980120322005c08f0f3100260a78039001600240508de902c605740a5803d05fa0bfc7e1929504de21bc1a1806f0a0208a415d825507c60c9c3d590af212641e426884cf1336069413f86808143002c004806f01420b44107803d05fa1ee40a740a18072058c0058009044a028422a80a79336076414340a1807a0bf438a803d044a00e4167829102c6052c17e85e70cb6053c28082a32892077c2a88aa3057900e601e82fd00720b54169820f044a0a440a785010b161dfc32d832c8073002c01c80a1007a0bf40a78501014e0c2c112820f1a0a162a050c1ab001202b40c680a11149029e0058009007206ac94a82db004201c445282ff0ba61774137822505d204c417a40a185923f0c12440398016002401084e50072289c0384039801613944ff80a100120084311803d006600c403781fd13a200e41b780c30afa0d0c21b40a18316002c0048021015a029c07480a1065e05b2050c00b0012008405680e9014e0282074c0e900aa0c8c03840a18016002418e861f0141002e005831d0016058c078800b02c6190c08a81af01e6) (q (ReplayFast.packedGroup 6 0x1c4452412780e20832092d20f0011048e038891e823f212c00441198c32002208bc6170011043e31e8008821b1854004410b8c26002207bc611001103d6301800881e7180400440f180e225da077c071124503b603889a081d301c44cd40e580e22662070c07114cd036603888de81af01c417c40d180e20bda067c07114dd032603889a4818715d400440b58af20022058c07105110256038899e812301c44d1407f8af6002202cc0711291014e0388aca808701c44c540378f02002200fc017006e3d6c7ac80591ea607ec702801f1e323cbc0ca8c9501c640840028c971e7e01a419d8c7500263ce412b80531e6a010c11881c1023a070c0a886b5061a0792029c52b17bd004e0048c9501aa014c009820b0aea2d1a02cc0371eb6007c0608f5c80af002419491e30aea005c516401f806e3d6c7ac8f4d008a3d4c1b48e05003e020c06a8f5d0a82166a00fc0371eb63d647a680451ea6007c8388f5c806f00dc7a983631eb100de7ae80371e9a157c59585370a9e3ce403f80711a6e034c78c891f03f23d1201bc3591eb100a602c8008801b029c006401b8012006c1c58579023e09a4168400d801201c4014800d016a36447a290f312c2259c1a7847500b225b4186917f12de251400d8eb307161b4c2bc8b790c3609a4570817a805302d404a8029006e01c4004814b05b6137c17c8a5502c6132402b8a6d0f7e1d24301849308a612c201bc07102960b6c17c81630cb22572014c095001a02d403d8071034e0bfc139912b09be17a41a78143001201c40d382ff04e60be47e18e8b02de37a404882db0c0602dc02c802903c6124c1e380570c3205a4316813b006e0c4c8274095816a025403882f905760b6c05088d903620c247d38f6f0e06030c3af9184812b0624006c071016a137c05882f9001a0254064812f0042033c074809a819f002403881ab045a180c12e849506622382064c095001a02c405a807105f20aec46c8071019e030c0648fa6819f01c47b780c983622582061c19b019102560048071001a02c404782f905764a4c05a84df0992025402b80091f2a40347e6869b02f23c3c3019189024e378a04ac071016205d405a84c909be025417f834704e644ba04ac071001a02c417c82bb03563e5434d8fcc801b01c4058808f05f2050405a84df1bd2069c7e1800d02ea058c0c284c9068e399478790b3096e425a006c00900e202c404781a7021e02540a0811b016a137c03d8dc92226378c2f4834f07b60dac2af8615016e124c263855b0832030c8db800d154d025603880b1011e0be415d86790282046c05a80951f26398c805819501923f2c165810f1bd2069c0b187e12226378c84a8fc304de4134786822f2162080c83d40c9962204340ad409593e2295404a85fd122502c605380b0818f058c16a40b181623dfc7f98071057602d44b0896712ba06c446c869b1f8219640b140b1801202d404c90f31fee131c4b3895d12be0a6c1a782b303ee016400d80b0816b02ac4b540b192da2d744b740ad9b5e0022055c7610011029e4ae82e3014301c44b0409980e2132c23c409580e2266c1718a5481271ebc004408f8012023c14c9432811f0024038808f0c02182430e862d012640840138ac1001201c404786090126180430e862d004e40ec810893d1096436c144815307120d3c00b881c804f009c0f740938012023c42590db1c7607ec86883692196030486e408fa1b6024c0478e3b06d22cac865408f811e024c004920f0c5a463459581610131023e00480930f5e023c4854093a1a2436c0fd8e3b008a432c69b808f85be4372044c809043a0b4203dc07b12cd01f611c800880f701c44cd81d912f901de989800880e7131c26480b480e346c40044063810a25ba02ad44f08910136026805500c601c41af80c71c1d01c688384ad1f89018e1b683610441015602a836d06c2394202ace6506be443a026c38f086e0dc4049404b80960134721836921d9013602283771c8d012e8738e4103f6438a014c497092a287c012c0b71149006e004857909d5005671e90cd06ee434a004c01700120892006c7950ca61d6439c83148013012c12d8015001217ac31286e7001a2704152847f04f900362f586250dce1e543ba87790f7e1e2c00d8025029e02ac1788f330019006e2f587790f7e1e543ba87ad0992053c13685b70ad20a3a00ac015003600a2025c04b0013015408d804d001217ac12d87ad0dde06240a5929d03cd01560268009052901360128295029e17ac08d87ad0dde091412d888b058d012e0269234807b0d3c02f8054802b081c03181c9007a08942f4814f0c4a1bd43bc87bf00e217a431286e702420aa43ca87750d4e01cc17082e504e221540c38c89052e1b442de804b0b120c8423880150d3a1b347b385b91a16453448c40738bd21eec2dc885480e3053c13282e1143601ec31a863b02960f74038403d807a0092031c06300120092031c2eb00c620dc1124063844a0b140ec827880af06ac1a34055862e29d2027c057039605ea006c03d001a034c0b383450bbe013c1978054809f00f4006816701a60d142ef80df0331003601e8009009e0354141821b027219ec12485df199a0f9c243800c809f018c039807d007a27b412e804f06720b3412480e101fa0a9a027c03d0c82002402782d7049205a470186bd09f1) (ReplayFast.packedGroup 6 0x3e0088017001603e407f81bf0066003c8038fed1d7e0e0c7ff8a2d23b614ac28b83f50db63f6a007c1bf006600ec0438ffb1fd23aec51691db0a56145c1fa86db1fad001e0058011002e06fc00380530076021c7fd8013001d014e0088017001603e407f80e30066401c7f68f711d7e01a41c1842304b206847ff8159145a476c295866d07ea10247ed4007801603fc07c802f0202006400e80ab05b60d3400b81370022001c029838301c6032c009807080a73e3c7848f55215601940be830501b610d407740078076021c273819705b600bc00e896b13820d3409b809d00a6001c0098f4a80a727040cb809d000e3cf479b8305055e014a003c19701ce04845d88ee725d2001a04ecf851d2a3c5c8ed83f5186901c60388f1b1d363e3c05d8f7c80e30194038905b1e763b5c05c907680e3065c12f82af00e23c247aa860d070206b2038c42302e1003e0438f6d001e3f8201fc00b01f203fc08080011daa3c347748e99055e0c14074834f00a500060058101003e01040be8197001603fc08081bf007e0fd48ed804917620424000924f067a1ab400390a280933e4c7c680451f0d00fe0cb8a11186a3e4c7bd834f060a03a200cc01901a603540688011002e002c07c80ff0202038c0df8033007e050404e80c3145a0374337907100e243a407b801f1fe63dfc77d80491d920424508833d000103de01d8f811e8e3bf47fa83fd142101c6097807109f6059c1a7910d1ffe3e2483a837f02e10376025812f00e2032c1a784fb02cd032e8868f4f220242947ff8f03017701a405cc42302fa036a025c04b21da43cc1c190e68097012c875804521c90276005803f002204340808033231a02ac562404b8076021c871403f824a00660088017001603e407f81010c5a043c08b806d011e00640b788e30c4a1b9c1ae82188033004408b80d301aa03442cf81512189004604980330022463401b810f02162b12008c00b003a00bc00b810101aa00cc01580f3007e0064008403f81e604643168311029e28b201cc35d1259002e00b809d0016160404e855f007200cc005918d005e00ac00e889b007e025c21680fd009602e429981a7089213dc26380bb0316052c0b180f50666114c25892770e9902ee01f801d005600bc44d80b90a66002c01c809d0066463404b804b034e112427b81310066007422187ff01ea067a05cc00b0072027401f8033231a025c02585290229012e538801d005600bc44d80d30c5a043c07b853300aa4694a21809b022100fe04e804d005e007401c91db009611140dc8137085a027419d8149021a510c12e8453035200fc03d404ba3b602e401781050096041a05cc09d007200cc005918d020603ec04b8017168e14ac29393eb016102a61ab80871c71027600580330176027400b91da813b00bc04e801d0072291401580d50eba00cc4048174813b002c01981ab01750236019801d0056202406980d5005e04ac0b08ab11601012e03580a90162041201cc0330016463407a8ac5002e043c27d80d301aa0344019800b231a11148ed80dc8017032c04e80b90b2a012c00581330186034c00b808d02d602a4082818f085a111408d8038811b005c017801d0286116c09b404b813a02e42ca800b018607bc04e80b90b2a03540658223001604cc09880c3005600bc00e833f03ba151c0258105082a025a025c0d501fa2714046813b0095032e04e80b9026218a4015802f003a0cfc07980d3006620243ff80cb028e111409f414781a636dc09fc217016d02e6098809d0016030c019802b003a02e404485968173002c0618033003a0dcc05c813101b902e604e862d0c52002c06180f301aa02e408180fd089213dc245820103a2165a05cc033002e002c061801d06e602746db813f0172050a083cde3028502e608d80b8811b09a4976808c81bb0544025409d806604c44db800b009a037201cc0c5061e00e44b3404d822e051a005c02b005e007407980d50232189c0058107002316745b9400b81e600ac017801d067e002c0e9809c8017005c2ef800b005600bc00e833f0022077488981428023034c0798119021e09741a380170c5a002c0d980d5006600740ea92ed168e067400881ff009906ce06980b6801703cc015802f003a0cfc0d98119021e18b4069825d0682002c08180fd00da026a005c0d3005e0d040798119021e18b407980d301aa00bc015801d0b3a026c5b9800b0c8e26c20d9c5df0232189c0c4818b01fa02a40fa809709162da4026825c835f0d740cc896b012a4f6c4c0411d91c61d6c11b8f01214641cc08e90448357005c5a341a992d627044c088b711d100e61a785e9122a225c263845308aa00e20d3c5910b0104fe06b813f221a4394097834f02cd04fe06b807121e60da47224071825e017c09f402580e200920d2c071070d06760388300817f01c405f4009939a00220b2c07102c9066e7388008833301c443a40eb80e203aa0c9c0711f8506161218008830301c455f417f80e22a520bcc071259105d603889ca82df1824004416d80e229a20b4c0711091059e03889dc82c301c44e3415d936a00220adc54b0011054e747800882a301c43bd414f8bca002209fc07113f504f65568008827701c44fc413980e234fa09ac07118f104ce038886a804301c4010413180e219e2097c0710e0104b62c380088257)))) (q (q (ReplayFast.packedGroup 6 0xac4718025003e026417180cf12e2011c0d180e0805725ac01380250bfa007c0c28b6b0b32176c6f687bb123201cc04c4027804a17f400f80270136035c04c8d9b0f75009e2f58025003e076404d805901921f6c0214025804a009c0588157207205fc28e895c804f005c089801f0f1e09d40308026804b005c089801f004a01ac013c9810f2a1974a2e897a804b03c400b81130017002c3c7401f803e25ac4c0802503b203ba012c017138205dc4b5401f802e24d400f8025004e04840e38121006e18b4015802906ba49ea015c0f10c4a060c0624027803e03640ec88da804b005c03d401f802e24d400f827501d625c493d835d128a0094014896c804b1ee4107817b006d007e00b801d926a1e3a001ca230b2a374c05980af198e028c001806c8033005c49a8b4b0141005612e93b4802302b44b54001822e0002007c0f3148a142c16e400b84f6251a003c55f06fa03cc09e400598d22572001c17903250006092862d000600141348001017a05bc02786c50c8d00060018269024a18b40498077002e02c4003800b00320d3c00780010022022c4a940018a8e1604104802b00010046810801501520042007cd1b051607cc00740198006024c37890de8017005c4a7801700ee270400380b10126157c1ae8127013d001e0928627000603d4019815f04ba01dc0028209162e2e3c0a9801711c6194c32d821909920d1c0a890c2800b034c06f8003012601dc00b820b0daa05bc05a8547003a2d1c7448004800701dc04980070066054c001806700160f3c047801711c6049431680190abe007c109802504ee0242012c1d9128e1e5428d8986803f157c4b5896f0142029c21d85fb10b24e8c4b2894516362362005c0070066002c048896f03b22612005c017000e054c47180930abe002c00cc0ed002725b40ec8982801713fc3bc927b13b21dc4216833b0a760dec04b4007800e049431680770026007c00c808f00160094049855f00ee005c47185ad0332059401e817e8017006404781250c5a01dc013845101fa002c12881f100b60522013c0770032023c092862d004b05bc0158015801e005200fc013000e0494313862d012601dc07a801720422bac0478acf003e05a4128806d049a009c15880510a460354113819100620574167818b15fa140c01c401f812601dc5758017003e07bc028800103d9007e03b812501262bac8108acf0abe005c00f853702de047200fc07701262bac0478599003d004e03b809301ea004c02b8ac51a6d004e03b8013011e0094092862d00ee005c015832902de23240a440138126004c01783570152030471f402fa1a6030486f4007824a01dc00b803b1cee023c0178019000e05bc4878b4706de02c401f85130f3d00fe00b8dc9029100ee0a982750126157c93480ed2846260a015d16d005500ce05a811e805f03fc37d9021030100ae6c78054804b03d45628450803f437c01d90ce8033006401d83571c6d006686683711c79004e04383751c790046418808e801f003c71c8369218d003e02281fb1c6d001e0038e3d06e20dd48668b2b21a5001e01d8357010e38dc5958e388003001c01980012319002608784f28003000400e80830a1e00bc01580f30186066c0048a450c5a0754297936f16e6077c0e7800f05a205440d790f71c8a0d44879400f81ae35b40914007801e001c07980c324cd003e000801d0106025c8ed859103aa030c003c01d002200040038b470106004c0078b170032043c019801d00562024017889b01ea20fca21821f014a009200cc007168e004c0088001003a020c0078b17005600bc44d80370a5620fc10f40138022001c5a391db0b220b6c0098001003a020c0198443009a4dba009c007168e0044a1291da8023000400e808301ae0544007c011001e0d5c0438e428023391487581fb21e5003e723837521d9001e000801d000b020c04b40018022005c00580ff020206fc0198005000e01a4000900b200a3fac0228ffd145a476c295851707ea1b6c7ec400180d2002c080801700320194002801f000e010400e80d501a60aec07181bf000205f400790f31cae3e4c33a9095039a335c8268fcb019a2a6a007c0070016040400b801900ca001400f817d00d2010400880d5001e01240ca81091c4a039c346834f0d09003e0198a2d23b6030c1fa8a110b363e62003c00b0202005c00c8065000a007c06980f9017e00cc00e802b101202ac15d80111d7a3a64712868d247e19fc7568007231a06ec02980b6800f002c080800501f23af400c82bb002e019400f802f00660074015880901563c3474c8e250d1a48fc33f8ead00223c1c0228f01145a14ac009889b03ba00fc66b8efa800b002c07c81010032005c03280ab00d2012c0038005001e021c2738e9512d627040ca8bd31c4901a600580f9020202fc00c8033003a00ac40480ab002246340dd825d026202240464065805e002c080801d015604dc029c1310699012e003800b003200cc00b800f09ce021c01d8011009628b48ed8145022e5092025cf851e9606540734007800e002c08080530262012a029c007001e00bc069800b02020064019801d005620240558011002e03e407f80e301aa28b48ed852b1136030c1fa801303ba166c10e809b026e014c7a0909f1dd63df40be8dc319ae03347de40539e26414c118835d12a5) (ReplayFast.packedGroup 5 0x42af807f0186164c0488009022a0542004c0170bfa03a431b87bf0dc211fc06c806b01ca01d449c4007802e24d400181d90012002c003898301860092003c01712fa24d42af87bb0b6a17ec003894a8017005c49a83050c1d002600b800303b224d42af800b130a17ec3e3821124b6251c007898300fe49ec48c842d06ba131c0048980801f005c4be80010abe13bc0b9897a8017005c001800503b225f449a81df0abe02d4061898302ae017c0c388db124a05440098987034625ea002c005001614fc00b800500160b8c001855f12ce00544b68ac9001d005600b8935000a002c1718003018647344b7400b81424f8c002c017000a000c2af800b02ca0072005c005000617a42af800b01e100460b980e4800f001c4c24005800a2572007c52112de001e05a805e800b000c2af80050a3a260a002c007000a000c061807f00d6056c2cc814d03ad001e00b800300fe24d42af800500d608dc93d4003800e077c0078005001e001c0ef93e3002202b404d8017001e25f40088021002a02b400381df0032000c4c1806f12f5005600b8011015a003c00381df003e001400a8a23004e26044c2897d0bf6006a013c01703be17f429f80e90036025200ac017000e077c00780ad000a004400f8599248e164c52281eb02d201ac00a80310a1a2aa4576823708922fd4898807906fa14fc0484005802e01ec2f58625000a1c7200fc017002202b400785eb000e077c04d86250e3a01ec002c6e7275e001200dc01f02c6052c2649379172900660138011801e17ac00381df0c4a207c37393af12e9003e0088017126a005c00d84df003200a41ae800d147a0c6c93d800f00c5006605380188037029c00b88e30035009e2c981690059007e8d2818d002b008401a81290519004e0308551015e289c130813512761e7a003c0070026179c00a801b9c52257200ac0070026007c2f383170036145c73981d90f7e0e1431d812d098e260413680148027004c00b8007126a38a400b8935000e00968e68984802700940158012804b005c0b68007003738a40784007803e001c017802700360092017c0070056009a00dc0290109001e003801f014e005c07483170ac205440788091052604b442a809501b207a40e38747023606240aa823e800f0b6c00f82e3000e145c1c2831700360542015d1a90c5a00da003c2e3003e029c0a88027005600a41be80070a16061404d8005036d007e056801e8057005c07482e312f9009e07682e3130500964c282e30121007e012801f004e08a42fe82930bd6194c37682b503b21de43df927b0f1e24640408636803f005c00f802b11c638a4012401f802e)) (q (ReplayFast.packedGroup 3 0xc00380a1126a030c0074005802e000c003896712d600144b6807f01860d741a7800d06360694053859b21f1001600b80030002001c0048945014224d400281df0abe0044009827500160a844af834b00ba2592009c017126a183a008c01712ce028449a834f016a003e4b784af12b9002e00b8967014206c446c8a7500c230f2004c017000e028449a80eb22c62572003c017126a001400180010abe001c07480f10bfa002409c805900fe1eec0a8942501ca008c03a84051b31002600b80f10bfa0a4c0748003001203b442a87bb002e036407480010abe0b6c0a88623019200443e68349018e083c51f400981e2) (q (ReplayFast.packedGroup 1 0x244a28005000202d402f855f12ba029c2fe86bf12e1000600b800112ce24d44b7800d013201744b88965036a01f2006c0170bf624d43dd400b802e) (ReplayFast.packedGroup 0 0x17000e259c005896d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33545 : (runProg 6 (evenMask 217) (s33545,get4 s33545 0) p33545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h55 h56 h63 h64 h75 h76 h80 h84 h90 h91 h94 h103 h107 h108 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33545 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4139 u20 20) u84 84),(R Z7465 u80 80),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),(R Z5212 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5978,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z6726,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4406 u117 117),(R Z7633 u28 28),(R u76 Z185 76)⟩,⟨(R Z1203 u20 20),(R Z5361 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,Z6164,Z2171,Z2171⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z367 71),(R Z4941 u90 90),(R Z7799 u108 108),(R u71 Z367 71)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5489 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6386 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,Z7011,Z3617,Z3617⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6554 u28 28) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3806,(R (R Z7261 u75 75) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4181 u20 20) u84 84),Z7503,(R u65 Z24 65)⟩,⟨(R Z1072 u117 117),Z5247,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z6016 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6798,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z268,(R Z4540 u117 117),Z7705,Z268⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5392 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2259,(R (R Z6232 u55 55) u75 75),Z2259,Z2259⟩,⟨Z3452,Z6920,Z3452,Z3452⟩⟩,⟨⟨Z459,Z4983,(R Z7828 u108 108),Z459⟩,⟨(R u1 Z1666 1),Z5521,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2586 u54 54),Z6426,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3663,(R Z7058 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,(R Z5728 u117 117),Z1826,Z1826⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6602,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z3860,(R (R Z7297 u28 28) u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4290 u90 90),Z7537,(R u1 Z40 1)⟩,⟨Z1112,Z5290,Z1112,Z1112⟩,⟨Z2067,Z6058,Z2067,Z2067⟩,⟨(R u126 Z3306 126),Z6848,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4654,(R (R Z7737 u28 28) u108 108),(R u7 Z305 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5427 u91 91) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2345 u110 110),(R Z6304 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3505,(R Z6944 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z586 76),Z5042,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1718,Z5596,Z1718,Z1718⟩,⟨Z2645,Z6472,Z2645,Z2645⟩,⟨Z3725,(R Z7124 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5150 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,(R Z5775 u117 117),Z1848,Z1848⟩,⟨(R (R u57 Z2948 57) u61 61),Z6642,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3883,Z7365,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,(R Z4340 u91 91),(R Z7590 u28 28),Z88⟩,⟨(R u71 Z1158 71),(R Z5327 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6118,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z6872,Z3351,Z3351⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4909 u20 20) u84 84),(R (R Z7768 u28 28) u55 55),(R (R u71 Z333 71) u103 103)⟩,⟨(R u63 Z1557 63),(R Z5457 u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2459,(R (R Z6348 u55 55) u80 80),Z2459,Z2459⟩,⟨Z3564,Z6980,Z3564,Z3564⟩⟩,⟨⟨Z632,(R (R (R Z5075 u20 20) u84 84) u90 90),Z632,Z632⟩,⟨Z1752,Z5630,Z1752,Z1752⟩,⟨(R u56 Z2667 56),Z6514,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3763,(R (R Z7173 u75 75) u80 80),Z3763,Z3763⟩⟩,⟨⟨Z882,(R (R Z5181 u20 20) u84 84),Z882,Z882⟩,⟨Z1874,(R Z5848 u117 117),Z1874,Z1874⟩,⟨(R u121 Z2964 121),(R Z6686 u55 55),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4092,(R Z7416 u80 80),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4146 u20 20) u84 84),(R Z7474 u80 80),(R u1 Z12 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5217 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1953,Z5988,Z1953,Z1953⟩,⟨(R Z3092 u64 64),(R (R Z6760 u75 75) u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4427,(R Z7639 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5367 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6178 u75 75),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3420,Z6896,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z389 1),(R Z4954 u91 91),(R Z7804 u108 108),(R u1 Z389 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5495 u91 91) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),(R Z6398 u55 55),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3632,(R Z7018 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u107 Z1793 107),Z5687,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6573,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3826,(R (R Z7268 u75 75) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4199,(R Z7508 u108 108),(R u65 Z28 65)⟩,⟨Z1076,(R Z5254 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z6028 u55 55),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3197 126),Z6810,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z288,(R Z4576 u117 117),Z7713,Z288⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5398 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨Z3469,Z6924,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z467 76),Z4991,(R Z7844 u108 108),(R u76 Z467 76)⟩,⟨(R u65 Z1689 65),Z5530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,(R Z6434 u108 108),Z2599,Z2599⟩,⟨Z3675,(R Z7070 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5127 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,Z5738,Z1830,Z1830⟩,⟨(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),Z6612,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩,⟨Z3866,(R (R Z7303 u80 80) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u90 90),(R Z7548 u108 108),(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),Z5296,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6076,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3319,Z6856,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z315 7),Z4667,(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨Z1484,(R Z5435 u91 91),Z1484,Z1484⟩,⟨(R u63 Z2404 63),(R Z6316 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3521,Z6954,Z3521,Z3521⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R (R Z5060 u20 20) u84 84),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1729,Z5602,Z1729,Z1729⟩,⟨Z2651,Z6486,Z2651,Z2651⟩,⟨Z3735,(R Z7144 u55 55),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5155 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1856,(R Z5819 u117 117),Z1856,Z1856⟩,⟨(R u121 Z2952 121),(R Z6652 u55 55),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z3903 u20 20) u84 84),Z7383,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4346 u91 91),(R Z7594 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5342 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6128,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3357,(R Z6877 u55 55),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4914 u20 20) u84 84),(R Z7775 u55 55),(R u7 Z337 7)⟩,⟨Z1565,(R Z5465 u91 91),Z1565,Z1565⟩,⟨(R (R Z2475 u46 46) u64 64),Z6358,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3572,Z6987,Z3572,Z3572⟩⟩,⟨⟨Z644,(R (R (R Z5080 u20 20) u84 84) u90 90),Z644,Z644⟩,⟨Z1756,Z5641,Z1756,Z1756⟩,⟨Z2674,Z6524,Z2674,Z2674⟩,⟨Z3780,(R Z7186 u75 75),Z3780,Z3780⟩⟩,⟨⟨Z897,(R Z5196 u90 90),Z897,Z897⟩,⟨Z1893,Z5926,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6700 u55 55) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4108 u117 117),(R Z7437 u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4160 u20 20) u84 84),(R (R Z7482 u55 55) u80 80),(R u1 Z16 1)⟩,⟨Z1030,Z5223,Z1030,Z1030⟩,⟨Z1963,Z6000,Z1963,Z1963⟩,⟨Z3102,Z6777,Z3102,Z3102⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4442,(R Z7663 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5374 u90 90),Z1235,Z1235⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6192 u75 75),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3427,(R Z6900 u55 55),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),(R Z4964 u91 91),Z7810,(R u65 Z421 65)⟩,⟨Z1641,Z5509,Z1641,Z1641⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7031 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z705,(R (R Z5108 u20 20) u84 84),Z705,Z705⟩,⟨Z1818,(R Z5694 u117 117),Z1818,Z1818⟩,⟨(R u126 Z2815 126),Z6581,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3830,(R Z7281 u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,Z7514,(R u65 Z32 65)⟩,⟨Z1088,Z5269,Z1088,Z1088⟩,⟨Z2035,(R Z6036 u75 75),Z2035,Z2035⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6832,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z292,Z4623,(R Z7723 u108 108),Z292⟩,⟨Z1360,(R Z5406 u90 90),Z1360,Z1360⟩,⟨(R (R Z2318 u46 46) u61 61),Z6260,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,(R Z6931 u55 55),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z479 76),(R Z4998 u117 117),(R Z7848 u55 55),(R u76 Z479 76)⟩,⟨(R u65 Z1698 65),Z5559,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R Z6448 u55 55),Z2610,Z2610⟩,⟨Z3692,(R (R Z7078 u80 80) u108 108),Z3692,Z3692⟩⟩,⟨⟨Z774,(R (R Z5133 u20 20) u84 84),Z774,Z774⟩,⟨Z1834,Z5761,Z1834,Z1834⟩,⟨(R u57 Z2935 57),Z6622,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3875,Z7309,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4319 u91 91),(R Z7561 u108 108),(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),(R (R Z5315 u90 90) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6092,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3324,Z6860,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z319 71),Z4688,(R Z7749 u28 28),(R u71 Z319 71)⟩,⟨(R Z1495 u94 94),(R Z5441 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2417 63),(R Z6324 u80 80),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3531,(R Z6961 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z609,(R (R Z5065 u20 20) u84 84),Z609,Z609⟩,⟨Z1736,Z5610,Z1736,Z1736⟩,⟨Z2659,(R Z6494 u28 28),Z2659,Z2659⟩,⟨Z3741,Z7150,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1865 u108 108),Z5826,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2956 121),(R Z6660 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4059 u90 90),(R Z7391 u55 55),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R Z4361 u91 91),Z7605,Z141⟩,⟨(R u71 Z1174 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,⟨Z3375,(R Z6884 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4919 u20 20) u84 84),(R Z7786 u55 55),(R u7 Z341 7)⟩,⟨Z1574,(R (R Z5469 u91 91) u117 117),Z1574,Z1574⟩,⟨Z2488,Z6368,Z2488,Z2488⟩,⟨Z3591,(R Z6993 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z650,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z650,Z650⟩,⟨Z1760,Z5655,Z1760,Z1760⟩,⟨(R u56 Z2683 56),(R Z6530 u55 55),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3786,(R (R (R Z7198 u75 75) u80 80) u108 108),Z3786,Z3786⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5201 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1921 u103 103) u117 117),Z5958,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6712 u55 55),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z7443 u55 55) u80 80),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4168 u20 20) u84 84),(R (R Z7488 u55 55) u80 80),(R u65 Z20 65)⟩,⟨Z1049,Z5236,Z1049,Z1049⟩,⟨(R Z1972 u110 110),Z6008,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3118 u108 108),(R Z6791 u80 80),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z259,Z4474,(R Z7687 u55 55),Z259⟩,⟨(R u57 Z1245 57),(R (R Z5378 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6216 u75 75),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3443,(R Z6912 u75 75),Z3443,Z3443⟩⟩,⟨⟨(R Z436 u75 75),Z4971,(R Z7817 u55 55),(R Z436 u75 75)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5514,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2576,Z6418,Z2576,Z2576⟩,⟨Z3649,(R Z7048 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5116 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,Z5710,Z1822,Z1822⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6592,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3837,(R (R Z7286 u55 55) u75 75),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4283 u90 90),Z7520,(R u1 Z36 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5285,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u56 Z2042 56),(R Z6044 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6841 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z296,Z4641,(R Z7732 u55 55),Z296⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5423 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2336,(R Z6292 u55 55),Z2336,Z2336⟩,⟨Z3498,(R Z6938 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z514 u12 12),Z5007,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1704 65),Z5587,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6462,Z2623,Z2623⟩,⟨Z3710,Z7102,Z3710,Z3710⟩⟩,⟨⟨Z782,(R (R Z5141 u20 20) u84 84),Z782,Z782⟩,⟨Z1838,Z5768,Z1838,Z1838⟩,⟨(R u57 Z2941 57),Z6632,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3879,Z7338,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4328 u91 91),(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),(R Z6104 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3331,Z6867,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7754 u28 28),(R u71 Z325 71)⟩,⟨Z1499,(R (R Z5450 u91 91) u117 117),Z1499,Z1499⟩,⟨(R u107 Z2434 107),(R (R Z6336 u80 80) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3547,(R Z6972 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z623,(R (R (R Z5069 u20 20) u84 84) u117 117),Z623,Z623⟩,⟨Z1744,Z5625,Z1744,Z1744⟩,⟨Z2663,Z6506,Z2663,Z2663⟩,⟨Z3757,(R Z7163 u108 108),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1869 u108 108),Z5838,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2960 121),(R Z6672 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4079,(R Z7406 u80 80),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4369,(R Z7622 u55 55),(R (R Z165 u12 12) u20 20)⟩,⟨Z1196,(R Z5355 u90 90),Z1196,Z1196⟩,⟨(R Z2159 u46 46),Z6152,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3382,Z6888,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z361 71),Z4930,(R (R Z7793 u55 55) u108 108),(R u71 Z361 71)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5483 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6376,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3610,Z7003,Z3610,Z3610⟩⟩,⟨⟨Z654,(R (R (R Z5090 u20 20) u84 84) u91 91),Z654,Z654⟩,⟨Z1764,Z5664,Z1764,Z1764⟩,⟨Z2700,(R Z6540 u28 28),Z2700,Z2700⟩,⟨Z3795,(R Z7232 u75 75),Z3795,Z3795⟩⟩,⟨⟨Z935,(R Z5208 u91 91),Z935,Z935⟩,⟨Z1928,(R Z5970 u80 80),Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z6720,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R Z7460 u55 55) u80 80),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4140 u20 20) u84 84),(R Z7466 u80 80),(R u1 Z5 1)⟩,⟨Z943,(R Z5214 u91 91),Z943,Z943⟩,⟨(R (R Z1949 u46 46) u54 54),Z5980,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6727 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4407 u117 117),Z7635,(R Z190 u84 84)⟩,⟨Z1210,(R Z5363 u90 90),Z1210,Z1210⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6168 u55 55),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3390,Z6893,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z370 71),(R Z4946 u90 90),Z7801,(R u71 Z370 71)⟩,⟨Z1606,(R (R Z5490 u91 91) u117 117),Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z6390,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3618,(R Z7012 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5096 u20 20) u84 84) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1789 u43 43),Z5680,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6562 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3808,(R Z7262 u75 75),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4182 u20 20) u84 84),Z7504,(R u65 Z25 65)⟩,⟨(R Z1073 u117 117),Z5248,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1984 7),Z6020,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6802 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z269,Z4548,Z7707,Z269⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5393 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6234 u80 80),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3454,Z6921,Z3454,Z3454⟩⟩,⟨⟨Z460,Z4984,Z7834,Z460⟩,⟨(R u1 Z1668 1),Z5522,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2590,Z6428,Z2590,Z2590⟩,⟨Z3665,Z7059,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5122 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z5730,Z1827,Z1827⟩,⟨(R u56 Z2897 56),Z6604,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3861,(R Z7298 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4294 u90 90),(R Z7538 u55 55),(R u1 Z41 1)⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨Z2069,Z6060,Z2069,Z2069⟩,⟨(R (R Z3315 u120 120) u127 127),Z6849,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4659 u117 117),(R Z7738 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5429 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),(R Z6306 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3506,(R Z6949 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),(R Z5052 u117 117),(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108)⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨Z2646,Z6476,Z2646,Z2646⟩,⟨Z3729,(R Z7128 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5151 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,Z5777,Z1850,Z1850⟩,⟨(R u121 Z2949 121),Z6644,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3884,Z7367,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4342 u91 91),(R Z7591 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5328 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6120,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R Z6874 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z334,(R (R Z4910 u20 20) u84 84),Z7769,Z334⟩,⟨(R u63 Z1560 63),(R Z5458 u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2461,Z6350,Z2461,Z2461⟩,⟨Z3566,(R Z6982 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z635,(R (R (R Z5076 u20 20) u84 84) u90 90),Z635,Z635⟩,⟨Z1753,Z5633,Z1753,Z1753⟩,⟨Z2668,Z6516,Z2668,Z2668⟩,⟨Z3775,(R (R Z7178 u28 28) u75 75),Z3775,Z3775⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5185 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,Z5855,Z1879,Z1879⟩,⟨Z2965,(R Z6688 u55 55),Z2965,Z2965⟩,⟨Z4095,(R Z7426 u80 80),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4147 u20 20) u84 84),(R (R Z7479 u80 80) u108 108),(R u1 Z13 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5218 u91 91) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1954,Z5994,Z1954,Z1954⟩,⟨(R (R Z3093 u28 28) u64 64),Z6770,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4432,Z7641,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5368 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),(R Z6180 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3422,(R Z6897 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z392 1),(R Z4955 u91 91),Z7806,(R u1 Z392 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5497 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6400 u55 55),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7026 u55 55),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5102 u20 20) u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u107 Z1799 107),(R Z5689 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6574,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3827,(R Z7270 u75 75),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4203,Z7510,(R u65 Z29 65)⟩,⟨Z1077,Z5256,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6029,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3200 126),(R Z6817 u55 55),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z289,Z4581,(R Z7714 u108 108),Z289⟩,⟨Z1353,(R (R Z5399 u90 90) u117 117),Z1353,Z1353⟩,⟨Z2306,Z6245,Z2306,Z2306⟩,⟨Z3470,Z6926,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z470 76),Z4994,(R (R Z7845 u55 55) u108 108),(R u76 Z470 76)⟩,⟨(R u65 Z1692 65),Z5534,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6440,Z2602,Z2602⟩,⟨Z3677,(R (R Z7072 u28 28) u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5128 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z5741,Z1831,Z1831⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),(R Z6614 u108 108),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩,⟨Z3868,(R Z7305 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4313 u91 91),Z7552,(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),Z5301,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2078 u103 103),Z6078,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3321,Z6857,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z316 7),Z4668,(R Z7743 u28 28),(R u7 Z316 7)⟩,⟨Z1485,(R Z5436 u91 91),Z1485,Z1485⟩,⟨(R u63 Z2409 63),(R Z6318 u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3522,(R Z6955 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z599,(R (R Z5061 u20 20) u84 84),Z599,Z599⟩,⟨Z1730,Z5603,Z1730,Z1730⟩,⟨Z2655,Z6488,Z2655,Z2655⟩,⟨Z3737,Z7145,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5165 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1857,Z5821,Z1857,Z1857⟩,⟨(R u121 Z2953 121),Z6654,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4051 u20 20) u84 84),(R Z7388 u108 108),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4350 u91 91),(R Z7595 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5344 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6136,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,(R Z6879 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4915 u20 20) u84 84),Z7777,(R u7 Z338 7)⟩,⟨(R u63 Z1566 63),(R Z5466 u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6360,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3574,(R Z6988 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z646,(R (R (R Z5081 u20 20) u84 84) u90 90),Z646,Z646⟩,⟨Z1757,Z5645,Z1757,Z1757⟩,⟨(R u56 Z2677 56),Z6526,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3782,(R (R Z7193 u75 75) u80 80),Z3782,Z3782⟩⟩,⟨⟨Z909,(R Z5197 u90 90),Z909,Z909⟩,⟨Z1902,(R Z5950 u55 55),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6708 u55 55),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4122 u20 20) u84 84),(R Z7439 u80 80),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4162 u20 20) u84 84),(R (R Z7483 u80 80) u108 108),(R u1 Z17 1)⟩,⟨Z1032,Z5227,Z1032,Z1032⟩,⟨Z1966,Z6002,Z1966,Z1966⟩,⟨Z3104,(R Z6784 u80 80),Z3104,Z3104⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4443,(R Z7677 u55 55),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5375 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6200 u75 75),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3428,(R Z6908 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),Z4966,(R Z7812 u108 108),(R u65 Z422 65)⟩,⟨Z1650,Z5510,Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z6410 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R (R Z7033 u55 55) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z5696,Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z6584,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3831,(R (R Z7283 u75 75) u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4263 u90 90),Z7515,(R u65 Z33 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5270,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2036 56),Z6038,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u63 Z3230 63),(R Z6835 u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z293,Z4627,Z7724,Z293⟩,⟨(R Z1363 u28 28),(R (R Z5413 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6268,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,(R Z6934 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z481 76),Z5000,(R Z7849 u108 108),(R u76 Z481 76)⟩,⟨(R u65 Z1700 65),(R Z5562 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6450,Z2611,Z2611⟩,⟨Z3696,(R (R Z7081 u55 55) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5136 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1835,Z5762,Z1835,Z1835⟩,⟨(R u57 Z2936 57),Z6624,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3876,(R Z7322 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4322 u91 91),(R (R Z7563 u55 55) u108 108),(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5316 u90 90) u91 91),Z1129,Z1129⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨Z3325,Z6861,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z320 71),(R Z4715 u117 117),(R (R Z7750 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R Z1496 u94 94),(R Z5444 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2423 u43 43),(R Z6326 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3534,Z6965,Z3534,Z3534⟩⟩,⟨⟨Z615,(R (R Z5066 u20 20) u84 84),Z615,Z615⟩,⟨Z1740,Z5611,Z1740,Z1740⟩,⟨Z2660,Z6500,Z2660,Z2660⟩,⟨Z3752,Z7153,Z3752,Z3752⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5170 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u108 108),(R Z5828 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2957 121),Z6664,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4060 u90 90),(R Z7402 u80 80),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4362 u91 91),Z7607,(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1175 71),(R Z5350 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),Z4923,(R Z7787 u108 108),(R u7 Z342 7)⟩,⟨Z1581,(R Z5471 u91 91),Z1581,Z1581⟩,⟨(R (R Z2501 u108 108) u110 110),Z6370,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3594,(R Z6995 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z651,(R (R (R Z5086 u20 20) u84 84) u90 90),Z651,Z651⟩,⟨Z1761,Z5656,Z1761,Z1761⟩,⟨(R Z2690 u20 20),(R Z6532 u55 55),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3787,(R Z7203 u75 75),Z3787,Z3787⟩⟩,⟨⟨(R Z915 u90 90),(R Z5202 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1923 u103 103) u117 117),Z5960,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z3018,Z6713,Z3018,Z3018⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7456 u80 80),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4170 u20 20) u84 84),Z7489,(R u65 Z21 65)⟩,⟨Z1051,Z5239,Z1051,Z1051⟩,⟨(R Z1974 u110 110),Z6010,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3119,Z6794,Z3119,Z3119⟩⟩,⟨⟨Z261,(R Z4500 u117 117),(R Z7692 u28 28),Z261⟩,⟨(R u57 Z1248 57),(R Z5380 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,(R (R Z6220 u75 75) u108 108),Z2253,Z2253⟩,⟨Z3445,(R (R Z6913 u75 75) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z440,(R Z4975 u117 117),(R Z7823 u108 108),Z440⟩,⟨(R (R Z1658 u80 80) u94 94),Z5515,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2581 u54 54),Z6420,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3651,(R (R Z7049 u75 75) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5117 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z5715,Z1823,Z1823⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6593,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨Z3854,(R (R Z7287 u75 75) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4284 u90 90),(R Z7526 u28 28),(R u1 Z37 1)⟩,⟨Z1103,Z5286,Z1103,Z1103⟩,⟨(R u56 Z2044 56),Z6046,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z6843 u28 28),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z298,Z4642,(R Z7733 u28 28),Z298⟩,⟨Z1447,(R Z5424 u91 91),Z1447,Z1447⟩,⟨Z2339,(R Z6294 u80 80),Z2339,Z2339⟩,⟨Z3500,(R Z6939 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5016,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1712,Z5590,Z1712,Z1712⟩,⟨(R Z2634 u55 55),Z6464,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3712,(R Z7103 u108 108),Z3712,Z3712⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5142 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1839,Z5769,Z1839,Z1839⟩,⟨(R u57 Z2945 57),Z6634,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,(R Z7339 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4329 u91 91),(R Z7584 u108 108),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R Z5321 u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),Z6108,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3333,(R Z6868 u55 55),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4906 u20 20) u84 84) u91 91),(R (R Z7759 u28 28) u108 108),(R u71 Z327 71)⟩,⟨Z1553,(R Z5452 u91 91),Z1553,Z1553⟩,⟨(R u107 Z2440 107),(R Z6340 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3548,Z6975,Z3548,Z3548⟩⟩,⟨⟨Z625,(R (R Z5071 u20 20) u84 84),Z625,Z625⟩,⟨Z1746,Z5626,Z1746,Z1746⟩,⟨Z2664,Z6508,Z2664,Z2664⟩,⟨Z3759,Z7165,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5176 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u108 108),(R Z5839 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2961 121),(R Z6674 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4080,(R (R Z7407 u80 80) u108 108),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4371,(R Z7623 u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨(R u56 Z1197 56),(R Z5356 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2160,(R Z6156 u108 108),Z2160,Z2160⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),Z4932,(R Z7795 u55 55),(R u71 Z363 71)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5484 u91 91) u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6378,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3611,Z7004,Z3611,Z3611⟩⟩,⟨⟨Z657,(R (R (R Z5091 u20 20) u84 84) u91 91),Z657,Z657⟩,⟨Z1765,Z5665,Z1765,Z1765⟩,⟨Z2706,(R Z6542 u28 28),Z2706,Z2706⟩,⟨Z3801,(R Z7243 u75 75),Z3801,Z3801⟩⟩,⟨⟨(R Z938 u20 20),(R Z5209 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,(R Z5972 u80 80),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6722,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7461 u80 80),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4142 u20 20) u84 84),(R Z7469 u80 80),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5215 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5984,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6743,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z194,(R Z4408 u117 117),Z7636,Z194⟩,⟨Z1222,(R Z5365 u90 90),Z1222,Z1222⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6172 u75 75),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩,⟨⟨(R Z386 u80 80),(R Z4952 u91 91),(R Z7802 u55 55),(R Z386 u80 80)⟩,⟨Z1614,(R Z5492 u91 91),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6392,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z7014,Z3619,Z3619⟩⟩,⟨⟨Z683,(R (R (R Z5097 u20 20) u84 84) u91 91),Z683,Z683⟩,⟨(R Z1790 u43 43),(R Z5683 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6568 u28 28) u55 55),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3809,(R Z7265 u75 75),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4183 u20 20) u84 84),Z7505,(R u65 Z26 65)⟩,⟨(R Z1074 u117 117),Z5250,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1986 7),Z6022,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6806,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z270,Z4562,(R Z7708 u108 108),Z270⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6236 u80 80),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3455,(R Z6922 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R Z462 u12 12),(R Z4987 u117 117),Z7835,(R Z462 u12 12)⟩,⟨(R u1 Z1672 1),Z5524,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6430,Z2596,Z2596⟩,⟨Z3671,(R Z7064 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,(R Z5734 u117 117),Z1828,Z1828⟩,⟨(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),Z6608,(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩,⟨Z3862,(R Z7299 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4306 u90 90),Z7541,(R u1 Z42 1)⟩,⟨Z1118,Z5293,Z1118,Z1118⟩,⟨Z2071,Z6068,Z2071,Z2071⟩,⟨Z3317,Z6851,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z309 7),(R Z4660 u117 117),(R (R Z7740 u28 28) u55 55),(R u7 Z309 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5431 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2347,(R Z6308 u80 80),Z2347,Z2347⟩,⟨Z3517,Z6950,Z3517,Z3517⟩⟩,⟨⟨(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108)⟩,⟨Z1724,Z5600,Z1724,Z1724⟩,⟨Z2647,(R Z6480 u108 108),Z2647,Z2647⟩,⟨Z3732,Z7140,Z3732,Z3732⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5152 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,(R Z5779 u117 117),Z1851,Z1851⟩,⟨(R u121 Z2950 121),Z6646,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3885,Z7372,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4343 u91 91),(R Z7592 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5340 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6122,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3353,Z6875,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4911 u20 20) u84 84),Z7771,(R u7 Z335 7)⟩,⟨(R u63 Z1562 63),(R Z5459 u91 91),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2463,Z6352,Z2463,Z2463⟩,⟨Z3568,Z6983,Z3568,Z3568⟩⟩,⟨⟨Z637,(R (R (R Z5077 u20 20) u84 84) u90 90),Z637,Z637⟩,⟨Z1754,(R Z5634 u117 117),Z1754,Z1754⟩,⟨(R u56 Z2671 56),(R Z6518 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3776,(R Z7179 u75 75),Z3776,Z3776⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R Z5858 u117 117),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6694 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4100,(R Z7432 u80 80),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4150 u20 20) u84 84),(R Z7480 u80 80),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z5220 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,Z5996,Z1957,Z1957⟩,⟨(R (R Z3094 u28 28) u64 64),Z6771,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4437,(R Z7646 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5369 u90 90) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2232 107),(R Z6184 u75 75),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3424,Z6898,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),(R Z4960 u91 91),(R Z7808 u108 108),(R u1 Z398 1)⟩,⟨Z1637,(R (R Z5499 u91 91) u117 117),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z6404,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7027 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5105 u20 20) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u107 Z1805 107),Z5691,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6576,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z3828,(R Z7273 u75 75),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4239 u117 117),(R Z7512 u28 28),(R u65 Z30 65)⟩,⟨Z1079,Z5261,Z1079,Z1079⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R u126 Z3201 126),Z6818,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z290,Z4582,Z7715,Z290⟩,⟨Z1355,(R Z5401 u90 90),Z1355,Z1355⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,⟨Z3471,Z6927,Z3471,Z3471⟩⟩,⟨⟨Z473,Z4995,Z7846,Z473⟩,⟨(R u65 Z1694 65),(R Z5538 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z6442,Z2607,Z2607⟩,⟨Z3689,(R Z7073 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z5131 u20 20) u84 84),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1832,Z5745,Z1832,Z1832⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6616 u108 108),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,⟨Z3873,(R (R Z7306 u55 55) u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4315 u91 91),(R Z7557 u108 108),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),(R Z5308 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6080,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3322,Z6858,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),(R Z4679 u117 117),(R (R Z7744 u28 28) u108 108),(R u7 Z317 7)⟩,⟨Z1487,(R Z5437 u91 91),Z1487,Z1487⟩,⟨(R u63 Z2411 63),(R Z6320 u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3524,Z6957,Z3524,Z3524⟩⟩,⟨⟨Z605,(R (R Z5062 u20 20) u84 84),Z605,Z605⟩,⟨Z1734,Z5606,Z1734,Z1734⟩,⟨Z2656,(R Z6492 u55 55),Z2656,Z2656⟩,⟨Z3738,Z7147,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5166 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1860,Z5823,Z1860,Z1860⟩,⟨(R u121 Z2954 121),Z6656,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7389,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4355 u91 91) u117 117),(R (R Z7596 u28 28) u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5345 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z6881,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4916 u20 20) u84 84),(R Z7778 u108 108),(R u7 Z339 7)⟩,⟨(R u63 Z1571 63),(R Z5467 u91 91),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6362 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3575,Z6990,Z3575,Z3575⟩⟩,⟨⟨Z647,(R (R (R Z5082 u20 20) u84 84) u90 90),Z647,Z647⟩,⟨Z1758,(R Z5648 u117 117),Z1758,Z1758⟩,⟨(R u56 Z2678 56),Z6528,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3783,(R (R Z7195 u75 75) u80 80),Z3783,Z3783⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5198 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1919 u103 103),Z5954,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6709 u55 55),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4123 u20 20) u84 84),(R (R Z7440 u80 80) u108 108),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4163 u20 20) u84 84),(R (R Z7484 u80 80) u108 108),(R u1 Z18 1)⟩,⟨Z1044,(R Z5231 u117 117),Z1044,Z1044⟩,⟨Z1969,Z6004,Z1969,Z1969⟩,⟨Z3106,(R Z6785 u80 80),Z3106,Z3106⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4455 u117 117),(R Z7678 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5376 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6208 u75 75),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3430,(R Z6910 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z430 65),Z4967,(R Z7813 u108 108),(R u65 Z430 65)⟩,⟨(R Z1654 u94 94),Z5511,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2556 u117 117),(R Z6412 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R Z7036 u55 55),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5113 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,Z5700,Z1820,Z1820⟩,⟨(R u126 Z2818 126),(R Z6585 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,(R Z7284 u75 75),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4266 u90 90),Z7517,(R u65 Z34 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5273 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2038 56),Z6040,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6839 u28 28),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z294,(R Z4635 u117 117),(R Z7727 u108 108),Z294⟩,⟨(R Z1365 u28 28),(R Z5419 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6272,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,(R (R Z6936 u28 28) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z484,Z5002,(R (R Z7850 u55 55) u108 108),Z484⟩,⟨(R u65 Z1701 65),Z5572,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2612,Z6452,Z2612,Z2612⟩,⟨Z3707,Z7090,Z3707,Z3707⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5138 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1836,(R Z5764 u117 117),Z1836,Z1836⟩,⟨(R u57 Z2939 57),(R Z6626 u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3877,Z7332,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4324 u91 91),(R Z7568 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5317 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6098 u55 55),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z6864,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z321 71),(R Z4716 u117 117),(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨(R Z1497 u94 94),(R Z5446 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u107 Z2428 107),(R Z6328 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3545,Z6966,Z3545,Z3545⟩⟩,⟨⟨Z620,(R (R Z5067 u20 20) u84 84),Z620,Z620⟩,⟨Z1741,Z5612,Z1741,Z1741⟩,⟨Z2661,Z6502,Z2661,Z2661⟩,⟨Z3754,(R Z7154 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5172 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1867,Z5830,Z1867,Z1867⟩,⟨(R u121 Z2958 121),Z6666,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4064 u91 91),(R Z7403 u80 80),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4363 u91 91),(R Z7608 u108 108),(R Z163 u12 12)⟩,⟨Z1182,(R Z5352 u90 90),Z1182,Z1182⟩,⟨Z2151,Z6149,Z2151,Z2151⟩,⟨Z3378,(R Z6886 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z343 7),Z4925,Z7788,(R u7 Z343 7)⟩,⟨Z1582,(R Z5481 u91 91),Z1582,Z1582⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6372,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3596,(R Z6996 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z652,(R (R (R Z5088 u20 20) u84 84) u91 91),Z652,Z652⟩,⟨Z1762,(R Z5659 u117 117),Z1762,Z1762⟩,⟨Z2694,(R Z6534 u28 28),Z2694,Z2694⟩,⟨Z3789,(R (R Z7217 u28 28) u75 75),Z3789,Z3789⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,(R Z5964 u75 75),Z1924,Z1924⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6717,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R Z7457 u80 80) u108 108),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4172 u20 20) u84 84),(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨Z1054,(R Z5243 u117 117),Z1054,Z1054⟩,⟨(R Z1975 u110 110),Z6012,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3120 u108 108),Z6795,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z263,Z4523,(R (R Z7696 u28 28) u55 55),Z263⟩,⟨(R u121 Z1279 121),(R Z5390 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6224 u75 75),Z2254,Z2254⟩,⟨Z3446,(R Z6915 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z446,Z4977,Z7825,Z446⟩,⟨Z1659,(R Z5517 u117 117),Z1659,Z1659⟩,⟨(R Z2582 u54 54),Z6422,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3653,(R Z7051 u75 75),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5119 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,Z5726,Z1824,Z1824⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6594,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3858,(R Z7290 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4286 u90 90),(R Z7535 u108 108),(R u1 Z38 1)⟩,⟨Z1105,Z5287,Z1105,Z1105⟩,⟨(R u56 Z2047 56),Z6052,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3302 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4643,(R Z7734 u28 28),(R u7 Z302 7)⟩,⟨Z1458,(R Z5425 u91 91),Z1458,Z1458⟩,⟨(R Z2342 u110 110),(R Z6296 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3501,(R Z6941 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5019,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1713,Z5593,Z1713,Z1713⟩,⟨(R Z2635 u55 55),Z6466,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3713,Z7121,Z3713,Z3713⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5146 u20 20) u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1845,(R Z5770 u117 117),Z1845,Z1845⟩,⟨(R u57 Z2946 57),Z6636,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,(R Z7349 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4332 u91 91),(R Z7588 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6112 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3335,Z6869,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4907 u20 20) u84 84),(R (R Z7762 u28 28) u55 55),(R u71 Z328 71)⟩,⟨Z1554,(R Z5454 u91 91),Z1554,Z1554⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6342 u80 80),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3550,Z6976,Z3550,Z3550⟩⟩,⟨⟨Z628,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z628,Z628⟩,⟨Z1749,Z5627,Z1749,Z1749⟩,⟨Z2665,Z6510,Z2665,Z2665⟩,⟨Z3760,(R Z7166 u55 55),Z3760,Z3760⟩⟩,⟨⟨Z859,(R (R Z5178 u20 20) u84 84),Z859,Z859⟩,⟨Z1871,Z5841,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6680,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4083,(R Z7409 u80 80),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4379,(R Z7626 u55 55),(R u76 Z178 76)⟩,⟨(R u56 Z1198 56),(R Z5357 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2161 u46 46),Z6160,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3385,Z6890,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z364 71),Z4935,(R Z7796 u55 55),(R u71 Z364 71)⟩,⟨(R Z1603 u127 127),(R Z5486 u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2507,Z6380,Z2507,Z2507⟩,⟨Z3613,(R Z7005 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z663,(R (R (R Z5092 u20 20) u84 84) u91 91),Z663,Z663⟩,⟨Z1771,Z5666,Z1771,Z1771⟩,⟨(R Z2713 u120 120),(R Z6544 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3803,(R (R Z7244 u75 75) u108 108),Z3803,Z3803⟩⟩,⟨⟨(R Z940 u20 20),(R Z5210 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6723,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R (R Z4136 u20 20) u84 84),(R Z7463 u80 80),(R (R Z4136 u20 20) u84 84),(R (R Z4136 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4144 u20 20) u84 84),(R (R Z7470 u80 80) u108 108),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5216 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,Z5986,Z1951,Z1951⟩,⟨Z3071,(R Z6756 u75 75),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4413,Z7638,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5366 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2187 u110 110),(R (R Z6176 u75 75) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩,⟨⟨Z387,(R Z4953 u91 91),Z7803,Z387⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5494 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6394,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,Z7017,Z3620,Z3620⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1791 u43 43),Z5685,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2738,Z6572,Z2738,Z2738⟩,⟨Z3823,(R Z7267 u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4184 u20 20) u84 84),Z7507,(R u65 Z27 65)⟩,⟨(R Z1075 u117 117),Z5251,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),(R Z6026 u55 55),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3195 126),(R Z6808 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z287,(R Z4575 u117 117),Z7710,Z287⟩,⟨(R Z1312 u28 28),(R Z5397 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6240,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3458,Z6923,Z3458,Z3458⟩⟩,⟨⟨(R Z464 u12 12),Z4989,(R Z7843 u108 108),(R Z464 u12 12)⟩,⟨(R u1 Z1675 1),Z5525,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2598,Z6432,Z2598,Z2598⟩,⟨Z3672,(R Z7067 u55 55),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5125 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z5736,Z1829,Z1829⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z6610,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩,⟨Z3863,(R Z7302 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4307 u90 90),Z7544,(R u1 Z43 1)⟩,⟨Z1121,(R Z5294 u117 117),Z1121,Z1121⟩,⟨Z2074,Z6074,Z2074,Z2074⟩,⟨Z3318,(R Z6852 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z310 7),Z4665,(R Z7741 u28 28),(R u7 Z310 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5433 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,(R (R Z6312 u28 28) u80 80),Z2401,Z2401⟩,⟨Z3519,Z6952,Z3519,Z3519⟩⟩,⟨⟨(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),(R (R (R Z5058 u20 20) u84 84) u91 91),(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108)⟩,⟨Z1726,Z5601,Z1726,Z1726⟩,⟨Z2649,Z6484,Z2649,Z2649⟩,⟨Z3733,(R Z7141 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1854,(R Z5784 u117 117),Z1854,Z1854⟩,⟨(R u121 Z2951 121),(R Z6650 u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3886,Z7375,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4344 u91 91),(R (R Z7593 u28 28) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5341 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6126,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3355,Z6876,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4913 u20 20) u84 84),(R Z7772 u108 108),(R u7 Z336 7)⟩,⟨Z1564,(R Z5462 u91 91),Z1564,Z1564⟩,⟨Z2472,Z6356,Z2472,Z2472⟩,⟨Z3570,Z6985,Z3570,Z3570⟩⟩,⟨⟨Z641,(R (R (R Z5078 u20 20) u84 84) u90 90),Z641,Z641⟩,⟨Z1755,(R Z5639 u117 117),Z1755,Z1755⟩,⟨(R u56 Z2672 56),(R Z6520 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3778,(R Z7185 u75 75),Z3778,Z3778⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5193 u90 90) u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1888,Z5874,Z1888,Z1888⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6698 u55 55) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4107 u117 117),(R Z7436 u80 80),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4151 u20 20) u84 84),(R Z7481 u80 80),(R u1 Z15 1)⟩,⟨Z1023,Z5222,Z1023,Z1023⟩,⟨Z1962,Z5998,Z1962,Z1962⟩,⟨(R (R Z3097 u28 28) u64 64),Z6774,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4439,Z7654,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5371 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6188 u75 75),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3425,Z6899,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),(R Z4961 u91 91),Z7809,(R u65 Z418 65)⟩,⟨Z1639,(R (R Z5504 u91 91) u117 117),Z1639,Z1639⟩,⟨(R u121 Z2542 121),Z6406,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7028,Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5107 u20 20) u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1814 u103 103),Z5693,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6580,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3829,(R (R Z7274 u75 75) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4246,Z7513,(R u65 Z31 65)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨Z2031,Z6032,Z2031,Z2031⟩,⟨(R u126 Z3204 126),Z6831,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z291,Z4584,(R Z7722 u55 55),Z291⟩,⟨Z1358,(R (R Z5404 u90 90) u117 117),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6252,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R Z6928 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z477 76),Z4996,(R Z7847 u55 55),(R u76 Z477 76)⟩,⟨(R u65 Z1695 65),Z5544,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2608,(R Z6446 u55 55),Z2608,Z2608⟩,⟨Z3691,(R Z7077 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z772,(R (R Z5132 u20 20) u84 84),Z772,Z772⟩,⟨Z1833,(R Z5748 u117 117),Z1833,Z1833⟩,⟨(R u57 Z2933 57),Z6620,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3874,Z7308,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4316 u91 91),(R Z7560 u55 55),(R u65 Z63 65)⟩,⟨(R Z1127 u94 94),(R (R Z5314 u90 90) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6082,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3323,(R Z6859 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z318 71),Z4686,(R (R Z7747 u28 28) u55 55),(R u71 Z318 71)⟩,⟨Z1490,(R (R Z5439 u91 91) u117 117),Z1490,Z1490⟩,⟨(R u63 Z2415 63),(R Z6322 u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3527,(R Z6958 u55 55),Z3527,Z3527⟩⟩,⟨⟨Z606,(R (R Z5063 u20 20) u84 84),Z606,Z606⟩,⟨Z1735,Z5609,Z1735,Z1735⟩,⟨Z2658,(R Z6493 u28 28),Z2658,Z2658⟩,⟨Z3739,(R Z7148 u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5167 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,(R Z5824 u117 117),Z1863,Z1863⟩,⟨(R u121 Z2955 121),(R Z6658 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4055,Z7390,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4356 u91 91) u117 117),(R Z7604 u55 55),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5346 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6142,Z2136,Z2136⟩,⟨Z3373,(R Z6883 u55 55),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4917 u20 20) u84 84) u117 117),Z7782,(R u7 Z340 7)⟩,⟨(R u63 Z1572 63),(R Z5468 u91 91),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6366,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3589,(R Z6992 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z649,(R (R (R Z5083 u20 20) u84 84) u90 90),Z649,Z649⟩,⟨Z1759,Z5653,Z1759,Z1759⟩,⟨Z2680,(R Z6529 u55 55),Z2680,Z2680⟩,⟨Z3784,(R (R Z7197 u75 75) u80 80),Z3784,Z3784⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5200 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5956,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6710 u55 55),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7442 u80 80),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4166 u20 20) u84 84),(R Z7486 u80 80),(R u65 Z19 65)⟩,⟨Z1047,Z5235,Z1047,Z1047⟩,⟨(R Z1971 u110 110),Z6006,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3115,(R (R Z6789 u80 80) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z247,Z4469,Z7679,Z247⟩,⟨(R u57 Z1244 57),(R Z5377 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6212 u75 75),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3441,(R Z6911 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z431 65),Z4968,Z7815,(R u65 Z431 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5513,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2560,Z6416,Z2560,Z2560⟩,⟨Z3647,(R Z7046 u75 75),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5115 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,(R Z5703 u117 117),Z1821,Z1821⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6588 u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3835,(R Z7285 u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,(R Z4274 u90 90),(R Z7518 u108 108),Z35⟩,⟨(R (R Z1101 u30 30) u54 54),Z5275,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2041,(R Z6042 u80 80),Z2041,Z2041⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6840 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z295,(R Z4636 u117 117),(R (R Z7729 u55 55) u108 108),Z295⟩,⟨(R u76 Z1439 76),(R Z5420 u91 91),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,Z6286,Z2334,Z2334⟩,⟨Z3495,(R Z6937 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z491 u90 90),Z5005,(R (R Z7851 u55 55) u108 108),(R Z491 u90 90)⟩,⟨(R u65 Z1703 65),Z5575,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6460,Z2613,Z2613⟩,⟨Z3708,Z7100,Z3708,Z3708⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5140 u20 20) u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1837,Z5766,Z1837,Z1837⟩,⟨(R u57 Z2940 57),(R Z6628 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3878,(R Z7333 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4327 u91 91),Z7572,(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),(R Z6100 u55 55),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3328,(R Z6865 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4904 u20 20) u84 84),(R (R Z7753 u28 28) u55 55),(R u71 Z324 71)⟩,⟨(R Z1498 u94 94),(R Z5447 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2431,(R Z6332 u80 80),Z2431,Z2431⟩,⟨Z3546,(R Z6967 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z621,(R (R Z5068 u20 20) u84 84),Z621,Z621⟩,⟨Z1743,(R Z5613 u117 117),Z1743,Z1743⟩,⟨Z2662,Z6504,Z2662,Z2662⟩,⟨Z3756,Z7158,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5173 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u108 108),(R Z5833 u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2959 121),(R Z6670 u55 55),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4071,(R Z7404 u80 80),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4364 u91 91),(R Z7614 u108 108),(R Z164 u20 20)⟩,⟨(R u56 Z1191 56),(R Z5353 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2157 u46 46),Z6150,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3380,Z6887,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z344 7),Z4926,Z7789,(R u7 Z344 7)⟩,⟨(R Z1600 u91 91),(R Z5482 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6374,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3609,(R (R Z7000 u28 28) u55 55),Z3609,Z3609⟩⟩,⟨⟨Z653,(R (R (R Z5089 u20 20) u84 84) u91 91),Z653,Z653⟩,⟨Z1763,Z5661,Z1763,Z1763⟩,⟨Z2695,(R Z6538 u28 28),Z2695,Z2695⟩,⟨Z3794,(R (R Z7228 u28 28) u75 75),Z3794,Z3794⟩⟩,⟨⟨Z917,(R Z5206 u90 90),Z917,Z917⟩,⟨Z1925,Z5968,Z1925,Z1925⟩,⟨(R u57 Z3020 57),Z6719,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7458 u80 80),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7502 u28 28),(R u65 Z23 65)⟩,⟨Z1060,Z5245,Z1060,Z1060⟩,⟨(R Z1976 u110 110),(R Z6014 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3121 u108 108),Z6797,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z267,(R Z4539 u117 117),(R Z7701 u108 108),Z267⟩,⟨(R u121 Z1280 121),(R Z5391 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R Z6226 u75 75),Z2256,Z2256⟩,⟨Z3451,Z6918,Z3451,Z3451⟩⟩,⟨⟨Z450,Z4979,(R Z7826 u55 55),Z450⟩,⟨(R u1 Z1663 1),Z5519,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u54 54),Z6424,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3661,Z7056,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5120 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z5727,Z1825,Z1825⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z6600 u55 55),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,⟨Z3859,(R Z7295 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4288 u90 90),Z7536,(R u1 Z39 1)⟩,⟨Z1108,(R Z5288 u117 117),Z1108,Z1108⟩,⟨Z2052,Z6056,Z2052,Z2052⟩,⟨(R u126 Z3303 126),(R (R Z6847 u28 28) u55 55),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4644,(R Z7735 u28 28),(R u7 Z304 7)⟩,⟨Z1461,(R Z5426 u91 91),Z1461,Z1461⟩,⟨(R Z2344 u110 110),(R Z6300 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3503,(R (R Z6942 u80 80) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z519 u43 43),Z5040,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1717,(R Z5594 u117 117),Z1717,Z1717⟩,⟨Z2642,Z6468,Z2642,Z2642⟩,⟨Z3715,Z7123,Z3715,Z3715⟩⟩,⟨⟨Z811,(R (R Z5149 u20 20) u84 84),Z811,Z811⟩,⟨Z1847,Z5772,Z1847,Z1847⟩,⟨(R u57 Z2947 57),(R Z6638 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,(R Z7353 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4338 u91 91),(R Z7589 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,(R Z6870 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4908 u20 20) u84 84),(R (R (R Z7765 u28 28) u55 55) u108 108),(R u71 Z330 71)⟩,⟨Z1555,(R Z5456 u91 91),Z1555,Z1555⟩,⟨Z2454,(R Z6344 u80 80),Z2454,Z2454⟩,⟨Z3563,(R Z6978 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z631,(R (R (R Z5074 u20 20) u84 84) u90 90),Z631,Z631⟩,⟨Z1750,(R Z5628 u117 117),Z1750,Z1750⟩,⟨Z2666,Z6512,Z2666,Z2666⟩,⟨Z3762,(R Z7172 u55 55),Z3762,Z3762⟩⟩,⟨⟨Z864,(R (R (R Z5179 u20 20) u84 84) u117 117),Z864,Z864⟩,⟨Z1873,Z5845,Z1873,Z1873⟩,⟨(R u121 Z2963 121),Z6682,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4091,(R (R Z7413 u28 28) u80 80),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4392,(R Z7627 u108 108),(R u76 Z182 76)⟩,⟨(R u56 Z1202 56),(R (R Z5359 u90 90) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2162 u46 46),Z6162,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3386,(R Z6891 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z366 71),(R Z4940 u90 90),Z7798,(R u71 Z366 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5488 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2509 57),Z6382,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7009,Z3615,Z3615⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5094 u20 20) u84 84) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1787 u43 43),(R Z5668 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6550 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3805,(R Z7260 u75 75),Z3805,Z3805⟩⟩,⟨⟨(R Z941 u20 20),(R Z5211 u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5976,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z6724,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4138 u20 20) u84 84),(R (R Z7464 u80 80) u108 108),(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33545 ok33545)
