import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s18726 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035933474257109044) (lf 155653) (lf 155653)) (node (lf 164929764409380) (lf 134705745428584) (lf 164929764409380) (lf 164929764409380)) (lf 52232909840411) (lf 3309863)) (node (node (lf 112710479093893) (lf 119859653066816) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227824150619963546) (lf 7674755343157132083220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 107598678058756990325784612) (lf 3408225)) (node (node (lf 153933305790484) (lf 1117012562409242714) (lf 153933305790484) (lf 153933305790484)) (node (lf 125907840311429) (lf 127557845778536) (lf 125907840311429) (lf 125907840311429)) (lf 24696963152) (lf 13690830859)) (node (node (lf 87046200935750735069642768) (lf 1130534358689366042) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8117504253868195217548) (lf 2056429) (lf 8412490002516081475612))) (node (node (node (lf 1597587) (lf 136347495596084) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 7305577262904345001996) (lf 4228243499) (lf 4228243499)) (lf 15101305037) (lf 3473723)) (node (node (lf 1695903) (lf 123158724870216) (lf 1695903) (lf 1695903)) (node (lf 12819325087) (lf 882806692101259286) (lf 12819325087) (lf 12819325087)) (lf 131407277777063) (lf 3408241)) (node (node (lf 8043492070650799079562) (lf 16643981418) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1646665) (lf 2023669) (lf 85767544340504)) (node (node (lf 11208532131) (lf 1130534359360454692) (lf 11208532131) (lf 11208532131)) (lf 14966989007) (lf 17248821441) (lf 8486367050803601473564))) (node (node (node (lf 11074183301) (lf 136347495776308) (lf 11074183301) (lf 11074183301)) (node (lf 12550824099) (lf 7453250294686092181516) (lf 12550824099) (lf 12550824099)) (lf 1843297) (lf 3342661)) (node (node (lf 1204243) (lf 13691076684) (lf 1204243) (lf 1204243)) (node (lf 9445602264933595545776) (lf 8560226086891635212320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121032805) (lf 3375485)) (node (node (lf 6936696433977169445004) (lf 1130496974890811412) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 128107668906181) (lf 958565) (lf 102261695397912)) (node (node (lf 55528894341157) (lf 1130517867088445482) (lf 55528894341157) (lf 55528894341157)) (lf 123709085573325) (lf 3260685) (lf 10469851164))) (node (node (node (lf 614411) (lf 8486484160886587736122) (lf 614411) (lf 614411)) (node (lf 1107989974287270038) (lf 828752501322055700) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 9445746397716005191840) (lf 3342673)) (node (node (lf 46732801187861) (lf 1117012562409111638) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161633475) (lf 1044936279760633894) (lf 14161633475) (lf 14161633475)) (lf 13355992209000575549514) (lf 864785690750451723)) (node (node (lf 10805829787) (lf 1130507970141470742) (lf 10805829787) (lf 10805829787)) (lf 981897982156300426) (lf 141303956300009) (lf 7114227736)) (node (node (lf 25841543503907) (lf 138004280049768) (lf 25841543503907) (lf 25841543503907)) (lf 6107586627) (lf 3424537) (lf 11543412780)))) (node (node (node (node (lf 286739) (lf 109956800512052) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 1103512766159634536) (lf 97318390292645) (lf 97318390292645)) (lf 12765696389844702937114) (lf 3260715)) (node (node (lf 7526974222789667537028) (lf 125357211287616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107373) (lf 8781587009179482718228) (lf 12685107373) (lf 12685107373)) (lf 130307766132933) (lf 3375461)) (node (node (lf 50031738740763) (lf 125359358771296) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630279) (lf 1044946176573243466) (lf 1630279) (lf 1630279)) (lf 958547) (lf 14630469643)) (node (node (lf 123705863938193) (lf 1130514567882424352) (lf 123705863938193) (lf 123705863938193)) (lf 1695823) (lf 2105581) (lf 1008892084880834588))) (node (node (node (lf 1409392645) (lf 125351037157428) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 8191020978444014092300) (lf 7449600047) (lf 7449600047)) (lf 1826911) (lf 3277119)) (node (node (lf 5435957261) (lf 1008918473160163404) (lf 5435957261) (lf 5435957261)) (node (lf 175926223028256) (lf 1044936278686892054) (lf 175926223028256) (lf 175926223028256)) (lf 135805726941351) (lf 3506545)) (node (node (lf 1286173) (lf 1130491476795719692) (lf 1286173) (lf 1286173)) (lf 57729796874309) (lf 2056439) (lf 10469212184)) (node (node (lf 11476983971) (lf 101166210834470) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 3195139) (lf 8412634117704157593628))) (node (node (node (lf 319495) (lf 7527172404258653405242) (lf 319495) (lf 319495)) (node (lf 11363716796102272647188) (lf 882806691430170636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 193520556703776) (lf 3260743)) (node (node (lf 10134659219) (lf 136347495612500) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 118759068303396) (lf 1597507) (lf 1597507)) (lf 8121032805) (lf 3473789)) (node (node (lf 8117414155484147122316) (lf 101165002874900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14564335817) (lf 2007269) (lf 12885426200)) (node (node (lf 94569074278532) (lf 16845832368) (lf 94569074278532) (lf 94569074278532)) (lf 123709085556881) (lf 3244303) (lf 1008900880973856812))) (node (node (node (lf 1663115) (lf 123157785346106) (lf 1663115) (lf 1663115)) (node (lf 16711688377) (lf 936845489449074708) (lf 16711688377) (lf 16711688377)) (lf 6913040483) (lf 3473749)) (node (node (lf 10470203538) (lf 15033172054) (lf 10470203538) (lf 10470203538)) (node (lf 46734412161093) (lf 107764488994884) (lf 46734412161093) (lf 46734412161093)) (lf 15906676909) (lf 102258474123275)) (node (node (lf 10671579287) (lf 1130534358420930582) (lf 10671579287) (lf 10671579287)) (lf 44535388921925) (lf 136904835801273) (lf 125351037157400)) (node (node (lf 58827831861283) (lf 1130517868430622782) (lf 58827831861283) (lf 58827831861283)) (lf 119860928987282) (lf 3277083) (lf 9150566939844758159404)))) (node (node (node (node (lf 1138821) (lf 112155823800372) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 5903624713299868942348) (lf 130304007577741) (lf 130304007577741)) (lf 122610245001371) (lf 3375413)) (node (node (lf 385041) (lf 136352327729216) (lf 385041) (lf 385041)) (node (lf 12684992669) (lf 6272613643467817746454) (lf 12684992669) (lf 12684992669)) (lf 9003056068993060733092) (lf 3506533)) (node (node (lf 85232590957989897410068490) (lf 136354475212896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768226848774) (lf 8560172060188781084734) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 974899) (lf 15435874315)) (node (node (lf 1008911880453079196) (lf 96768030105636) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 5302214727) (lf 2007261) (lf 7527109337371195686940))) (node (node (node (lf 4630683653) (lf 14630469684) (lf 4630683653) (lf 4630683653)) (node (lf 11879678096) (lf 792716007184711692) (lf 11879678096) (lf 11879678096)) (lf 123710025195727) (lf 3440961)) (node (node (lf 11879456909) (lf 1026932871938097228) (lf 11879456909) (lf 11879456909)) (node (lf 106115691389089) (lf 936845489851727898) (lf 106115691389089) (lf 106115691389089)) (lf 8781695141208057757862) (lf 3408249)) (node (node (lf 18143888187405) (lf 1130507969470382092) (lf 18143888187405) (lf 18143888187405)) (lf 13490512069) (lf 2056419) (lf 11543085080)) (node (node (lf 15235113123) (lf 1130517866820010022) (lf 15235113123) (lf 15235113123)) (lf 8781650092566125297862) (lf 3260675) (lf 1116978477548601372))) (node (node (node (lf 13422952580) (lf 8043699252721969889338) (lf 13422952580) (lf 13422952580)) (node (lf 12416606359) (lf 5903633724897170210836) (lf 12416606359) (lf 12416606359)) (lf 123710025113761) (lf 3457353)) (node (node (lf 10403111059) (lf 1117015860944044116) (lf 10403111059) (lf 10403111059)) (node (lf 5570617411) (lf 101166882275366) (lf 5570617411) (lf 5570617411)) (lf 136904835916005) (lf 94560952975371)) (node (node (lf 2214846487) (lf 1130517865612050452) (lf 2214846487) (lf 2214846487)) (lf 1663051) (lf 16712130791) (lf 1026930672914726936)) (node (node (lf 1368103) (lf 138002669371472) (lf 1368103) (lf 1368103)) (lf 941365585509941392) (lf 3227925) (lf 8412553061706957799468))) (node (node (node (lf 42334217805837) (lf 12483117114) (lf 42334217805837) (lf 42334217805837)) (node (lf 11585104751532957909018) (lf 891813891221798932) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15369789635) (lf 3440987)) (node (node (lf 10256524826167014998022) (lf 15435874390) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042086981) (lf 127555698294888) (lf 55531042086981) (lf 55531042086981)) (lf 7449960551) (lf 102260219002891)) (node (node (lf 14966579351) (lf 1130496975293464602) (lf 14966579351) (lf 14966579351)) (lf 1495239061920104516) (lf 2056315) (lf 15033171992)) (node (node (lf 102815948431523) (lf 1130517868967493702) (lf 102815948431523) (lf 102815948431523)) (lf 12544308434414017740820) (lf 3490077) (lf 125355869110316)))) (node (node (node (node (lf 1204363) (lf 1117004865827602484) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 792714907673067532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9224362949183415074970) (lf 3506485)) (node (node (lf 1302673) (lf 109958277005384) (lf 1302673) (lf 1302673)) (node (lf 1432179320012783646) (lf 828753600967917590) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 61029942616135) (lf 3457387)) (node (node (lf 120407060603027) (lf 15301689444) (lf 120407060603027) (lf 120407060603027)) (lf 113263121064130) (lf 811091) (lf 774704900767711256)) (node (node (lf 1335331) (lf 1130512369127571492) (lf 1335331) (lf 1335331)) (lf 7449731143) (lf 1810621) (lf 9150422815860589019164))) (node (node (node (lf 1351813) (lf 15033172020) (lf 1351813) (lf 1351813)) (node (lf 3557187603) (lf 7453178237092054122508) (lf 3557187603) (lf 3557187603)) (lf 123160269373598) (lf 3547567)) (node (node (lf 1712273) (lf 123158993305676) (lf 1712273) (lf 1712273)) (node (lf 106115557105825) (lf 101166882226208) (lf 106115557105825) (lf 106115557105825)) (lf 1908841) (lf 3506553)) (node (node (lf 1279038238836817932) (lf 1130534357749841932) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14564270279) (lf 1859763) (lf 136347495333912)) (node (node (lf 55528894275619) (lf 1130507971483648042) (lf 55528894275619) (lf 55528894275619)) (lf 6510223437) (lf 3514795) (lf 8412724189696705167388))) (node (node (node (lf 1138699) (lf 1026922976333430842) (lf 1138699) (lf 1138699)) (node (lf 12013854871) (lf 828750302298767380) (lf 12013854871) (lf 12013854871)) (lf 141302345441441) (lf 3457357)) (node (node (lf 1220629) (lf 15435874388) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 909828290939273254) (lf 15235326147) (lf 15235326147)) (lf 128108541542600) (lf 10469212171)) (node (node (lf 6375596059) (lf 1103509461987557396) (lf 6375596059) (lf 6375596059)) (lf 99740291179273090748661770) (lf 1693419988264583272) (lf 1026932871938015256)) (node (node (lf 7046750245) (lf 138004682637422) (lf 7046750245) (lf 7046750245)) (lf 1728595) (lf 3277079) (lf 9150503889449974857772))) (node (node (node (lf 81000834017453136196747268) (lf 9150503900445091135552) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015911211163) (lf 999900282278887444) (lf 105015911211163) (lf 105015911211163)) (lf 1876069) (lf 3211615)) (node (node (lf 10671546515) (lf 123159932829786) (lf 10671546515) (lf 10671546515)) (node (lf 125907840311491) (lf 118760813232202) (lf 125907840311491) (lf 125907840311491)) (lf 16040902862) (lf 105558888153099)) (node (node (lf 53328528777241) (lf 1130512368456482842) (lf 53328528777241) (lf 53328528777241)) (lf 114912724082829) (lf 2056411) (lf 868376)) (node (node (lf 102266058326154) (lf 1130525565817438282) (lf 102266058326154) (lf 102266058326154)) (lf 15034163400) (lf 3244321) (lf 1008908577555300404))))) (node (node (node (node (node (lf 548869) (lf 1116998268757737524) (lf 548869) (lf 548869)) (node (lf 164929764409356) (lf 130856380227694) (lf 164929764409356) (lf 164929764409356)) (lf 50033349713947) (lf 3408169)) (node (node (lf 112711552835717) (lf 8412724209487914467392) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224218816401005428890) (lf 972891878654083092) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 13134604253569890156580) (lf 3440993)) (node (node (lf 153933775577108) (lf 14630600794) (lf 153933775577108) (lf 153933775577108)) (node (lf 1026932878649893058) (lf 130856380661870) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 202317522337872) (lf 688139)) (node (node (lf 106113677910173) (lf 1130496975696117792) (lf 106113677910173) (lf 106113677910173)) (lf 8707854109071898132620) (lf 2056413) (lf 9150359765465805717532))) (node (node (node (lf 1597603) (lf 688180) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 7453151215494289850380) (lf 7449468971) (lf 7449468971)) (lf 15101304989) (lf 3506491)) (node (node (lf 113260302041226) (lf 126457259802696) (lf 113260302041226) (lf 113260302041226)) (node (lf 105565935583390) (lf 891813891356016662) (lf 105565935583390) (lf 105565935583390)) (lf 128108608413863) (lf 3441009)) (node (node (lf 8043618172539944263818) (lf 138002266234954) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 44535120453701) (lf 2056437) (lf 1026906483658555416)) (node (node (lf 11476967587) (lf 1130496976098770982) (lf 11476967587) (lf 11476967587)) (lf 16040730831) (lf 141303889002688) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 868404) (lf 13221666949) (lf 13221666949)) (node (lf 12550824083) (lf 972870987395973132) (lf 12550824083) (lf 12550824083)) (lf 53332689952801) (lf 3162439)) (node (node (lf 1543675923) (lf 136353133035596) (lf 1543675923) (lf 1543675923)) (node (lf 9445602264933595545760) (lf 828753601907441700) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7047258185) (lf 3391869)) (node (node (lf 8117288054694580748428) (lf 134701986775060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14564270277) (lf 958549) (lf 12482723864)) (node (node (lf 55528357404677) (lf 138003206193194) (lf 55528357404677) (lf 55528357404677)) (lf 123709085573321) (lf 3326221) (lf 136349911810076))) (node (node (node (lf 1155211) (lf 981886980462428218) (lf 1155211) (lf 1155211)) (node (lf 1107986675349635222) (lf 828753600833699860) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 9445746397716005126304) (lf 3375445)) (node (node (lf 46732801122309) (lf 14630469718) (lf 46732801122309) (lf 46732801122309)) (node (lf 15235375299) (lf 1071957877524906022) (lf 15235375299) (lf 15235375299)) (lf 13355992209000575549482) (lf 94563637493771)) (node (node (lf 10805829783) (lf 1130512368188047382) (lf 10805829783) (lf 10805829783)) (lf 981896882577490058) (lf 141303956185305) (lf 136347495596056)) (node (node (lf 58826892337187) (lf 138004682702958) (lf 58826892337187) (lf 58826892337187)) (lf 6107586579) (lf 3522841) (lf 1026915279752052780)))) (node (node (node (node (lf 548883) (lf 1026930672914726964) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 1130534363923857512) (lf 97318390292621) (lf 97318390292621)) (lf 12765696388194831515674) (lf 3391789)) (node (node (lf 7527046280383705464964) (lf 1035933474525855808) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685107357) (lf 5903651740395191353366) (lf 12685107357) (lf 12685107357)) (lf 128108474179749) (lf 3391845)) (node (node (lf 85231410240267290920763402) (lf 1035951066711900256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56630687899719) (lf 1044949475108126800) (lf 56630687899719) (lf 56630687899719)) (lf 1007735) (lf 15033171979)) (node (node (lf 123708011454621) (lf 1130525562998865952) (lf 123708011454621) (lf 123708011454621)) (lf 5436465227) (lf 2105565) (lf 1026906483658752028))) (node (node (node (lf 2483134469) (lf 704564) (lf 2483134469) (lf 2483134469)) (node (lf 106114751766673) (lf 8559955859918876213260) (lf 106114751766673) (lf 106114751766673)) (lf 53332690034775) (lf 3309887)) (node (node (lf 5436088337) (lf 1026932871938080844) (lf 5436088337) (lf 5436088337)) (node (lf 175926223028256) (lf 972881983183503382) (lf 175926223028256) (lf 175926223028256)) (lf 131407143297191) (lf 3539313)) (node (node (lf 18143888236565) (lf 1103472078054785036) (lf 18143888236565) (lf 18143888236565)) (lf 1477237857751474244) (lf 2023651) (lf 94561490010136)) (node (node (lf 12013854883) (lf 1130507971215212582) (lf 12013854883) (lf 12013854883)) (lf 14966972615) (lf 3219847) (lf 112160655638556))) (node (node (node (lf 581639) (lf 900822185693216826) (lf 581639) (lf 581639)) (node (lf 1387172460461588500) (lf 1044936278015803404) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 123710025212121) (lf 3293511)) (node (node (lf 10403094675) (lf 704596) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 1044931881579905060) (lf 4765294659) (lf 4765294659)) (lf 7047258185) (lf 3506557)) (node (node (lf 8117414157133615890572) (lf 138001058529300) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 15638077641) (lf 8121147495) (lf 918844280247222296)) (node (node (lf 125355869642914) (lf 138001461411902) (lf 125355869642914) (lf 125355869642914)) (lf 123709085524113) (lf 3260687) (lf 1116987273641361452))) (node (node (node (lf 1155085) (lf 125356808634426) (lf 1155085) (lf 1155085)) (node (lf 16644571321) (lf 118759068172308) (lf 16644571321) (lf 16644571321)) (lf 7181475939) (lf 3490133)) (node (node (lf 10000416900) (lf 125351439925334) (lf 10000416900) (lf 10000416900)) (node (lf 55530505183301) (lf 114361558761552) (lf 55530505183301) (lf 55530505183301)) (lf 15906480301) (lf 105557411659787)) (node (node (lf 12819095707) (lf 1130491477735243802) (lf 12819095707) (lf 12819095707)) (lf 44535388921869) (lf 9445854497302812360920) (lf 704536)) (node (node (lf 90067113590792198824411146) (lf 1130525565012131902) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 46734814781461) (lf 3293467) (lf 8412724198492798189612)))) (node (node (node (node (lf 1204357) (lf 112155958018100) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 6051198665889813790732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 120410684874907) (lf 3391797)) (node (node (lf 385031) (lf 918844280784126024) (lf 385031) (lf 385031)) (node (lf 1564735) (lf 828750302432985110) (lf 1564735) (lf 1564735)) (lf 9003074083391570215076) (lf 3539301)) (node (node (lf 87421711769747) (lf 1035953265735155812) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217821735768159698950) (lf 972891881875308612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1007715) (lf 868363)) (node (node (lf 8265006124671624773776) (lf 138000521789476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 6375989323) (lf 2007229) (lf 837755298235498524))) (node (node (node (lf 4630814725) (lf 1026943867054456884) (lf 4630814725) (lf 4630814725)) (node (lf 12886352016) (lf 828744804203675660) (lf 12886352016) (lf 12886352016)) (lf 123710025195679) (lf 3473729)) (node (node (lf 14026940557) (lf 13690912844) (lf 14026940557) (lf 14026940557)) (node (lf 106115691323553) (lf 792723705108398112) (lf 106115691323553) (lf 106115691323553)) (lf 9076843046387410583718) (lf 3424633)) (node (node (lf 10477894764999764770828) (lf 1130514566540247052) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 119311039013063) (lf 2056403) (lf 5637570584)) (node (node (lf 8338730055520019054755) (lf 1130525563401519142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712209) (lf 3318163) (lf 10469670940))) (node (node (node (lf 1638532) (lf 8412634134196832010298) (lf 1638532) (lf 1638532)) (node (lf 12819308711) (lf 792716007721582612) (lf 12819308711) (lf 12819308711)) (lf 141302345490593) (lf 3195211)) (node (node (lf 14161207443) (lf 15033172052) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 855785095410728998) (lf 13356277955) (lf 13356277955)) (lf 128108608659657) (lf 102258473893899)) (node (node (lf 4228128799) (lf 134704671129620) (lf 4228128799) (lf 4228128799)) (lf 58829979623499) (lf 2040055) (lf 13422362648)) (node (node (lf 10847144907794593103878) (lf 14496956539) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1008921229322190992) (lf 3162391) (lf 837764095804915756))) (node (node (node (lf 80999653353768227677749252) (lf 136351925076026) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11585104749883086422042) (lf 909828289731313684) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15369789603) (lf 3473755)) (node (node (lf 84023517438318590189256710) (lf 868438) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97926090784102505085681668) (lf 1044942877501489220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61030076833839) (lf 1026922976333217799)) (node (node (lf 14966841503) (lf 138000521707546) (lf 14966841503) (lf 14966841503)) (lf 1495239061920104460) (lf 1007723) (lf 1035953265466703896)) (node (node (lf 94569476931722) (lf 1130525565549002822) (lf 94569476931722) (lf 94569476931722)) (lf 1531287650685190164) (lf 3522845) (lf 1116987273641803820)))) (node (node (node (node (lf 1335435) (lf 13690830900) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 828743704692031500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101305051) (lf 3522869)) (node (node (lf 1695889) (lf 13422461000) (lf 1695889) (lf 1695889)) (node (lf 12953575611) (lf 792727002972241942) (lf 12953575611) (lf 12953575611)) (lf 57731273252903) (lf 3506539)) (node (node (lf 120409073885339) (lf 136354743648356) (lf 120409073885339) (lf 120409073885339)) (lf 1035941177416278210) (lf 811059) (lf 85765396856856)) (node (node (lf 2885984291) (lf 1103496268921569316) (lf 2885984291) (lf 2885984291)) (lf 7449862223) (lf 9445858999802391134396) (lf 102265050841116))) (node (node (node (lf 1613957) (lf 1117018059967332404) (lf 1613957) (lf 1613957)) (node (lf 1532083) (lf 8191048000041778364428) (lf 1532083) (lf 1532083)) (lf 1008928926708908190) (lf 3178821)) (node (node (lf 11879587985) (lf 9150611993433217990732) (lf 11879587985) (lf 11879587985)) (node (lf 106115288670369) (lf 882806692772347936) (lf 106115288670369) (lf 106115288670369)) (lf 7047274597) (lf 3539321)) (node (node (lf 88521223397517) (lf 1130488178797658132) (lf 88521223397517) (lf 88521223397517)) (lf 15638012103) (lf 1728691) (lf 426008)) (node (node (lf 3557138469) (lf 1130511270018580522) (lf 3557138469) (lf 3557138469)) (lf 6510223433) (lf 3178765) (lf 123155772080156))) (node (node (node (lf 106507) (lf 102261695610938) (lf 106507) (lf 106507)) (node (lf 12819161239) (lf 7674566191972782178324) (lf 12819161239) (lf 12819161239)) (lf 141302345375905) (lf 3490125)) (node (node (lf 29139004497941) (lf 136347495776340) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624729795) (lf 936849888703545382) (lf 13624729795) (lf 13624729795)) (lf 136355080093896) (lf 94561490010123)) (node (node (lf 4228112407) (lf 1130531059751780372) (lf 4228112407) (lf 4228112407)) (lf 120410416455883) (lf 1693419988264583272) (lf 13690830872)) (node (node (lf 19865075750) (lf 16443441336) (lf 19865075750) (lf 19865075750)) (lf 5839167571) (lf 3293463) (lf 112161729380396))) (node (node (node (lf 95118293082253) (lf 112163071557696) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816351084699) (lf 1044936278552674324) (lf 102816351084699) (lf 102816351084699)) (lf 57731139018789) (lf 3277151)) (node (node (lf 10604437650) (lf 125358956118106) (lf 10604437650) (lf 10604437650)) (node (lf 125907840344261) (lf 118761215885392) (lf 125907840344261) (lf 125907840344261)) (lf 16040902862) (lf 12885426187)) (node (node (lf 53330676293661) (lf 1130514567479771162) (lf 53330676293661) (lf 53330676293661)) (lf 112713566560397) (lf 2056379) (lf 16643981336)) (node (node (lf 1417261) (lf 1130534361910591562) (lf 1417261) (lf 1417261)) (lf 16644833497) (lf 3277089) (lf 1035930175722176564))))) (node (node (node (node (node (lf 155659) (lf 12885426228) (lf 155659) (lf 155659)) (node (lf 1351104630041640972) (lf 138004682965102) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12765696389844703002698) (lf 3457321)) (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (node (lf 9224227823600260169882) (lf 8191291198819703324692) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13134604255219358924836) (lf 3490145)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 936856486981271620) (lf 918844288368394372) (lf 918844288368394372)) (lf 24696914000) (lf 123151745466379)) (node (node (lf 123705863954589) (lf 138000521756704) (lf 123705863954589) (lf 123705863954589)) (lf 8707854107422429315212) (lf 2056381) (lf 864776894657495068))) (node (node (node (lf 873787397950750852) (lf 119852807929908) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 4228243495) (lf 7674512144379207122956) (lf 4228243495) (lf 4228243495)) (lf 14832738461) (lf 3162431)) (node (node (lf 1187857) (lf 13422641224) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 909828289865531414) (lf 1581121) (lf 1581121)) (lf 131407143526567) (lf 3457393)) (node (node (lf 8043618171440365453450) (lf 1130484879725854732) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 57729259987013) (lf 2007267) (lf 85769020735512)) (node (node (lf 12013838499) (lf 138000521805862) (lf 12013838499) (lf 12013838499)) (lf 13893198023) (lf 3162371) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 16643981364) (lf 13221798021) (lf 13221798021)) (node (lf 1387172460461703204) (lf 8191120057635816423436) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 193520556818512) (lf 3211591)) (node (node (lf 1812111379) (lf 123151745466452) (lf 1812111379) (lf 1812111379)) (node (lf 9445602264933595480224) (lf 101166882258980) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 860261) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 96766956363796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 15638012101) (lf 958517) (lf 105558753935384)) (node (node (lf 125905692565667) (lf 1130525563669954602) (lf 125905692565667) (lf 125905692565667)) (lf 123709085556937) (lf 3162383) (lf 837764092583641132))) (node (node (node (lf 1269899) (lf 119859250413626) (lf 1269899) (lf 1269899)) (node (lf 1107989974287171734) (lf 792727002838024212) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 9445746397715736690848) (lf 3391829)) (node (node (lf 83417800140907063963435012) (lf 1026943867054456918) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1613893) (lf 1044931881982558250) (lf 1613893) (lf 1613893)) (lf 13355992207350703931434) (lf 1116987273641295879)) (node (node (lf 12819112095) (lf 1130525562327777302) (lf 12819112095) (lf 12819112095)) (lf 981897982089117834) (lf 141303956185273) (lf 688152)) (node (node (lf 58827831877675) (lf 1130512370872401982) (lf 58827831877675) (lf 58827831877675)) (lf 14698569923) (lf 3162395) (lf 1116987273641639980)))) (node (node (node (node (lf 548899) (lf 109958276907060) (lf 548899) (lf 548899)) (node (lf 130303739125901) (lf 5534689831825006821388) (lf 130303739125901) (lf 130303739125901)) (lf 121510733439131) (lf 3457325)) (node (node (lf 7527046286980976582794) (lf 126456722931776) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953559213) (lf 792718206879088662) (lf 12953559213) (lf 12953559213)) (lf 9003074085041039229124) (lf 3424613)) (node (node (lf 85232590831888008332066826) (lf 126458870415456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98530627489893313900199942) (lf 127557845844072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974947) (lf 15033524320)) (node (node (lf 864779649745649808) (lf 1103509462792863776) (lf 864779649745649808) (lf 864779649745649808)) (lf 5436465223) (lf 2105533) (lf 1116978477548339228))) (node (node (node (lf 4630618117) (lf 119853881704500) (lf 4630618117) (lf 4630618117)) (node (lf 105564995944592) (lf 8781316788803793485836) (lf 105564995944592) (lf 105564995944592)) (lf 105784551419033653416149022) (lf 3350935)) (node (node (lf 1187981) (lf 1117004865827668044) (lf 1187981) (lf 1187981)) (node (lf 21475368992) (lf 828753601236353050) (lf 21475368992) (lf 21475368992)) (lf 9076870068535266394310) (lf 3359091)) (node (node (lf 18143888236557) (lf 1130496974353940492) (lf 18143888236557) (lf 18143888236557)) (lf 114912455614661) (lf 2023635) (lf 94563637493784)) (node (node (lf 15235080355) (lf 1130512369261789222) (lf 15235080355) (lf 15235080355)) (lf 16040714439) (lf 3227907) (lf 1026906483659014172))) (node (node (node (lf 1179780) (lf 900822187169611834) (lf 1179780) (lf 1179780)) (node (lf 12819308723) (lf 8191264172823892541452) (lf 12819308723) (lf 12819308723)) (lf 123710025179345) (lf 3342663)) (node (node (lf 12013707411) (lf 1008926169741606996) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 1044936279626416164) (lf 5033730115) (lf 5033730115)) (lf 991337) (lf 3539325)) (node (node (lf 1302559) (lf 1103489670777962516) (lf 1302559) (lf 1302559)) (lf 15638143177) (lf 8121147479) (lf 109956800512024)) (node (node (lf 125355399856260) (lf 138001998282822) (lf 125355399856260) (lf 125355399856260)) (lf 1008921229322191048) (lf 3178773) (lf 11543150636))) (node (node (node (lf 42333143965709) (lf 1035930175990972474) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 1044931880506163220) (lf 1531963) (lf 1531963)) (lf 7181492323) (lf 3539285)) (node (node (lf 10470203524) (lf 1117018059967332438) (lf 10470203524) (lf 10470203524)) (node (lf 55531042054213) (lf 14497022128) (lf 55531042054213) (lf 55531042054213)) (lf 130307430383788) (lf 425995)) (node (node (lf 14966579355) (lf 1130493676758532122) (lf 14966579355) (lf 14966579355)) (lf 42336231399437) (lf 9445854497302812360888) (lf 14630469656)) (node (node (lf 90068884478223274941366282) (lf 1130534361105285182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1531287650685304900) (lf 3326235) (lf 123156845821996)))) (node (node (node (node (lf 1335429) (lf 981896874993221684) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 6124985642184786214924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9224371956933029675162) (lf 3424565)) (node (node (lf 81605370723245044590002182) (lf 112163608428616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11732417495893935505438) (lf 7305631311597431685142) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 9003074085041038983332) (lf 3359083)) (node (node (lf 102815008792731) (lf 9150621013826612281444) (lf 102815008792731) (lf 102815008792731)) (lf 127007083520195) (lf 1007699) (lf 16643981323)) (node (node (lf 1008911880453079184) (lf 1130507971080994852) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 7449731147) (lf 1941725) (lf 8043618171436002656284))) (node (node (node (lf 1155205) (lf 123152416636980) (lf 1155205) (lf 1155205)) (node (lf 3959857203) (lf 6125012663782550487052) (lf 3959857203) (lf 3959857203)) (lf 123160269373646) (lf 3506497)) (node (node (lf 1319057) (lf 9150566957436944203852) (lf 1319057) (lf 1319057)) (node (lf 141300197744801) (lf 828752502127362080) (lf 141300197744801) (lf 141300197744801)) (lf 9076870068535266164902) (lf 3449251)) (node (node (lf 1279039888305635348) (lf 1130525561656688652) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 14027399367) (lf 2056371) (lf 123151745187864)) (node (node (lf 1351717) (lf 1130534359494672422) (lf 1351717) (lf 1351717)) (lf 53331750395977) (lf 3449251) (lf 8486484144393913319452))) (node (node (node (lf 1638544) (lf 918836585679126586) (lf 1638544) (lf 1638544)) (node (lf 12416508055) (lf 7674521155976508391444) (lf 12416508055) (lf 12416508055)) (lf 123709890896033) (lf 3342667)) (node (node (lf 12013756563) (lf 1117018059967332436) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 882806693175001126) (lf 13624713411) (lf 13624713411)) (lf 136904835915977) (lf 85765396856843)) (node (node (lf 6375612447) (lf 118757188919316) (lf 6375612447) (lf 6375612447)) (lf 58829979607107) (lf 2023655) (lf 112155823800344)) (node (node (lf 15503515811) (lf 16846094512) (lf 15503515811) (lf 15503515811)) (lf 1008921229322158224) (lf 3211543) (lf 9150422824656682041388))) (node (node (node (lf 81000833945388945089052676) (lf 109964048269376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105016045559963) (lf 936849887495585812) (lf 105016045559963) (lf 105016045559963)) (lf 15504007363) (lf 3490139)) (node (node (lf 10256777027746147745798) (lf 16643981398) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97926681079912863791333380) (lf 118760544796742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958118) (lf 12482723851)) (node (node (lf 1318945) (lf 1130507970409906202) (lf 1318945) (lf 1318945)) (lf 1495237412451287052) (lf 1007707) (lf 15301640216)) (node (node (lf 102266125508746) (lf 1130534361642156102) (lf 102266125508746) (lf 102266125508746)) (lf 52232641372183) (lf 3178785) (lf 11543593004)))) (node (node (node (node (lf 1597579) (lf 5772050484) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 7010429357724455305228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832853197) (lf 3359035)) (node (node (lf 1302667) (lf 1026930672914841672) (lf 1302667) (lf 1302667)) (node (lf 106115691405471) (lf 891809493309505558) (lf 106115691405471) (lf 106115691405471)) (lf 65428391780423) (lf 3539307)) (node (node (lf 120409073868947) (lf 15435907174) (lf 120409073868947) (lf 120409073868947)) (lf 126457663258823) (lf 679987) (lf 837755296490422296)) (node (node (lf 3422855203) (lf 134704671260708) (lf 3422855203) (lf 3422855203)) (lf 14027448523) (lf 17249018081) (lf 864776895999770652))) (node (node (node (lf 10000375941) (lf 15301640244) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 828753600296828940) (lf 1466531) (lf 1466531)) (lf 123160269275294) (lf 3195205)) (node (node (lf 14027071633) (lf 125358016593996) (lf 14027071633) (lf 14027071633)) (node (lf 141300197695665) (lf 891813892027105312) (lf 141300197695665) (lf 141300197695665)) (lf 7047274569) (lf 3187075)) (node (node (lf 103914654638235) (lf 720657312494387220) (lf 103914654638235) (lf 103914654638235)) (lf 119311039013061) (lf 9224480056518695862450) (lf 102260219002904)) (node (node (lf 6778363941) (lf 1130512369530224682) (lf 6778363941) (lf 6778363941)) (lf 101553310987325458780586000) (lf 3195149) (lf 1035913683316555804))) (node (node (node (lf 221195) (lf 1116994970223018042) (lf 221195) (lf 221195)) (node (lf 855785096216887446) (lf 972865490374623252) (lf 855785096216887446) (lf 855785096216887446)) (lf 9445746397716005191888) (lf 3178833)) (node (node (lf 46731190542357) (lf 868436) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161600707) (lf 118759605190694) (lf 14161600707) (lf 14161600707)) (lf 136355080077512) (lf 837764092583575559)) (node (node (lf 6375596055) (lf 1130534358286712852) (lf 6375596055) (lf 6375596055)) (lf 120410282221763) (lf 206716307161204) (lf 123151745450008)) (node (node (lf 19865075748) (lf 122058139721822) (lf 19865075748) (lf 19865075748)) (lf 6107603027) (lf 3326231) (lf 1026915279752036396))) (node (node (node (lf 112710479126669) (lf 12885590080) (lf 112710479126669) (lf 112710479126669)) (node (lf 9224227824150620029098) (lf 1071957876316946452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13134604255219359170628) (lf 3318163)) (node (node (lf 18143619768341) (lf 1035947768177016922) (lf 18143619768341) (lf 18143619768341)) (node (lf 112713432342661) (lf 1044949474571255888) (lf 112713432342661) (lf 112713432342661)) (lf 7449944145) (lf 13422362635)) (node (node (lf 35736342700049) (lf 1130517866014703642) (lf 35736342700049) (lf 35736342700049)) (lf 121509793849485) (lf 25502367860) (lf 774704901304713244)) (node (node (lf 24741897609229) (lf 1130525566220091472) (lf 24741897609229) (lf 24741897609229)) (lf 16644776136) (lf 3227943) (lf 1116994970222805044))))) (node (node (node (node (node (lf 286731) (lf 918844280247222324) (lf 286731) (lf 286731)) (node (lf 164929764360204) (lf 1130534363252768862) (lf 164929764360204) (lf 164929764360204)) (lf 12765696389844703002650) (lf 3195179)) (node (node (lf 6346382602072256233604) (lf 8486529200181396406336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953559227) (lf 8560226080294565445652) (lf 12953559227) (lf 12953559227)) (lf 125909316706469) (lf 3514795)) (node (node (lf 50031738724379) (lf 1026943867457142880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026932878649892996) (lf 1044942878038360132) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 958563) (lf 704523)) (node (node (lf 106113677893777) (lf 1130507970812559392) (lf 106113677893777) (lf 106113677893777)) (lf 8707854109071898083468) (lf 2105589) (lf 85767544537116))) (node (node (node (lf 1089541) (lf 123151745466420) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 972858892767887372) (lf 7449468967) (lf 7449468967)) (lf 1008927827197264028) (lf 3244351)) (node (node (lf 2214731789) (lf 136352864600136) (lf 2214731789) (lf 2214731789)) (node (lf 21475369022) (lf 999900282413105174) (lf 21475369022) (lf 21475369022)) (lf 127008828350631) (lf 3482023)) (node (node (lf 8043618172539877081226) (lf 1130488178260787212) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 57729796874311) (lf 2007219) (lf 1116978477548142616)) (node (node (lf 15235063971) (lf 101166210785318) (lf 15235063971) (lf 15235063971)) (lf 14966972619) (lf 3187075) (lf 918820091528314908))) (node (node (node (lf 188423) (lf 8486367067296275890234) (lf 188423) (lf 188423)) (node (lf 1387172460461703188) (lf 1044931879969292300) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 193520556818464) (lf 3227975)) (node (node (lf 1812127763) (lf 125351037157460) (lf 1812127763) (lf 1812127763)) (node (lf 9445602263833815416992) (lf 936845490522816548) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 66527500738633) (lf 3441021)) (node (node (lf 8117414157133615939724) (lf 134702523645972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 128107668971721) (lf 2040053) (lf 1026926274868150296)) (node (node (lf 125905692565637) (lf 1130534359763107882) (lf 125905692565637) (lf 125905692565637)) (lf 114912724066449) (lf 3211535) (lf 94563637559340))) (node (node (node (lf 1400971) (lf 1008908578226700346) (lf 1400971) (lf 1400971)) (node (lf 1107989973884518550) (lf 101166882127892) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 9445746396616225063072) (lf 3424597)) (node (node (lf 83418980732527781374738436) (lf 123152416637014) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734143692867) (lf 1044936280029069354) (lf 46734143692867) (lf 46734143692867)) (lf 15906676941) (lf 11543085067)) (node (node (lf 14966595743) (lf 1103509462121775126) (lf 14966595743) (lf 14966595743)) (lf 1679437) (lf 141303956054201) (lf 123151745466392)) (node (node (lf 58827831894059) (lf 1130514569895690302) (lf 58827831894059) (lf 58827831894059)) (lf 14698569875) (lf 3195163) (lf 11543429164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 5682263784414951669772) (lf 97318390243469) (lf 97318390243469)) (lf 122610245066907) (lf 3522861)) (node (node (lf 7527046286980775231620) (lf 12885770304) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953559197) (lf 828747003898052630) (lf 12953559197) (lf 12953559197)) (lf 9003074085041039229092) (lf 3457381)) (node (node (lf 85232590957989897477251082) (lf 15033253984) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98531217785703672605851654) (lf 1071984267011932264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974931) (lf 15301640203)) (node (node (lf 1008894837821505680) (lf 1130534359092019232) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6376005711) (lf 2007277) (lf 10469408796))) (node (node (node (lf 2483200005) (lf 1117012562409111604) (lf 2483200005) (lf 2483200005)) (node (lf 12886352044) (lf 5903633720499123699724) (lf 12886352044) (lf 12886352044)) (lf 12913153249393756454942) (lf 3408193)) (node (node (lf 10805715085) (lf 13690896460) (lf 10805715085) (lf 10805715085)) (node (lf 106115691389105) (lf 7674611231267590848538) (lf 106115691389105) (lf 106115691389105)) (lf 9076870068535266394278) (lf 3252619)) (node (node (lf 15944730714125) (lf 138000521592844) (lf 15944730714125) (lf 15944730714125)) (lf 119310502125765) (lf 2023603) (lf 1026915279751708696)) (node (node (lf 12013887651) (lf 1130514568285077542) (lf 12013887651) (lf 12013887651)) (lf 16040845519) (lf 3252619) (lf 85769021194268))) (node (node (node (lf 13422952580) (lf 109963645616186) (lf 13422952580) (lf 13422952580)) (node (lf 12416606375) (lf 8560226075896518934540) (lf 12416606375) (lf 12416606375)) (lf 123710025179297) (lf 3408201)) (node (node (lf 14161191059) (lf 14630469716) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 828755801064947750) (lf 5033746499) (lf 5033746499)) (lf 860233) (lf 3383707)) (node (node (lf 2214846491) (lf 1103496267847827476) (lf 2214846491) (lf 2214846491)) (lf 8560262142083443769540) (lf 7986798679) (lf 1008916274136809496)) (node (node (lf 125355869642884) (lf 138002266718282) (lf 125355869642884) (lf 125355869642884)) (lf 8265082710607389065360) (lf 3195157) (lf 8043618180232095678508))) (node (node (node (lf 42333143932933) (lf 126456320278586) (lf 42333143932933) (lf 42333143932933)) (node (lf 34638576050203) (lf 882806691967041556) (lf 34638576050203) (lf 34638576050203)) (lf 15504023779) (lf 3359067)) (node (node (lf 1237015) (lf 15301640278) (lf 1237015) (lf 1237015)) (node (lf 46734143692805) (lf 122058140155998) (lf 46734143692805) (lf 46734143692805)) (lf 1957999) (lf 864793387331960843)) (node (node (lf 12819095703) (lf 1130494776270176282) (lf 12819095703) (lf 12819095703)) (lf 44535388872717) (lf 9445854497302812229816) (lf 1026943867054456856)) (node (node (lf 90068884532267569981440010) (lf 1130514570432561222) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1531287650685304852) (lf 3440925) (lf 9150611975841031946284)))) (node (node (node (node (lf 1597573) (lf 1026932871938015284) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 6272559594774731063308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9224371956933029609626) (lf 3473717)) (node (node (lf 1187979) (lf 1026930672914825288) (lf 1187979) (lf 1187979)) (node (lf 11732417495893935505438) (lf 828752501456273430) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1892455) (lf 3441003)) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (lf 127007486189767) (lf 1007667) (lf 16644137080)) (node (node (lf 1008911880453062800) (lf 1103489671851704356) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 6375989319) (lf 1941693) (lf 837755299711893532))) (node (node (node (lf 1220741) (lf 1117015860944044084) (lf 1220741) (lf 1220741)) (node (lf 3557187619) (lf 6272586616372495335436) (lf 3557187619) (lf 3557187619)) (lf 1008928926708908190) (lf 3522881)) (node (node (lf 1450129) (lf 119860458373196) (lf 1450129) (lf 1450129)) (node (lf 106115557171377) (lf 828753601639006240) (lf 106115557171377) (lf 106115557171377)) (lf 9076870067985174806694) (lf 3473785)) (node (node (lf 1279039888305635340) (lf 1044912087619141644) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 128107668906183) (lf 1859795) (lf 125351036878872)) (node (node (lf 29140078338083) (lf 138000521838634) (lf 29140078338083) (lf 29140078338083)) (lf 5436448841) (lf 3482023) (lf 981870487788011548))) (node (node (node (lf 13422952580) (lf 112162668904506) (lf 13422952580) (lf 13422952580)) (node (lf 16577405079) (lf 792721505279803412) (lf 16577405079) (lf 16577405079)) (lf 123709622460577) (lf 3375437)) (node (node (lf 14161240211) (lf 15301640276) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 891813892429758502) (lf 14161584323) (lf 14161584323)) (lf 136904835899593) (lf 864776894657298443)) (node (node (lf 4228112411) (lf 1130525562193559572) (lf 4228112411) (lf 4228112411)) (lf 99739700883462732043010058) (lf 2039929) (lf 1008918473160097816)) (node (node (lf 15436406946) (lf 138003608895582) (lf 15436406946) (lf 15436406946)) (lf 1008921229187940496) (lf 3227927) (lf 109962706092076))) (node (node (node (lf 81000834017446539126980612) (lf 8486421113790339317824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015911276699) (lf 118759605043220) (lf 105015911276699) (lf 105015911276699)) (lf 15504007331) (lf 3539291)) (node (node (lf 10256777031044682629126) (lf 1008926170412744794) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907571876035) (lf 1044943977013116998) (lf 125907571876035) (lf 125907571876035)) (lf 1958094) (lf 105558753935371)) (node (node (lf 35736342732825) (lf 1130511268944838682) (lf 35736342732825) (lf 35736342732825)) (lf 114912724082885) (lf 1007675) (lf 15435874328)) (node (node (lf 837764100167843978) (lf 1130517869235929162) (lf 837764100167843978) (lf 837764100167843978)) (lf 136904298930377) (lf 3211553) (lf 136350985551916)))) (node (node (node (node (lf 1335443) (lf 125351037141044) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 7231790286609372577804) (lf 3154468903) (lf 3154468903)) (lf 14832853149) (lf 3440955)) (node (node (lf 1695883) (lf 13422477384) (lf 1695883) (lf 1695883)) (node (lf 12953575583) (lf 1044931880640380950) (lf 12953575583) (lf 12953575583)) (lf 61029808136231) (lf 3285391)) (node (node (lf 6862900449933387776138) (lf 136354877866086) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 126457663250626) (lf 111830139851395718072385586) (lf 864776894657298456)) (node (node (lf 2886000675) (lf 1103509463061299236) (lf 2886000675) (lf 2886000675)) (lf 14027448519) (lf 17249018049) (lf 8412580074508629049372))) (node (node (node (lf 13221601413) (lf 15435874356) (lf 13221601413) (lf 13221601413)) (node (lf 1466515) (lf 828755799320117260) (lf 1466515) (lf 1466515)) (lf 122610177917086) (lf 3227973)) (node (node (lf 14027202705) (lf 1117004865827848268) (lf 14027202705) (lf 14027202705)) (node (lf 141300197630113) (lf 1044936279357980704) (lf 141300197630113) (lf 141300197630113)) (lf 860263) (lf 3219847)) (node (node (lf 121506840682651) (lf 1130491477332590612) (lf 121506840682651) (lf 121506840682651)) (lf 14027399365) (lf 991349) (lf 1008908577555300376)) (node (node (lf 6778429477) (lf 1130514568553513002) (lf 6778429477) (lf 6778429477)) (lf 114912858317001) (lf 3244301) (lf 126454307012636))) (node (node (node (lf 352267) (lf 1008908577555529786) (lf 352267) (lf 352267)) (node (lf 1107989974287270054) (lf 792723704303091732) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 8302034753247350751392) (lf 3244369)) (node (node (lf 46732801155093) (lf 16643981396) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235342531) (lf 999900283486847014) (lf 15235342531) (lf 15235342531)) (lf 61030076604459) (lf 837764092583575563)) (node (node (lf 6375858207) (lf 1130496975025029142) (lf 6375858207) (lf 6375858207)) (lf 927853687049044106) (lf 206716307144808) (lf 125351037141016)) (node (node (lf 1400875) (lf 134705745166440) (lf 1400875) (lf 1400875)) (lf 6107619411) (lf 3408153) (lf 1116987273641623596))) (node (node (node (lf 95118293049477) (lf 12885606464) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227824150620029082) (lf 7674737328758622568468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13134604255219359170596) (lf 3375457)) (node (node (lf 1261025489527685140) (lf 126458467762266) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125907571875973) (lf 122060287639646) (lf 125907571875973) (lf 125907571875973)) (lf 24696963176) (lf 13690830855)) (node (node (lf 53330676293657) (lf 1130525562596212762) (lf 53330676293657) (lf 53330676293657)) (lf 8707854109071898132676) (lf 2105595) (lf 774704903452196892)) (node (node (lf 1351104630041640972) (lf 1130534362313244752) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1794139) (lf 3260711) (lf 12482723892))))))
set_option maxRecDepth 524288 in
private def p18726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fa61108be8974f172c34f8629053127d65d389f5072227ea600c9eb02e225822e2c5c501292ffe5ff8227045226aa5ffc9b5044a27b2505ca0b13f12ff62bc89bf080223fa5fdc17104cd2fe60b38173130d0a56137829497ef028427b4bc5813a15ec0cc819f17891c162c1857f00be016c0308983125a26fc5db860107ea118c4e084430e092fd611089ca89f712ac27d4b7f87362dfa5cbc00f012a2e5c2d44bf381f605bc12f4bf181922fba5eec1a317b92fbe0b880fa97db03245f3463f8d5e18fa5f5c1a304312fa6137829897cf058c07d464d8c5a19325f2c0630af6082c0fa4be38c5619f42f54bad975a02525f0c5c701292e6613780951732042a5efc9b704de272a2d3c0670b4d2f762bd8067041207da5edc26f03d52f661ef842b080d2f5e5b980cb02952f562c285810af607e410d46c38d8a1b0c2be4bd3813208ca392c72512e524ee01b8b388e4b1c9449d8bd1806e2d62330c6610c5a170a3d7c04101d51d8605d82328e4b210c06c87250b0a160c0a48ba917211c9639280db01be1eba392c76101c21c92107c20f0461156e2ad8bcf8afa1ac436286c2979b185c302c6a70c092f2e0098035029604925e4c69f0b952e8604c89c88b7316e433543d787ae111a359c6b50d65278e4f18ba08ccb1b143324bc78a8a08d41234bc583f226e25e1c23504892f06032857b03e916ae0b085aa839f05a40e74bbf874613da5dec97109be25ea5ddc3af09ed24fe1d180a29253032c2ff4925925224fc492812b124d24fe098812d127524a649f896b025e24a25dcc04d013613da5abc03916ad2ede2bc89bf16aa26f25dac6af0bf9175e02380950bae03da30ec6cf0c392c8621f89c48d5b26bc24f89ee8b7b1afc2de451f8a3e15f459086ac93e327c45c689fc971f11fc28f8b8f0d112ece35f86069763062c1634b8d87562e325d7c14f025a025403a8bad8b8a1af42dd4bab809e2ea62c28583006a00dc0a44601873a18025d3c395073227ba5d2c5c901292e8e3578646935b012402589ac8c03018c2bc860097370b3c1fa8312971b15e421f4b85803e07e25b4c579072a0e644e78b551399073e03281ce94172d544f949c9806e01324d0c39d0145175e2eb86af0b9125a602e805f12e1174e35e85d28bd31a7c2f445af84a627222d3c57b035207e2116cb69045a26842d38b9b136a0764505803500a20d34502422d8b4e08b410789d88b5704ec5c945a78b4e02745c645a7927208b45d089e3131e029c02d85850b0616042d389c704362e340b9816f02d6281c4b48981028e04b42d580fd174516ae063804716fe2e142d7809501e217542d585e70216079c3e04b8d845a2e842bd8b8c974725740208b58971b2e3415145e58d7e179a2d3c939045a2e844f1898f014e2e1402d81fb0af615e410481f91342007c011802b0bfe260409680730b76169c2f28ba3054602840b9816f06ca281c4b489fb018e10040864ba3845a2e345d0c5850b022e762bd8219043a019c5ce4b9f843a2e760d181f8973708b42bd8099054608ac4ec46438d7a190a5ccc5e7172f1afc2e349e382ca15ec15982a2845b08b44f14b958bea06022d7c0c7008e16ba5c9c57b0af2048e032812297032e040968063127108b62bd89d9055e0a8c04c822c8b5f17142e385c90b4e16ac2d785f50bce175c0c0810d085603ca5c8c0ad009917fe0b58b728bb3176434f85fe8b9f1afc2e74b8f8d9e1ab25c6c2af13c52e2e03381f48c030de41b045b38b6618025c4c03500992e0e0588230839f15ec2bc8b828397072c00a81ce970f0d0c0294b85829a15ec2bc814f02a226044b48065170703440934b81825204ac096895d127200f40434b7f8af20e5c1c98b7d93ea2d544fd4b7b8342075a352c4ff0b6f16dc3524b798b0214c429180390076124a2dac6b30b6a1a8c27f4b7780762cba360c6c10af92dd605b823096e715ec2bc8b7180ca049a5b4c25313c51ae65b4861c835b06ac0d6853c8b7316e435c4b6f80fa0e1a09ac1070269184e362861296db150c1ed83ee96d7154c2a3859f04d215ba0d3c1a700492da63678610968b091c30ac57d168a18522aec53f0ab9199e35a86668cc7198c337c6cf0cdd2d9e2bd827f050209040f94b658bde2d8e35a861496c3109403e8189028d2ca6298852516511a0e147859a87af1acc35a8682879b0f3404d83d696bf150c1ed83ec96bb004c0108304834b06940d18b5296b72d4c03381a303e52d6605b804c96af0d340294b5580d20e9416d8364850715ec144828296a715ec14146258d7a18925a8c09b0142063a5a7c649169b1a7c2ec4b4b813e00925a4c541090a2d1e2be868d168b1ad436341a7834a069c29e4b43874a0c625a0c0bd0692013a59fc0b502c6063259ec3af014510de0b38436967702d40b1818e967302d40264b37816a0d0c027419788420e1a0c8c1970132064259ac3a107a92cce05b805088b702ec22ac2bb046510e622d84550b3510d621c80a1086911460b38451074210ea598c39f066a0c6a597c0b9067e013a596c57d054e1b0c362862e96571094148859a96530a3c593c4250b352c962028b238afa19bc590c6cf0d811a2e362868a963f15d458ec201163715f430686a70d912c662ba835308152c5e06780d702890f0e1e183cb01452c562ba842b07be10122acc53f0ab1) (ReplayFast.packedGroup 6 0x28427b89ed13ca127c2948531096e16142c1857901de058c6008987080223f426f89b9164a2f9409681470f69057e29480010a6a057c13380a109ee27ec35685290a6212dc2c285830af2058c43788ff04de041c4df87bf17ca051a0afc5290a6a099c00080a109ee02742bd817103d6057c4dd89c483df02fc1cf80a2800315ec000806702bf07e405b8109802a0132027cbad00ed000629885290af60004027811102ae308c4f389ab137227b45c684df096e279447e849f021221b2027c04f12ea2eec0af404f9776308a000c5350a52099c4c1804f08aa044400081ef171a0c2405b897f0af20d544f38987180627b426f8389066a2eac5db87b7025a24c21c4c9eb130e160c2bc857f08c627a422188f686ab2e34184811112d209bc1aa8c07135e2624505804916fe21a45d38335012a2edc053893286ab2e341848b7d18190b464c58b3e83df14a429884b7016e15ec0f789e7135627944f68c21093e137c43681070f7a2ea402641ef84de21bc2bc843f03d709bc2bd83550ca6281a088cbbd0e4900064c1804f08aa0e2404d897f12d215e429885290ae215ec2fe8429171a0e844d684b70002279c49189af13de21944fd826f093e025443085c90d5e0b44323830f021f0c8402a40018a5211542988969009e17f45c684b7135a0e842148389013625fc2bd80011356279408889ed059e127c04a84df0b9223f443686af020e191c3de830f06422eaa000c9ad0712026c2bc857b04de07ac000886309be263c05580950b8e1afc2f386071816043a0f5c9b113e1000613789ad180e0e2404d89b5131e067c05580950b8e1afc2f3860703d607bc0fd83531702042c00080c5175e257449c803d172117f62fe8309073e268c4f389f904de21a24d1c57f0b06118c4d189eb180e281a4d1c579080230a4606898713da110c26f88f68bfb17f44f3826f10dd17f62fe89eb140e09bc26f89b28bfb100460688fd09be27b222ac4550bf9262e5d48b38930703ec4a0c0131671115605d85350a52115412f45fd977e25fc4a0897d12d602ac2fe84f6928313dc5df804f12fe0ebc2fe811110ca194c4c580ab13f921964fb80ab1311194e137840110c904464f480ab130d013e4bf89690af226fc4b889a3016e012432989c7072a04440278983012a250405b89710b0615fc4e289bb167201545d483350672117459d49838af2172c34f867b164226fc4e3839512e210044dd842f08822cec4e183391755013e4df89c7072a268c024897f0af2260c04a804f1283114461789c0809f02dc4df85830afe271420089bb06120e7c61480a9125a00d4027833908ba25024ddc5310a5226f425b8b8517f9260e4e383951346012405b85c90b961abc34f86470cf6260c61282cf170a0c3c190804f002603ea4c1c395080210bc2208940822326fc32989c7072a268c02480b712e225fc4b48983022226ec04a80a7171224b25dbc035166526ee2bc843f0b961a7c33d85c70d7e179c4e38395016e268c4e284011812043460b800b176d04464c189bf138e0e544d1804912fe14c42948111012a02ac4e08c2707420e7c5c289c5096e2ff2088c9c7072a268c02480b70b921abc3238111138a30941d082cf170a27041878321064626ec02bc03b00ad04462e386bf0bce04444dc4653816e194c051801901f5194e4df8bbf13820e2c4d1804912fe25a41d783ad0ca60254617c0a9125a30b601a8b908ca726fc4de82cf12e22714200838b12d2171c35f865306ae0da41b589bb125a00ec5c8497f92fe088410f89aa92ff25fc4dc45fd875a26b41d7838912d202542e485cb0d5e1a7c2fe8629185a305415283ad135a30c414a8c2f12dd30c61d689ad135630be0cf8c1303a530b62e386bf0bce26e44df8971138a044620081109857273c4db84df13b12fd65fa89b6970b271c24f89a292ff08944d1496580ca2e14093415f82b6057c4b281cf12fd23f64d589ed0af214c429484b713ca127c47e46ab8d5618e431b82ac941715e45054b6996d22762614cc27181a27a41cf89e4984f27041cf89bc93fb0ebc1d189fc90cb15e42bd8864984b27141d589bc9847055c0ac89ea984327b44d58c178af214c42948309182d307e35f8652983b019c051436180d20d8260bc4b7093e23fa592c93117ca26e24a0c09b0a6a14a40ca82bb04bd044607d8157013e01742bd801f018203240fc8111021a09bc4a049ff8af20d960348364936327dc4ff84df061214c4294857b182e26c2168c2d11649306e04d8230983308944d249f38af20ebc21f49b39366281c29885290af627cc60bc4b7093e21b24f6c22d13d92e9e1378159174d305604d823290df27ec29885290af612dc356886e90d327dc2c1857f0af6118c4c4844310d1304e24b84f498230ea427b4c0f8af6019c0fc80230af20ea41b2496392c626f44f280c704de04425dbc5cb0d3e19ec2e386bf0ca626f45db8983138a0d5c1b3842f0882110c4e089c306660f3a606c5790af609bc4324c0b931e27b45c0826f03f6044400481ea981315e44c189c5085e05e43b64c0784de30162bd835496fb281c200857916f9300e2bc89e513d62d5420089e69283260c095894092af0264118493592ca255c49a80c7025e042a5decbbd13012fe65fc89eb02ca262a1aac4df10e10036110826f00160034088835503dd)) (q (ReplayFast.packedGroup 6 0x1a5602f822117311a3e22b83cc857f0b6418242b9857e0ae42cd468d817e08ca15bc2b70b351a1e009804c8d0b174c5ca467d85460a2c33e426f85661d82085c26f02ae042a33ec23b16a519ee0b98b3c8ceb0b2c186466b82de24fa2fbc18100ea16f42fb465b86de01d232cc39f0631195630e86c08ca700e402646518936085e165830e8427085c2cb82128c8f0bec2738b29091919062be862b05510b6616c82d70a7914be5d080fa84cb032407d425d84ba14bc132463d80be2f6a31cc4290e0918de1c98b9a81e3054407844e58ae61392271c57309c513862b984e0881315d420444058aea1012240c5410901120e2a0848282170174085407780b601da03cc05b00f107b602f81ec821b0174086430f80960c3a039c05b00e50d660308358861b012c186431380960c4a188c04b0621074e02481d281ef011c07b40f3808e03ca07ac04701e90d5e030835680eb016c03a42498a8a0922123c545048d092e2a2824a87e7150c1f943f18a860fc21f7c54307dd09162a28244881715d420544078aea101a139c57704e509c62bb82708abf14fc2af43ed8a860fb2242c541090911f62a0847c88ff150423f45e18d6a1782316c6b50d19182e362860a8adf1abc2b745d18d5e17422e2c6bd0b8915ae35e856a8c5718e431b461b8c72186a307c6390c1d17ce31c85f28bc718e42f146298d0e1a12306c6870ce91826343866a8c0f1a1c32d45f18d0e17c22fec6a70d3117ee35386588bd71a9c32845e78d4e1a3a2e5c6cf0d29172631686408b8f1a7c33d45b18d3e17ea2b6c6bf0ad916b635f863c8afb1b342be45a98d9615f22d2c6c90af915c6363857c801f16c4007456f8b5a003a2b6c5a9001d15ae2d2800e8a4715145e1451f8aea2f62047c063011d022e031808a891f1524247435f80d20d7a1b1c06906c507e603381f883e7019c0f941f780ce07da13fc57b04fd13ee2a3856a882b15e420a44178af2105a20cc579083102260318088810f018c043408d80c60232246c549091912562a484948923152424844938a92124a22ac5470ad911462a3856e850b15ec14242818af60a0213ec57b04f904860328120823f019408f412580ca0492088c067022110be16d8b4286ab00e4599430980762cda168c4e70b350b0630b81438d4e18320a0c1430b32050214ac4570321063e0b3844f031d07d6227818d82ce10f2093cb510879031e33e862a801b18b432a4001800201942bc857b001a05844a08126801b00040c680c70b0a160c0268b91013200320c6c0cb17422dca078c0c301fa03c20bec21b016208ca088c57b03f1031e01b80650b0a160c2bc857b179500360a58b92800300040888972800300340008309018e272a006c3090a6a14a4006817d05a209820bec0b50b06148c294857f00aa01345d48191031a09ac1fb81670ad60d2c22e400d88a210bc0068355139d00360008309016a15fc2178585058201345bc8035006e005402a83210b02169c0278215054a11441378bf502ae25a40be81d703ea125c12a8bbb052a189c31586290d5e19f434f86470bd6182449a89cf02ae00341c98401061e258a228c0010b4e26dc217c3090002031e2d385850b0202ec02780c7017608c2201c16301450c2608889cb02220c244e7438b834207321aac26f180a2762184c0010222169c4db826f06120d5402685790713026404d843e86ab26dc32989d68613160c2bc85810af600dc01a8ba9007624941c287950f2e0d4c3c841f58af6012c37986dd037a2662088c111000107ae05b8b8882fb0eb427d41118b0a00ac05b85a70b0208c4063cb89043500ae01c8b58800300ac0008972805700ac00089ca812b00e4028402b8002031c0158095022105c6201851e812b019c2bd80b5009e013400a803517aa07da015c001139e00ac29a852917f615fc2c28001058a031c4d2898516d2275c0248094805700044e78001018e05c42bf8585058a30640ab805d0af226944c28b6913b2012404a89d702fa00d4056843f00920e841d589d1139a00ac167849f0b921abc323805106420c3a0bec0670b0a16042bd8b9f03e9025660c815700ba15e420088810eda05fc0be842f012a2f2433d41718002031c088c57b18562f7c43840c78b02161400080c700ce15ec0fa81f90346087400a8b90818f2fdc00089cf0002031c088817104de15e422885850b0215ec4eb8401009e08544c987cf03fa24bc01a8b4113a905c605e898b031e115c4e14111818e0e8c2bc843f0221057e2e580948223000461685850b06051c4db826f0af215ec4c2892f13ae04b42008794818f00044f98c2d0b0616041c189b704de24bc4e885790af60dac428840113ad013e01c8b3880570e2c04a80ab1309000629a85290af6000404e814d018e25d44bd896f00c201241128bf7022226045ee8be503ea07e41ca896d124e07ec00a802b02be013c053896b02c6099a0afc36d06d625dc597897c818f00040af80c7014202642988529009a015400b833b095e0c7a0afcbf70001031e02e8001029a02844d684f713ea2ffc0af89e7135627b44f28bc5059e127c0b88961018e07ac26f89b9164a2f744ca802b001e16a435f85c70c8a02545cd80a717f107ae29489ab014213dc4f689e5093e14c425b85850b0615ec47e886d0802041c4f587bd02ce2e840a241719356) (ReplayFast.packedGroup 6 0x157a620c6b30abd30fe2608ba8987b1ac42af4c3b936e0fba61cc0e104950af626882bc986f21b41f84c3588d62702619cb6304952ae65758ab908862bba618c0e101be1ca2617c3dd0d8a198c1f6471f81c2037c38f467f8cde19fa615c017039930a6290859a984f08ac10e40ed8a8e03b235cc6cd0d72148a612c4f111b1308e0d18492984303845b64c198776229222ec3c507ee117260bc2fb0925303e0228386981b0bf41c34b25964a2db2605c301038e124a604c53f0a862082603c161014509ce28d8272980b0c041c348638ae6218a601c50b0d852ff60bc8746973f0fcc4dbc9b704952e462a089b28e3705fc38d4b7f835207e24d9c57313652d561f7851d048d1b762bb86dc936711ac43149818a9a1b224bdc573108525e625d8b7e8d2b055c34a45f7814e17da31bc58f136505760ae86368cb702a432d4073805201ca31ec2210c7925c620f8bfc8f1705b43c5496f80522e7a497c4251721169e0688b38875712ec497412580ba15e4030897b16aa25e402f89710b4e25bc60789810a6214a41d541238af215ec0928021024602841b2816b0001127e24f808b180300540f94bff8a32102a5fec11b082d2fee08d8bf9882a14ec5a9471180ba017c366449f813607cc011835e8757127c25b871085a70eac16947058e0a1bb25fbc5450aee1692382c7050e252fd60c589f68e0b2fd438286cb0dce13a438747058ae615143824bf58ae615145f2c05b00be2f7e58d820297bb08ec12f49c1837e27025edc69d0c1e080a4bbc01f0026073210fc50512ee157a0cfc19f043d2f665848b0f09be2b9a5eac2f112fd2f3e2a7854d123d2f2e45184f111492f262aa846f09592f1605b823297870d2459446ad815a1ab25dfc1a903e52ef6019832908f60bd23c5c3a7082210ea3c0c78b0efa06fc3c0478b837606f43c54bb7816e2d0a5d7c05500a6026c5d6c01706312eae212814a97532f3c2af497587ba0fb22fbc0290bed11264ba8448974f18a431a4ba182ba0fd40794b9f8262029c03a45f7826217da15ec46f09190ade15e82b69737186c1254b99939a12125cac5eb06552e4e08d823b04fd1376237848e896b137426d846f092511a6234847c896312d429584b0972313ac0428386971f0b3c1ab4b8d8d622e26309824496fb0a2c5be4b878aa609a44f44b8589d2166a5c0c62f05592dfe49785d9939a091207bc1d30bb203da49ac29112692df620f811b02892de606f8b4f136e2f1a5b4c4e909292d4623784b2969f037c5b649b38b2626ca5a1c34d00a92d060fc81f3167f08ec59dc28904fd2ce60b480fa965300d45944b3780762e1a599c0a101360652593c28b164d2cbe171853c843f087c0e94b29815a0142592c6670c612c862fe867292730a1c49c4a0b94162c8439180df0f592c8606d80e10ebd282e39b878b01ba207a503c03700a527f617689fb88d611f24fcc50f0a2226ea4fbc42308c527d60b28c1c845b13d411649f38d42141201ec5970b2a051c0a2803d0115279623789e493e30a442758085043127be17b82ff004918562a2861493db2b3c56c84df15c51a8e31686a293d715444f4c59f08a9279e361851507dd2796269848c93b325d422349d7878a119a4eac60907d900660318019002201944e8c0eb0291273e21283828f7b03643de49cd8bce185a4e1c28f00c601944e146158c2a148a4e5c53f0d91271e235847e9387108c0c581468f7b14fc2d485710c121ef24e0c4c508fd10161a98404937b0d4c27249bb87de26e612389b78c3619b24dac0630032004403280eb028126ce35a821a93631a942d249af8b4a179c23e49ad8022006c0e649ab8b4a16dc28049a587aa0e0a4d1c235168916e62dc83ee9333025c11847bf8f7e15c24cac86d07d9264e29f85590d621a2c361851308fd263e0d481d6931700fc04541af835e06c429e49898a7a06c45a9498781320f4a4c2c0bb02ca028a4bfc46b090525f61b58369143d25de2db86b692eb18a42d440d581aa2dc24b9c045004925b605a805092d711d44b4c5550a79258e1cc8499061d258604d81d7002a01424aec29303be09f213bc2a304ee19f2108c2110162022a4a0cb630c6124e614d823b04f924d62128085029524c626684c5107524be234847e924f11a45c740ed8b3e166a074c0ed002603a2492c5430b4902ce05983d2924711f43168696860f15142d243038606005c18348fd8b4a16dc282486f807e0dec16a830490db18242d448698cca1a2c23e851907d9219608d814890c716942fe84e490c314dc247848d008a0b5c182461f8c3e2d8c5e34851883e046c20a47cf88e600923dfc66707dd1ef635983ef0a1e15723dbc17f08911ed6239847100491e56144859a8f2306240c280a28e4b038409c47058bfa1692379c57d0a16157236ec6c1046a187413946cf8bf619ca366c23504e51b2e030805f0d8d1b265e7855c86e70ee41b9413780ba016c0bd81368d8f11ac27246c587ba102a169c2d3065e0c6235fc03f01111af62de86448c6f011c1fa8637169e03da078c029008e029c03980f10ba616ea039c13100e51ad62a481cc8d5f108c0a546ad806a0222353c16901a2047a232c4eb0709117e232858b08bd01de054802d06de01da34fc03d01d51a661a4805485bf02fc1184257874210f2128c25104ae0b7616f82dd0a79))) (q (q (ReplayFast.packedGroup 6 0x1a0427884df121a080426886308d670b9463c468189ce140427f83b309720e0c247806b036a081a222c4f516050f5e658851107ae30243408819106e21041dc857308891a06359828b0a22046c1eb8c09083e0474214897b10461a044bd89d8904f0a2c64c803d0f7b026c21e46b387ae20d42b98c090d650f5e288811b050e0f5a340c1750f7a05121ebc54507ae20b441344458d861a0408d841f0516112422281750852051c5fc849f082d20b66588511105a0472464c573124120b646f828b023610a420f823b1912005405780d911860ee422286810cca279a413c3d712211c361d3835e8d77308c5a9455d85d22d7a1ebc28b0a22046c65f841f19620474214855d0d760a4c1eb854511ba329443e46bb8516046c140806716cd1576145811b0a8a1c34442890f0ae62cb41498b6687af1514651855d0d76036430d80af0292051401f817507ae2fea08ec11b083e047420b48258ae61b0a288c5111812209c417882d13022092413c23b196214446048823105a16a4304860d19b51bce0828b2319a91ace4c088268a2332c428889050d66151437985a90c120f741f780d918f20b943068ccf020a08ec66c46b38de615142d4860d11a2236c45683531191144664188cf0a8a3244288850f0d9114462a28c910ae21acc5b1899505ca335c288854b11fe11bc5fd4cd79922317a641ccb11906337c66b4bfb8abe2fec1224ce188de124266fccdf11e708ec1ee85750a8a16a463c86090c1a0b941f780d919b2041428f8b1911e5337e11d83dd0aea15142d48c790c12183417283ef01b233640828cde99b30a2c66c4cdf8a3e22ca66bc23b0aea15142d4860d121e0f7414588b906a62c640828b5303be218c286851b0516322400a85450ae21acc2ac8b450972036466b8cc8990722bc46985750a8a23741a98c8299bb05fc1564cd387ba334c1dac2e9076a0fb41b885fb0cd12fee0da8bfa99b70a2c1ee8cd518f20fbc08282e501b2336665f8b5b1912124c00a8cd78b2a02ba66ac6c51036334e1a98842815f05140a480af011533461ec8994999f1b144618353124133361ee8b189847308c0f98ccb802a008c18248f78aea15cc47b4cc9997e2d6c24749698a9211bc4b44c918ae63242663c6bb0c36091428b85110d91331628b8244995311cc2388ca8834b0a2c65f84e7091a123c17c81a51951330e246849508e60722602c42509ce02046024cc1884a139c00b80810602315a65fc53908e6322265ec0eb1201326604e8c98934b018c0348097013e269265dc3db132932e60328caa996f32a464ec01f07d2327265ac24104f932c62738cb519620bec1438939022a045c5df8c850aaa07cc26d81b0996b168c64b4cb380ca006c6444b6f817a2dba658cc970b46139c6118938995f0ee41dd8806905b15d42b9882c995b0e9c21e49018516240413f816502892e0e5c182c4975314fc5d44cab84fe0a04033824099530a2c1208025194f045c64442418482090c0124b458a8a2d12652c573165924060a28149015e0652379c5750ae6240235dc6bb0de5328e28b851118bd315e62b838499431b043378b18993f0b541af4c9d8a9215ec12084730a79321614d823b1909326e0dd824498db12346368494993305cc5b349e589ce279264bc54909ce2c9a64ac293191b154c11d828b1919324e1498175055532462ba8902991f08040a18633054d2e3606c81750289264e5c6899298f315d463c4c658d862e025fdc4b90921047620f8bfb18ca139c08e4c8d84fe09f408a8117177e3212645c55508ee14f225bc5370a5a12da644c1f316a512de0ea84b68ab714fc2ad4b8d8a222e32643c5470af608ec2a9853c9847308c0f94c8581f6099a464cb151191320e2d4860d162a232a640c3df119127564fd89d50d212dbe2128b6e98ff150c3614b47968e27ea63ec0df07dd308e2398c2298f70bc44ca4b278af62c9a63cc3dd132921a6178886898ef037439d4c758a4214942564c7383be1b1a4dcc9b907e531c611d89390536154c1348bbf04bd1f3e24a848f06021f3a637c3b3089127464e6824a823b0a2c20e811d06b6046c5fd84150a6e14ec5ad827f09260dec180814713a227d2636c53916b518c60da848e8bc318c42f0810298d70fe427d49958a862652634c54318d216a24e8c07d13a131a63048b4e98cf26e45a749fd8cda178c08144c7898e27f239ac17b02ee1cd25eac2f10a8616a42b889b30c0e18b41ba81fd17a92fee20f828b17f52cbe1708b2e97372e6c2be4c6598ca300424f828b02362742143c28704760a6c13f4c65803e07ca4fcc6910d26186c3048c65049115764fc855c98cb14741f8411d87ce047420a4c63873a0d7a630c6190c3618242be851507e1317e2a286c892d715ec11d896a85b70b6c1d2835e98bb00ec1a74b4b85c2035c5a583648f2b15ec3ca4c5b873a0f5262cc17b02ee1dba62bc365073a0e1a5fecbfd0f3d12d625a849498ab007c0fc4c4581423112629c1050d993146010801701d5313e17d892e878f0f1c0514c4d8a8e16742cd4c4b8a9a23ba624c2e306c92ffe2bb85451345142630486908a0f2ffc283850909ca2c842054bff8d82218c3378bfe988f2c8c36241b18362068c2474c4583f2008c1b249e585f627925aac16901a204822aec55d0d62184c3328b54988702f41ea4b8d971a) (ReplayFast.packedGroup 6 0xf1a47bc2ed09862752470c3dd0aea1504406860d081618c40e0880e91b716741fb84d509f50f7e2ba83df0aa2140446c43df87fe00f42a3842305160c0408285750a821f84465880d07be183420581bd0c6122066388880919b16741fb89d6853b0a2c08d827f053a2182440cc8d05260a844308c9111ee220245ac42908b921861458cb3007a046c5b080a306b610c44b8485191b631ec45f43c7878e101a1ebc8e107ae22d2276c28b007a108c2bd84ed18992106145827f1926051241ac3dd1901140625d84f112050f261e483c101450e565908b18807b00f42808919072a15cc280803d102b20f46258c5e8a0308ec28046a18ae63282280c5010d420e542a089750fd91a8641c8501872a14fc2808c91187d14061ca853f0a02182e3fa8975108514061ca85010516046c5a981df083e14fc2b985711366199c1a8841912e20f6421488608a030a2c08d8b5303be1f8446e8823038220d21cac3950a0200f448d44e382360a1a1cac5010fee08ec28089210a020e54271854111921b04337857d0c1e0a2c42289050382205446184250c16041431886c48c172d4c0ef88cc89c7140430584e30fed182e29d885089c71404464828b02362d4c0ef8541108a070458e44c78c1618ba1cac50111bd070e5c8846b0a821b042e584e3072a15c431684c70d861a84260883517be210428281c30152196c17886618cc20ef241ac4c1106a08024bac1c1198d0e061728380920715044d848ff8a8230fa47cc14303be0802280cc710a0200f447c89070ae6220c4198545192a2cb247cc50111f2243a40ac573102923e66388501191a0a4c47c48fb8516007c65348f9910a15cc47bc54116590eae31683aa8a0331c428048f3837e1f32466c1c1040120561a98bd488930ee4224463186a215042be860f040e01ac10085a50bce25fc26f82e5102a26aa280c631007a140464888cd020a23bc47d851f0c1a16a4468c545107918c64668541020a1404648863119221b0c360862f0cde0ab40bf876d0a3e1daa318c8810c6221fa466c5010516151c11d8553060123162a086c2916f11ac27142058382081441ac835138d22862bd8989191114062808851883e046c14588510832326465648938ae62652420c573168d20d63078692904f12e40ba86aa8bb317644e346ab8d561412351c6a30a0920561d983808d3f02d40a546319646147a1e3c60d10190efe1df83c686e30d4c1b84451816a0152223c35305e225d46178669020a17f46398b5287af0bc465d43b58856111a180c57b19122d4c00f802307d206ba158c015003e18c20d2c1450d3e051a08ec0df173d03b606f89b8807b00f40d28822807b0ed408d81a505160f5c01e84e712f6231201ec3b5060204741eb841f0af60a2c076859f0236326421e809f01360e9c5b3803d08320ac4296845508a2135c1fc480d8ae616a2340c3b90f6d14462db863287a702f40ca80a107a50ed61da81a510610ed61da868105f6330427385110516135c636848d00ca32a2379c17f18c91a0628881a51046150c64886f30d011aa61d38360876b0ed4288421f8772133410f43b5876a134425c81a50d5220e235dc54313611aa64118c910a861aea1dac1a510460ed42738425134a228417281a518f220c21dac3b5034a20441da81a5102a150c64881a50d8216a433786090476336a1dac1a5107220c44118cd3101a0d4c1ee83b5101d18c607580ae8c530eec44941a587ae31c40d245638c521aa2280c11b083e0a2c4134489807e05220d2c1a50603046c14583d7083e32fc11d8631190d06962448835108206942a283d70ac632442d4860d0d861a841458301020a233445b88ff077213c428045639982139c420848907ae158c17d8cc28ac70a2c11d8cb311420b9466084e7192215142b188cf195223422b1cc790ac5228666084e71141158e46c889b097a158a468c48d190e0b9466848cd8a3e22cc66688ca908312240d28835108121861f78b8d13b120d61eb855108de0a2c2a4857b0476321c4668301022e218441a858908aa32341f4825305ba12ca430c46f190e1544430858918d52336145823b196611bc2738cc1091a0be465b48418a8a210446e88c111e6240a420c28b047632cc2738cc110820bec450cca90919210664886c30d42229448e84bd108112261eb848909a2135c25c81a50ae6151435dc6c30d42141427f83bb1795158e2b986c30d42236427884fe8913158c450828b023632fc1eb84d70476321c35d8c8907ce122400a80eb19b1158e1eb822f0516139c64b856311ba228408d89d3118b32fc11d8c8716b60f6424988a985ca2652450c1a507ae135c25c854519221b0c35088419832141241bc2ff092120b606f8c66904f14ec318c3e71912005465e41a587ae31c414586310a8a0f5c0d288851172243c2b986c30d4220b411d830104fe332408e8293104e05d4320482d8972135c28283b711411a0614583018476154c644802319390696318854507ae243c2b986c30d42069425c84d109fe13c448641a5884a139c1458c6d05f60c044d281a48c63046c47b81050a8a18c42d4860d121e20b43404835857a0bdc1f4482d9172333447c4681919a22a458c83df118918c608d88f70a8a0f5c469890f0d8615f42d486a10c1e183408d8cc1084a139c08280650fda23e465486c506a2)) (q (ReplayFast.packedGroup 6 0x152013c1d501de009c50c41ab813206aa194c34d144d084e1188a188413082411841a9835224ac013c0b703ae0134506899b142225cc5158017004e00e401d8c2f03a6287c5158a250652266c50880b700aa0d3c19c8a21071a0b2c10986450c9216b42e382f506ce2a04386836314520ffc22183f508590d3e5128a2b069e12ac4cb42cd8176100a0e9c699144d03de19a8bdf1661002627e8a24800f0b345b2400582b6011c0028ba50bae2ed400481d2800b001400380f692e70544506815304b628724a0c4fd145518f605b80a288b70b644b9425584aa286a109c30f092e126c50a81ab8212075a08fc1a90342084c512838d009607ec22d8a11015631ac146821b0b1216540a5811f055e286a08fc1a9142e017c0d58199003e287413e82c31282088408f8be10c7a283a635c1a903422f141094c67869601524c1c1631305266e50c845b88b6286a4cbc4fd145925060ad825584aa2832495c255143509c630f82708f8f0a4403d814a8eff0a9c4a08c9a8efb266c4cb836f12551cb633187648e331c64396877f01be1df2396c0db01ba1f1a38cc72d0e320384395437f884a0dfa540cc6715020db45124c6786de0da45114c5f8eb2037c40b49638596258a62ec549071518f65d9863c93b70fec4ed4c31931e2dec10d48f780160c32331cc3118ee1e3a21dc43b11ee028a13ac2750cc5312e05b805491ef027c04e806900ca23da595c1fd14bd26e62758b2a934b139c4d282fb137130fe11d8902985f284c23d8a1e984f106c20c4c23812e00440264bbb977612b23e7c4e70f9d3066273848c981700ac1634b899712146c2404437882210da07ac0c301e920ce63f8b808f9320cc0de87c88fd706fc0dd87ea981306fc5a44bfb8a3609125a4c4850d26186c6628b4897f3062c2304bf58c8618ea589c7b101be1e324c9c55504cd130626089928817102c5894bf383e20a0a4c9c1bf13252fa6274848e8fa30edc28246a38d461212045c023003600541458cb4806b00d404547c58fa206fc3e242d590a20b5400047338a8615143994be389ce125251ac131025628d232cc65917bf005c0284915899a24525edc1bb037a20ea48ac4c5097e24525ebc28f028d172660e89388b8717242e1469981721a620e4c039039a07245eac4e909192f3e05a816303292ef62ce8466973f11bc268848e973300dc0754b8d816a06523d1cb8d110a1d240bc87a2971b2e343dd81770ee12e360bf817b0e512e0e60a84f893fb0b5438646798aa61152171c537082a1064171870c87e727f41f945e5885a04342f28678808b011445a40b386f202ca5b3c59d07ee13ea4d0c16100ca02f44d04033859a00cc0074b6586d22ef25afc0b508cd2d1e1c882cf06192c8e145827e84e308d413845b98b721562590c4ab03ad03ce07e80f28853021421448cd88422332582c5a117e92c0e2758c0a80e7029c0394407883e101a4c0c4e9130121862bd886081e7054407941a78072069a573c0e1178d04d609a8b65178d279e0fc821a93af01ec61349d58076014a4dcc06300d20e1233ec28b00ca019c04e867d1971022e056808a936712542478471060912a6254853c8d5f0a3c0c586ae93570f741f849898aaa12ca4c0c473038a123a067c0cf029106c60d881f892ff05845b8497581961eba4b8c025022e32aa1efcbcf07bd24a60f28200920b2b3452581fd15cd21c62bb857310e105960b286630329240e032806716a523fe2c6814a916b01a445a425784ae105a203c119080d23ee2cd8bd7028d23de21e84168cb700b432d48e182d62dc246dc1470296019443080cb1252010c00088b585aa0092440c36308e20b5424940f3818603ca0f6c4df03d92186011801f0af22dc42ff80a110a327fc000484197e6098a406c5451811042e062810b17c62fa23f3c555079e14f235cc1bb0d711b760dd85228cc7026415143cf847a08fc01243a187420f3a318c16f0545182e04289ce8a9b151436e454b808603aa22ec55308b913b62118c4c819b0334067853c88bb08fc12f444782ca0a8a214c42508c9102e2b48b04880f0f9c20a43df8a9623c2180cb990489081662e804c838708ec47d803d0b42062c1458939053607cc5c1801501d61aba0c2c23b0386061464888fe83870a2c01e818502362d4c0ef830100d6081409484410386150430541c3898215cc0e187e707af15342ad420591ba130441182050fc10f1e2b988dc830b08ec0c2430191f600f4211828b1912052400a80ea830b061427688c90516237c15883d7106a2324461844710a10ac6145811b191200f421182b0830b0c040c2429d8516045464c41859242061414e803d0b4223d446f890507b623dc45383c517ea10a43bd8287108a04141ef8b4e830b248447a88df07b61fdc44888c90a8200f42118185120a203436186090c1a18bc1f780d9108204142058631038221120c2c03d08460a2c08d8b5303be2184219818512e2051c1a8806b17b61b1a1c0c55111b50c0644083810aa60a2c01e842311ba0ffc2a38301020a0f1a1efc663080d0f1e1ee85750b3a15043608c790cde0bb420388b511490e06440855307be0f741ff8547007a108c1458301020a04541c083dd11ee0f1c3eb43818b3a108c1fb83c508ba233427d843f027612e41d3838113a90f1e1ee88f70b3a1504470845d0852) (q (ReplayFast.packedGroup 6 0x301a129c481103e0ba440b41ed9582293c0788a86839b16bc42841c98c1e24a2001c003080500b61b7802d06460b2c10b8bf505e9068602d806114710576144827c821b131445d40f78af214f4069c3e707ca0092001cb7b0006068406984a1094a0722069c0f7063a034a07bc03916f606844b981cc81a72dec00181a1094e0722052c4eb061d000e01c8c5d03420d141988c2316f615544cb89f501ee275c0ae8039009a2dec2aa8345184631740d08997066227d407b80c105b230b4027825901a602941c5848717921efc4be8c1107122a4c5478aa514662a9c086814f000502961a28c23007201345bd80d304b205742aa8c5d0342265c198802b13ea03dc06080a5185a013c1a18253133607b406b8b411556096c5178a51152a2a2c548804b071a04bc34a425b9462096c54e8a8d14a62a6c098844c82bb00e45bd81a113a20d1401c8b7b0662068461189970aaa27d462e80f7018212b429e8c1107ce0d0c01c804d0712125c015833115ea2be40ae8afe93eb14c45dc84ac93af03344e8c46f0399265e11f89968f7f27442c187bf0245266e0d08bc90399096e023804b153909661a18b7700562bea069c039009a026c2aa8c5d0342096c12c82d501ee034c4cd49d185ee01944f780d70fcd266e4b481cc8a5f0324297499793de07324c5c57710e5261e2a280e1173525f601281d707ce25a24b9c4d3179123ce0de88f292e32cac00249638282052c20f88e092c32f340ee494182da0e9c5b9802113fd0c060df84c5060111fe262847e8a0b0ee4282476389a61372396c46f044d198e331872d0f66036c411471d8e3a1ffa39cc0b918cd1c9e3938b1301ba036c41047278ec61c9c0708738927f2aa454b847b15411e4e29c80088bb308d40df85d88e7b1a641c3471d8e7a1e4c06f871c8e7b038406d873c925708941108ace923f0a3c4eb47bf8af61efa0c2c479030919f61c88b8e896f02fc25b45b38b4216ca013c38d004d02ce1ce80b2803b007433e43df8aae0f7a283c5750a0d23fe145897091b70a344f348378a8a331a0abc54318c1042e0ab810a8f7f161446d45018ae6140233ec0110cf91e762098b4a864b0c944b14651807a192e2758b268c1714fc36145ed83ae2dec239848e8bd313544f5412782ce049a2ebc46f1775171e0ea81b28b8731441b243278a860c9a2dcc0dd0b7116ce2118bf88b5b13ac3ca45118a922e1227fc91f09e224821aec41d09ce0d7417c8384896f0e8c1ea44b180e22c6c103419588ee07e205dc0bb032912ae0df89d1138100260048262872b0d4c1ca84e08953150c3df447f837e11fa179c02d05e6170c03a447f8a8a16942be85e70c362fec23f44a381b6037c3ce4301846a0c0224dc2fb17c51206405845b900e0bc4404444d871a1a5221bc0b513e910b60508986869f06fc1a7824a880700e402943998a8a2cb21c7c2f108f90e0e23784d3106d0dae2c5838686af0a440a2434f939a1202155c2ab0a2213fa194c50b17510c9e06e87be835306a4523430f878a065a142c55304bf169c130425583fe0b04122422789d2124a109c3db05e20fb2104c173087901165b780bd008a0e0a0fec4eb007906b6275860a825b14e4295825e821b2a3c0968a32801b0a3c1624003871e02a41b58401021a17b42f4800d0b820d5c001807483532b940fe8aca833f162c47f416b87ea2a1208fc37b1315043e227825481ef068422d4049889a2cd2004c1ad03ad00160048497021e0012004c10f01ee28841138a2b023e285424d8005943203dc5108009145a089c5158c23133628440028311065228940518a2300920e3419383af059e28a418784431746197c1de897d029b00ec026411f81ee28840048a2d184600140eb810f01460e8c08f8212821f02dc50c40f7801228b40b58a188013089c515810f092e12645108009017203da087c34f144a05345108399044e28ac5bb8a1f064a0b2c187864b0b66043c50a80b9044e28ac0cf81d9142e28641048a12821f06a44c78b7b021d06a60a6822709de308c14284b1035200e40d0802508ea0eb62aa84ac835313bc113814d0962043c0d48a18821f089c515834f144a2ddc509814d14420e6450f832505960c3c3228bb30172308c0028a171432066c051839d144608c40fd810e829b05341cf8a25069f089c4a0414d829a286218ec33b0946258418e4329875218f210bc38d0646085a188c0bf127d0a160098b59143109561d38436844f289c5db8a1883db129425441d396762efc14241ab847a12dc645416b875a05360028c230c79043e11181ec81df0ce42174005800a28840778a26809302ac0d54005800a0952013c3230ce900160e98a25071a00145068169141e01740a68027142a01240b18a11015605bc50e8225174a2e8c0878a26800b074c512838d004e2854024814d144e266c50880ab000a0fd4514817302da2874507822500ba2e945d18255021f0c841a683431456194450f400583a628944cd8a1101560e340138a150092053404c8005143a05ac507805d0652089c5d28ba3021e0c42113c027142a028411384f714590ca65138027142a0264194400583a628944cd8a11071a02ac5138027142a026411280050653126c5a18a2a84ab026402a41af835e07e20d5c99b142103be050809906722eb4028402784aa06ac04c80270652) (ReplayFast.packedGroup 6 0x30b40a4408d80e208ec006801d099a034c0e9808d09d222042a484230f2a0a2c27a817d003e284c15083c3036611642298331076106ce038823b001a007426680d303a60a2c0be801f1426045c14182a10aae108c0a3835704160994274826b0bda0d04576417d89d208ec17f89ef0f6a05f40d941d384760ac410a40d3801a13342ab83fd03a50236148842302360b8c141822703e202341c580d283a7136c1358b0c825b09ac14f40578aee15cc42d403f8abe1ac4332850e80332ea428585590d62156c46087b9078d003601f8071051e00342378a0f09a60e0c3b1855517d2165402b803d1716171c00c82f70a920f3c05789ee80af1554269818b0259003615b8a19001a01c4147803f187e24e4143811503e2263c08b8a13044e14ac642400d849a0034038803f099a0afc4ab8c1b03a6172402b83cb1609003603884cd001a087e01e855f0d6214fc601821f13950ade14d8a18853f14dc298879280e313341948070849b0a6c26681d387be21c42ad41b1899a0852038c5b91751015e143811509c610fa01fc557007e01c427484b50456015a038c071099a0afc01f855700e20b7c2d0842303160ff42334071836213a4146807108de089c01f822b0d7e086c2aa84cd0a92332c0fc81110536093414f82b703a50a7e2068426849b0a343ab821599222ea20d8c5d700e3155c03884e9051a26cc26d821b18622fa40d885390a560a6c143838904cd023661389fd082901c601f8215011a13342ab84db00e22ea210ac557127207cc665847310a900fe2a4886708de25ac147803f09d2085410e822700fe0b5a01fc96b0aae219c01f84b5049a00f450c424d8b2a160414785af03160034126829b053e25a458b81a516e2103c1fe85b2807f219c4b58555099a152401f82bf807a1d0201fcb5d051e108c2d7818b001a0694126829b0a9617fc3a7803f057d25ae433846f0a92264c274828d042a0874113803f05af332c18281f905ae25aa50cc4cd0e81264e43385d79326175a2e3c23d0b8d264e2aa823b053624e41438bbf0712264a50bc549091e14c42cd49b389b612d401f89b2942b0a6c0fc45ed8bda123a433c4cd0aae136c433440d847610341434a1385fe0bdc47f4a118a2a2ea238dc71b1085283e2698ce0938f02dc10e49af901e0edc40d48c18a7e1b0c2b988c090d3166410e445f87da21a20bec98f02f90ec622f83b10f2121a645787d11135219e1fe8b0090ab136c24847578b4226ba209c68d082606b2263cb37098d1cf626289c68baf13342eb44c78b32165c616873c843330b40158218840b0fec10241ff898e07fa2b1c4c511a9087e2bb857310ce087c42a45038ac6140a1d5c3ab0ae1021e00a80868a0f0d4c283474b8eae1d2a3a6c74d10d21d421c2cc5b070907d659981f491bb309446e49af8af226ba4b1c4f1122d21ae2bb886a916b160c2bc858100020b5445a474f833e258c162400988de00223a5c74b07721d3a3abc3bb076e1d5a49bcb0b160e0dbc525440d881a14f245ac38706c1220e26889ea8f9f15e420f8510878b0f1462747c18a320fc23dcc2e90c291e7e1a983748f13122c4974735926a1c7e3b084808d3f01545948a070d3d128e38f84a30e891c8e49788b503591c6e2b98ba88bcb1cd438d45ad8e4631645fe888288e310942d64465850a1f3a230c41f08c90a162388460834301740d041118b0a1604088821a80fb09a4142404580fa01120acc1590bc900ce03080328e471e7c391817f0f711c6e38d87888f2f005c041804318ad175e2eb8ba88eab0bb417587548b7314542b983c70f8216e43bc474190e22ea22ebc4cd0aee142c28a85730f2e216c2dc874080e315dc2b985d7126e1e5c0388854941b013c60549f58316108c35780cb17ad02be2ca85810a7a033405749d7983a09f20d9c1f1036510161ee84048d070bc443d41e586a607940388a408a1f1a0c28747d381d20012341c51507d9175e2bb85730fa51376148851088c30be460c42d388461684341412d99c204b419e84dd0b2a1624670846705a6118a096c4dd0b2a1624670846708c20cb42eb40098a5614e429885370a92002406480fb02de04b2169c2d30bad04b623981d7025917b629c85ec93a3100c4ea84948bdb14ac2f6490d885624322f6c5ed04c526be20d859a8f7b02643de425f8542028a0e9c23b17ba097c0e941d583aa26224cdc5731231205e2128816932f1084233497d852225ce0428425028d00362d0818b001922762a089ae8c1f183c0a447c985221f220bec17d04290c9e1ed8326811b02c4046489782ee0ab2434c2f10e9516b62d681849017225c30a889d0ea231a4405486582ea31ba40bc085126a24bc21489a10291143e4ca850f13951fae30a847e839307244e347c989d6021410d41c983921a4a3dfc86918791a9e14682c68c2b15cc4524465851621921c7c38f0a12084a067c1f1084a021406782d705c21192067c28b11fe009413c80ce8c1f25fc0a545af8b420a3c5d844a78aee1852252c3f716d512861458b92861b0e3418644898aa62d9a243c68b0c262fec4e0448185220214275821c889b0a4427484ec8717010c24443898d4e03440b48c84868b2b142b48ac882af055c12385170a3a30da057c0d7015d0c762958490861f2eac2128597070d0b663f587c884b716340a2425980ca))))) (q (q (q (ReplayFast.packedGroup 6 0x6e425d823705c501ce15c8a6301860314113400b8cb616fc2e880a900520bcc00580e6808f0ddc1e8400f82a20ae453180c3008e04c4053802900c209bc13d89a7135203cc14285d5169a11042de85cf12de03941b3836d15aa00ec19f830507420b2456f8073001d0f461ce827b06920f42044c089002e0d7a0f8c3f503e10f7e56e83c584f60ce402a43c18d322b7217dcb29056f0d2456e426f85f62b4415b8ab704de09721b2c4fd15c50bee15b8ab702c603ec00982fa86bb177c08142b784f60adc54c80fd1392298a17dc27b00990bce1b782f2856f169c13d82b9056e2b72168c27b056f1a1c59b8ad5155a298c0958bef15be0b44190834906722b6c23980ab08860adc17ccc2d14790b4613d8054857309ec4e442b786de198432d42b595ba0ce456b428582621a14079427b816e2b42113caad03e3169c54c41c98eba05ec39041c792b625642cd41c5851608ec08d84a116a606f614981df191d06be2a482d0830706f426281c88223167c26b864681d713d458740d58292077c62940cb839608bc56540bd89d22742010c549052202140888021126a25cc06580bd0c9626e404683df11c2218405088b503f211a205ec021126a0a444b980cb022203543e489f1038e02f206ac0eb0afe008449a829112e6032c03280850a92060c2d982f906ba10a4597827b188a03520c1c021126a0a444b980cb00ca044424081af19821ed411382f9004a07c40c141af89020a44010897301d615fc08885490236104c0d740eb8afe008449a829112e6032c03285490a5a14ac58180eb08ca089c2b082fb05f21f9c26d418397a62dc2075c0eb004224d414889730196019404285b305f20d742148183188a2dc20c1c021126a0a444b980cb00ca16cc1428561010a0d740758111022a17242d140eb8a562c0c0108935052225cc06581110f9227c405ec1c50d1a1c8a010c085084a0a442748549017a060c0118021002e0d7439184390af603aa0c1c0bd010a0a44274854903060f0421c89e310a1060e05e8c05078a062402840bd82222ccc05e8425010a0a442a481830b4619444dc808d13fe330401080eb81d6183a0c1c111166602f415b8285030502f60d680bd0cfd060e21289a5056a0444599818306c90ade08884d718861e2438f42b5822216cc38f418382222ccc0c6840682231b7415a8111091610a4497839d056e061c0c180a2856f0444148893512ea25ca0f0c57b188a2dca088c425010a12040888935052225cc0658085084a13a415b82b1081a046c22c4111852213a42a482b90a6614a42988535022221840f0801f0a96052215ac6dd010a109414884e913020a1421386bf0026236c24a8a1711fe0ad415b46dd80d2025c04f89c30cfd1afe1428291084e013c49a80cb12e519fe0d6842905f60f5228ac5150a2e26ea339c1f10309055e2a18156877f13ac1df82d70e4519c61df81ac849309244fc86190906191630487c08b8306ec2534201837608020f0c5490926160429e415f8eb60ee43b840738b820e4c03080a700e6057c0db81e11639190e2a088d088c70ffc21a4159880205621d7c311075e118a2ffc3cb0f9517b60e5899f0baf175c5ed81bf0f95175e5ed87ee8ba705cc60e45c983e233041e4872288ab154422a45c78c261994123851d18f916e6596895d16390b060dd892905821b722d9c1c7038a00922d7c55304d5156e331894886d716241b54559898a16b22abc14b028e032c5cc447d89a22fa21cac7dd0376207a1b8c46b16320e5433886730c5a17ec23e84fd06e1143e26787d08a17139c60b44e38a8a2e6a03bc2170c8a16f403b81bd00590e5e2e9864307ea0e5c47b8ba08993015439c80b517790ff60a583fd0291130661689c700a902e602a80b916bd12d62c6858b033e05240b08b8c88e72b5c1cb8ade88ab134422a44698d1a27c2233c7610439117e14884eb010a109447d445989d2279a213c981004a071c232440f89ae2e1a206c4e908e6071424943fd82c202ea1f6c5530b3a11521efc42509ce23ea168c42505a10ed628f867f07690f2e3ef80e10f050f0e4ca851911390ec65bd8840870b0e141e6438992e2299214dc1bd037e1caa03ec23b053601f41434363965e0d8a069c91501a50ca62c48597058d0bfe176881085fb230c17888de85c715044934195832a2dfc4c440a581720e1a045c1f10115020e04182fd014902062128081181d0ade0428291084a24d415b814685af10940408c0c857f045c5a942b78196152a158cc510a96315a150c5291851032606481a484cb008c615424d8396006210fc5410ae1085617883f083a713040d9c4cd0e3506c63ac875f05d21d420bec7550e9904b61488816808b109402240cf80ce033a069c9fb08d2247201fc14b0196238200cc019098200244cd88148033002441e84c910361efc411400d85e20bac44d4009801211bc006822705ca133400c803e811b0a443e74019801211bc0068227099a15ec11d896907b20b942af86b10cca0fb41e38ba8801b002400c84d3001a155c266822f04d62bc200cc4cd0032034a01fc03f0119034e2af86b10d6e19942db8a1108bd023602b8ba8801301c4006808d0522155c00485a30f9e06c2046c00900e2133410f4009899a1d040388423001a13342a485570516074c04682270a5609ac09680090b4e) (ReplayFast.packedGroup 6 0x240da883681eb01cc3a940f3837e092c1a786450c3103be2a289b081cf06fc39d4047899a185402340e58d1606fc5c440d589ae2334027849a81a31624233819e818f15e40f040c18a560302062c47703a9030e237847c815f165c05740c18a4a0a7a037c5450ae206ec619406d86a6041c09a8271178e054c30b86110c3217f4337861d0be22c6420486cd027214641f083e303ce07a4037806d09c20e6c5cb40ab84be275a052cb2900aa275405240a98376258464d40958ff2234c39f809110bd024e255851308fd0246416851718d102261ed8c3a810f29d42b48a8280f313c44d84073899601960df81dd090e180a028ca7f02d62952025c9b707e101260708156808f0f5c44f403b91e61fc40dd883c80170a6c00540358e4e1f4a019c293167d00c6266855e805f1094148808501aa1f22014c6a517ed009e20184c0801f06fc23f851712f1002e39781bb0e6d001e56e83c5000e2adc4c18ad7000e2adc13d8a9900160fd456f8add031e04a461680e71479002e00582b914c62a64061802715b22b5c16783910096001c55b8061001e2d1c01885d5183e16f433e835907fe00bc56f8401155a00cc094813b147a00a403c856d03f606640f181f3159d00ce0038ab702c20c84090801312d900be56b802715b20b3c1c88a99001e0c4c6098ad7004e2b6416783911532002c00783130062175460f835908da19f42ed80c7168e0c8415c8a630186012c030827b134e26a457189ed09e6127404a8ac3005e15b40ce803302e22ab2019c04b004e2b6403082b914c6030c167802f0ada06640038ab702ce307c33e83ff064209ec0198ad302b600d401d8193089e2b7201dc2b914c600bc2e785bd000e2adc13781290276039451e81b700f100d6152829704da25fc0098050806709e40fc403195320ae4531826f01e9003e15c8a6304de19245a680f48017009c56c800b15b6003c56a836d0069003e0058adb06ce001c55b8add067a1a3a005c02715b20da401d8ad4800f001c007800a800f0ad4190800700e62b52003c02715b20b3c003800f15b6110c055839306d20ef432f803117460c32007cadd069209bc15c8a63004e2b64003815516ee2b540078441006600d617d8a3c80670db42fb400f95ba003c0138ad90572298c003839302aa018413d83cd07aa0d9c1cf8ad7009600d45f085bd12de2f0c51e400f84f6003c15b80310cb22b5a018c007057207c41fa812f15b9003e15b800f15320ae453180310182031459c8aac8063003c54c8ad106aa2b0c049809116ee2b540038155004e2b6415c8a6304de09ec0188acf1256088c0cd8ad315c600cc33584b70b6201940318441146a0602018c00f15322b445bb8ad5004e2b6415c8a6300ce00c4571822915a605bc0f78ad715ba2f0c51e8bb706da2b844b786bd064900c60138ad9000e0e4c15c8a63062212dc0b48441155a04ac0ac400f804e2b645bb8ad5000e003c51e8b290572298c061802715b20e4c1378321066a02a456b400795ba2b7c00380470017002c018404795be001c13d804880170ae45318131001500d60538031965228f2003c34306920f7c1a68ad515b62b5c5708007155a05b4611827b09fa2cf457140079846009c56c8adb01560ae45318031059e0e44025806104f60314095800b147a13f401a8ad115c62b0c33d800715a618ec34a856b159e066410581f2806b09ec1078ad0804f009c51e80d1156e0ae453181310782002a013c02715ae03bc56e402781a22adc01a837915b60d9c15c8a63008e2b5413789a7135203cc556805d018a053c095810f0372009c044806904f6028c0b98ad312562b44105808703e506e615c8a6301a22adc0798aad0256053c062805d004e022401a837915b60df41b3804715aa01a4137827b134e26a449781450516043c051817315a62e2c495410f86460e34165804b015600c42e28ba5172e173431d8ba301ca0bd410b81b9075503ce044802702da104421f4027806a0de456d804715aa0c8c1c680d1156e02ac1b382b914c609bc56f810f02aa110c0c083bd0256197c5568ba303e2009a044c03506f22b6c0238ad506460e340688ab701560d9c15c8a6304de0e9c1ad8adf021e05542218181077a04a4095865d155a0e5c5aa8a98806b034455b826f01e62b6c0558035074e2b7c08781550886060409486ac806b02240688add05721ab401a822708960d5c20886a8844f00d4356808901a20ae43c58357083e0d82044c0d1156e03cc56d80ab04de09ec56f81550886043c0c081290111043e56e810f01de2b5a087c5f5021e09bc0238ad50bf22e8c56f80d1156e2b7415c802703e20e5c097c2d11531043e0238ad506420c8c2178ad681e70f4456e40d185f22b7415c8a6301a22ab409780e78d32002a068c9a115ba034454c810f15be0ae453180c3008e2b54137827b15b6039c56b83a504b1039e191838d01532e841fa85dd0c9a19d2023cadd0572298c0548a3d008e002c0988309156d03460688be6808f011c56e40a981522b744378341067a2b6c57083a906c902a61bd8c9e8017002c01dc03b04f60144039c34315b9002e56d8ad500160c8c073400b95b62b5432d85bf0ba209bc15c8a63005226a400583eb00e6039405480e787be2b5a054c65b0b7e18fc5d185bb06de016c02582cb004e085c17a856b0a9e)) (q (ReplayFast.packedGroup 6 0x1665a2851d0951010608381b2801301042b740038012000c269846f0aaa2d4409684ae8013283c19880410012308c50787630b020bdc2a4846f07061f9c1e7859709a62fa405984cd13ca1554062898913de03dc5df80d7019a02bc1b18c89011e016409286e50fb21fcc3c185ff0fd201b43ea41258e4e06ec530400989a6279423785490aaa27840048125018a262409980b3141e1d8c1c18be905ee165c5df8c2313de0f3c3f380d7019a02bc1f38c8914f6023c1b18059120a0f2a099c46f09a604940018988824b0494096c31709ed049600484d308de15545e48125065a2f5416f8af0824b134c585846f095e279416d833109a62c244f2846f17aa12345838bbf0b120da45ec8455117d002600484ef0b6a157a004c46f0012134c2aa8003095d048e2aa84f70959048617881bf02aa146c28e84830a120852072c47f037e3312068c8890d0621f2067c45b05d60bfa059c4550b122e7a013c56909921664013408b89960cac072864e810306fc090406191c6233c41880910ed900de228808a805b037c2e34007970e0a340038a0d005616841fd8aec800f30b45c3828d010208ac030814d009a005400b8037005a1654275814b00321c9c01a8a7b14c229bc0038931037e318c45d836d14e500b661680810456013401b814d00c22e1c0168699016629dc586893101be031e266856281672e1c39d877b003204b405984cd14f502ce50584cd037e2b32016cc2d010208ac0268037002a0534030808b170e001c059873b0ef6006416b838714161074648847e800f29ec5308a6f000a29d448a81d908f6125c003802d14e22c8427e8a7c816730b4146821b010208ac0268015029a0184059836b142a0b0a059cb87003202cc5668937103206fc45d40b3970e006449880df0ac502061468080811730b41468c4b08060206194821c80c308ac015814d16d10026285800880bf05fc469402f81b200ba02ec5430af9016e304821280b3210c40c878d105e1ff40f287ca80831c4c02084cd00b2310434b40598ae6010429f806100be139428686c880830164020819b00b2033c2f786670dd61bdc61086f880b3016404586db0116033c02c805d00b61b440bb80db010204ca045c0cf00b6017c10181430c660ab40bb80b301161cea059c1bb0e75022e2a2805b00be095428b8be4808301040cd805d00b61b5c05986ea80b30164020805d00c2016c38486d90e061b1433b85f3018d0166376819b0df6033c02c870b026e17bc381866701c22db4383405980b21bd414487150082048c04540cf80821b6202cc0410aee033c36a854500b1033e02e805b0e0606dc31185f1018f1c9437640bf8a8215f2059c7250ded022e20d8705189902062f8863505590106020871480b3195438840418336031c020404381be234a020c043008200f2021c0430082020402e805f00b21b9a040c041012a1b7c02d805f0e861ba40bf81bb03fe0ab2021c0410dc21bbc02e805f0085016635c86ec80871ae4375404180c2010402d80b3033a010c02c8a4c8083010402d80b300be010c522819d00b10106020819d024a010c0ce80b300ba016c51d80598e0e1c2c21587088087067421a4041833a02cc0cf80410522068421280a1022a170c0a44041816606740cf8291034210940fe805d00b6017c0208a3712fa05243cb80cf190e2ccc6244041833e151c32880b300b6017c0208279147e159c52140418116045c059819d033e0a442a3865103fa010449787230102010c068404180b2045c1df81a1084a0ddc1ce812d017e12040208c490f3a321a0d0c02100b210a40d082e5022a19c438986fd0e1e1b2c23584c31245067e0cf819d81660a4420f819d0236051c5998059023606840e4805908c2046c0d0870518a21c340dc41c9883e0a4408d814703fa0d6c0c681b9883e0a4408d814708c2101c20a87af0a7608744c28b3a833b0674010806100be1c3c5c88712833b067438541b78e221bb2059c0850166067e0cf870a816706dc042841f0e1602cc04281b907721c020dcc05d00be2abc1058ab0816702cc2168256836f06dc385811b010a06760ce8700836f1c2c042819f8e020174030805b0e121c1c1b986cf0a3d0676389806100b60dcc32b85cb0c3a017402f84e504e61bd2063c19d018e0a440cf4125988a2592063c06100b6017c2bd8125036e24b40638932836f0494430857b0b5607e409281cf00c2017c4af89bf0c7225044e2419d8b3a018402d805f033a04945e0892d137e16ac300894113ed0676376819f0516067414581b6833b067436d86e90aee150c5f2419d8372037c0ce86f48373016c02f86d10da61c443108143040506de02e805f0dc61ae437840c798aa031a091c1230249067e38284ec833b187c388419b8e2a01f437a86ed00ba017c2a641998e762f1c3a140bf817e0f3427583848327172c45b8920831f2fac10e4025804a09045f9418195762afc23d8ab482e320e439d85e502f21e120b7c57d168a186c11a824b03761f520b6c9471296166a0b5c4bf098a1dca0b3c33b175d056e16c800b02f21e0206ac42101aa139c052415981d230b449d855682ab06fc1788248829f1a7c2ca8026827730b4329821c8273160c34f413592ee1eba098c577089104be0e4874482572e54334411d85da0472090c2f11691043e26a8b86820f) (ReplayFast.packedGroup 6 0x17043a1422b81b230b435742298516046c5a942278972122448a4225834e10ac0d5422387ba0dc2023c323008d08761dd804684370c2c0234219899e011a10bc3ff07d1018620a8060842b105c030421388320182107c35b00c1082e2188060840b10cc030411b82360182101c3e500c107fe20f80608273161409c40ab847602aa0f4c28b03d102ae48180aa83fb03a42ad417d88f205f20fcc4c3008d07ce2a9869909f507c64008887108e176444541ef81d206442d68a0b14b907ae41c809505b2129a0f4c243057d046632081c6811b046403040318062023202dc03100b50026018800883cf00c43bd41938062064a0b7c03102dd079601885fe83c700c417e41e18062262a0edc0310e4d076601884fe83ab00c441a41d3806223220e8c0310e2d073e01888ac839300c440c41c7806221e20e2c0311005070601887de837300c444841b78062230a0d9c03110e506ae01888f4834f00c448841518062237a095c03110b9045e0188798821300c43e1410780621f92081c0310f6104060188920805f15c43608b630c3a00ba076c031030a325c02d40e58382129a061c0310fed02a60188844811f101c030407181ca023a020c36f000900c6020853f00621ac430986c30a2e15cc3fa8c9b12f5010602080a9004201c2020c041015300c435881d31336182a050c425022e046c158403f85d2011a015c5810056247c147857b185a04244f3402b8056160c2bc857f0af60a3c02782c5185a00fa046c85d17fe2082045cc2d13ea2e64357405b91da1dec41d809111a9012e5be80608033151436040098032002448d40198ae6237c2a180210f86211407085a90c122db447a4009908a15cc08381bf014100061fb804700020ba417382ef11661d6c26780df0dfe20b40168b79047208dc2ef86030c5e215c03e80090206040443d862702a20a9c14c822503b500061fb804700021d6c3b5855d0cd216dc28740018002037c28e823507e2012c33485eb01be0fdc02384cf03760cac1f98019076e05dc42b807d10f5000602d83f7008e167441188af099e0edc054832b01161f8432788d70c2613a41228247036a198c061829109da023446e8881045a000202dc3f701da04aa00cc3f7008e133c00c832b076e22f43ed87ab10ae13a402d412b808e206c41589af099e04ac2ae41a389d602920d0c59510d100be2918bc7036a00ba0cfc38111e106762b980588023004422f419b80220b4a0c5c01108e105b6008865082d300441284155802206aa0a7c011137104ee00881a6823b0044450411380222c9a086c01105b903e6008843881ef00442cd40b5802214f2050c73d1241020e148814e8037131400d89f280e712f40234065898a0192033c073008d018e0dd85450b7101361db804680730bb4023403589ae122200dc1bf090d00660df811c802315242c9858f002200e40e586b503460862008c01b003200442c885490b26151c2c7803506920d0c1a68c2d043a0e1c0aa85d70efa043201ac019002215242c985470b1e26742eb8c2d0439006600c80b5002216442a485930b1e006c266813b185a0534126838706960d24500401b88a2006600d80190cc5006e00d801901d1006e0088942803316442c9804c8023312c00c801100ce006c0318637133100662c885930b0e163c00c803501d21d8415d866302d900d600c87610a8e0aec01a40198b22164c00c804d985a155a00cc01901d2198c05b8b4312a500d60c589da803300d40418019006a151c13582af099a00c435b8605014203ec0098b58803300d42c885930b0e163c5e9804d0106133400c80e90cc6071a050c5210a4e028200cc0310d6e18142668bd3055e164429085270b2600640d281690143099c0e881da803313344c68549003225dc08980f912fa267c4b3819b0015020e26689de809b02842908527009900d6290852701ee02845e98035009b0aec15982cd04c100d607b819d016e08c42c8859302b215242a385630ef624c406f85910b26254c0f5804d029a1a642ab83fb006a020c4a6894f06de04320cec5470ef616442c985870b1e26340cd896702d203e40d280e90e4e071a07bc547016e15240518233033a03dc05b85910b0e151c18b8c7507460ebc102419d8a8e1dec2c885490a42149c2c985870b1e0aec15989df1262158c06f816d17da0982086c5490a8e043207bc91501ed066e2c885930b0e163c07e8bd1038d05562a485470bd903de2a384f509fe2822072c4f11231023e4b1891280b7108c047404781ee228c44f880f01ca011c3a9880f00b62e7c15e81b505ca226c06f83db009504de0bf8133805a2e02096c2ad118a18ba085c897005a18ba07bc80f092e12fc2a28615179626c2047c57b011d016e407805b10ea16542cb85810fd6202c2c485110fae139c44a88a50a8a18540dd80f7096208ec3d2812d038a14740308b1f0d42138c0858b2c825b165c3bf82450526185c47c827c824b13142ec41078bce0c1a02dc10709d2202c02384eb170e12e403e889f0ea60494235812d186a1764348884b00b62122096c807071e2022092c843109a2de444c4107808e01f407bc8a5101e213c16087d6808f011c45340e58fd6202a06bc93903be0802066c0e1012500664bb8018807f0a3c01f8bd6818b135c5b340af878e1b0a047c28b189901b64e089cd01c9))) (q (q (ReplayFast.packedGroup 6 0xd345c34069983618f2015c02b10360024045807500d1022e411884301160bc41ed88928117002440e802b102601a404582f1081e20a2045c00900d2129441c802b10260ee45b58b8700120d041a3840a80f7033c1294069801209a4004806901d22dac1fc822b13aa29bc5d7869914e2011c53a406980122dac1fc828f08461a7a015c06900561094147869e805701a401587cd001201a4088883d001212942cf806902da210c2808183021e1fea015c0090b3e00ac0a74075881e20f2035c421034501a639d80e9104601a43c780dd12920c9c415406984d2002202fc039104501760048b6b0b3e2edc3534043808620e2017c11b164500b606f802d06b9000e25f802f000620fc25f888d02fe0ab4317802d11b1000e10c84c5000620f4262888900b705fc156862f005a235a017c839097e131410c88d301be00bc0018031833a241a017c8d301be0674485402990fa017c097401d809a23f200cc545043a23f2004c0a9005e006400480970051006600e80ad03a600c42a2886d003100c608085730062151400e85a50286035a018c1fb005e00242a2809702dd00be00481db17fd006600481c103ca2db408340098012054406f81e68013006400480298062078402c4019803a00a400c807b03a608ac0dd824b0c3601740a84029818617040d940258a8a15f430d852300e9007600e8151004a02a42a181010ae615f430d810915ce06ca012c1010ae6007405180c3013e02a200ec01d037205440db85430202074c5968293004a06cc145823b00d1009604580a3036602a45ff80d9094e06d40dc8291004a078402e862b0a861b0433789250bf60744156817502960514035807f020a15340808ccd011a049402d84e90f6a2fa424984b905ca00a426f8374803b203400e80a7005e02a2053c01d0117030c08082c10151007600e81b280eb054c2d2814309c62c7410380e30442029c03a82990c4a16ea017c577005d0076045801c818f243447840ad80fa02a4004854503a615c43338151035608c45b640a38146074c02d821f0c5a040423589c10151028e05480090212074c0518987009206d4172872d16d2076425c80ee814704040048545020621f4412862f112e079a04fc1db00dd02763158cdc812f045c070812a804b07fc2ba880d0d8219bc012809702a210140804097884a06da030c03f18f10096211822503fd0076145823b003a2d4c0ef827f05260a1c01281510a8615d403d8b2d0aea16940a1809c803b045408281510a8600942ba8009003a025c145857b00c206bc0e185a3188e0d441e486b306fd027610081c480c30414004857b007a066c080802502a20f742a1807b05161a840e380610391025e004818500b5022e2c4800901d901ee00480c280d309fc13e81050236077c2834061847615d4031403396a606f413f40258236009200ec57b003a066c01e40258af607fc0128069012e027404f801d042a066c21d402580120a2c01285370a7214ac08e4025803200942bd828b03fe03dc01982150426114c29d814704fe2d4c05685d280670064012857b03360a2c0ff80f7001200cc030829d08a6051c0b9828b093e2d8460e4033803200940ff8009051614ec1018b5316b632241af867316c21e4402d8147023e124a012c57b03360a2c0ff80090416018410a85370a76083c1d283a904fe2d4c5ad8c89093e0a4c0ef8155028e07640128175091e06e425c82aa803300f4004c0a90012022c0dc803300320a4c08d8575073100ce11d815d03be00cc02d80090116006408d81d502020454082801d0a821a84235854110c60d440db83c90359006659f80190012108c2bd803300b60a2c03d84eb010a25f407c8149032e273c06c82e50a960d440f481df02021b1c34b862d0cce27ec4d580c680f70a4c00c85750012022c019805b0a8201ec0ba80a301a6190443e40d3801200cc00c85750116016c2a082f10231028e004808b00f6079c0ba80330526006402d823b0506077c080846b01461a5c34e86670c5606244d580d2831302a406f80d3855221f203dc00908460a2c0a3835701b201ec03580330032016c11d82830202077c23580a30d2e1a6c333860713561e7c0e740a3937a06da03dc03303c6016a012c05b03b2064c34481e301a500660048423051600940a48019011e2e6200cc009011600741458423004a051c03d8189003101ee211828b04fe14ec3c8820b00c10096004808b003a108c03f807b004a082c10280a2804b023c030820300490066105825e801300640ff81a70b46074c2bd828b01ee088c00481b70466084c03083a704120634140820d028d08ce019805b07b231ec0a841a784460a1a00cc009034e04040db8353015215d400c866f162a06aa111c11b020a0024019805b020206dc0a881e3044500260048100806704042b98233004206dc05485450b521834019810503aa2c62019c101046a15cc05485450afa18ac0dc8033054d05ce1458b53050205cc13b4233846a0074145857b023607fc11985110b4608141058453028e01ec0514235846a046c143423592720a1c0108101036e077c0828506846707fc08d828b042a023c03080690a6e0b8427480250b660e2c2494215823607fc10a41b180c21c34109417d82fa06c2118c0a901c20422006c039019e05f400680db0f4d08ae1158662845b) (ReplayFast.packedGroup 6 0x7c07581ab02aa000c1a68479033624fc0c0802301fa061c003807e804711e439d81bf02d62b3200fc09b009605640a18103018202b40eb898f003e008c11e81cd04c202d40b282170451012e01480bb011e118c5f78bf10096025a047c1550356169c01480bb0186066c1a38105000611e406480c7011e03ec04a8189157206ba064c105000611e44ee81688187162c2c680c9020d02ee082802902aa030c5f38163011e02ec0638aee820b169c082814b005203646168140820f162c12d4105820a041c2978a58820f2fb40b180bb14cd04160018479034e06a40bf80b9021a024407c402981d2040c0fe866314b200a402c817081d705541a181aa802b026c02a80530132005400981d701f62104083825c800705541fc810500061ddc076877909e212fc0754003820a03b40db8133037220fc42184f1000603aa0dcc54501220434057c0af0c5e33720dbc13310721dc404888d2826704cc3b3883911a6010c0ce88e6826702e43b5882b02fe04cc4654105820a1da4463882901be067447541058eea242406e88d7013a20f2017cb23005e04141da41b595462af407e8a7083670f34657809e835f2dd40e582d91589061e6168007030d02765a7809d0cd9002e0e5800b158901fe0818a7b00fe29620d6c039169106ae1fc815483531dd4007873a834f20e4007890882d320fc23f891682ab055457641078476041a0acc26304ba08ec0b440078b1616340ac4003800e000a014c007005100260f98008834b001c0f8419f800e07ba01ac035001100060008008833719e400440c5818a0022059c0b30011034600380d08333001c14a4027804e00220cbc00707f9035606a800882e3001c0b84193800e16ba0b2c00702c9064600383d28197001c065418d800e30520c4c00717a5061e00384b4830b001c39a418387da00220bcc455001102ee00380ba82e7001c38f416f800e128a0b4c007088d05761a2800882b711340044155800e2f120a9c00704e905460038b82829b001c3d1414b800e2f3a0a3c007171905165b380088287001c599412f919a0022095c0071201049e15e8008824b001c346411f87ee002208ec4fb001104662b28008822f167400441158aa20022088c00710f5043e00387a0821b001c43e4109800e21da083c0070545040e00381908203001c3a340ff800e1d2207cc007100903de268800881e7135400440ed89ae0022071c56900110376003888881b7001c44740b7800e2232053c5670011021e003884680a30024043800700a208bc534407f800e1562028c0070012029c028838101e603745438951013e038c53480b717a610f454280db1506159c07681ff0522053c0a580f700fe0842028c00714d22f4c004805101e6029c244843c80a303cc5438951013e03e45448a69016e014407f8a7f0932131448b40ff82d20c7a028c0dd014e014419c8a8281f313e4079c007182a29a2076c00703221e8c52d40dd800e2a1c0538a69016e03740718a5b10fe05fc262876881c7001c3b08a6881bb131447284bf033e002206dc42b098a2422053c0a7001102de00380b7045e05342748653092902b6003876080eb001c004809f0b5e108c2ce887d00ea02b427d8827177902b600483f70106036a03ac0070012108c04f8035043201d40418175045e02b45de40db83960e546258ac681af002425c8b6703f1034e00b87ac819f005c39040c3800e07d205cc00710fd02b62b48afc81530024211859d013e281c5948c4b0806014c22880b901061a7c02a8015002615a4145809903ee03ec0d481ed153d029e10c8087150d028e00b8786813f001c5e28aea8137154c00440978012001c11f801f0aa6075c131863108b9025614881ff0349022e00381cb007608bc4c8407d800e072c01d822f159101d610c86aa80d311243ad4037806e01a446988390a8a01d445c807d003901d603a807d8ae6243a03ac007110a00843f68367025215142be8b2d0c560ab40dd802480d3234c41c890900bb00e40fc8c08806f20e43dd801701c206744874031849e043200bc0170ec9007610c801c802f001c411887d02ee036c00b402b800e21f434088d2802f17841564007801209a401b800900ea0174074803100562dac04583db012e005c25283ef16f219b42f1800701fe01f404a81790f35001e004805d01d2026c5388b6b0062005c252807507ea29e43de812714b20d341a18653000e01a40ad8a60813700245b5803100ba03a400b8337170d025e004807501160f6c1f7866d0c3601f40cc408b80122e1c0048b6b00620174074801709ae00ac04988d680eb232c0048075001201740fe802b16d60fe41158058802f275434c805500a629bc53a809b002e011c18d8a7080d700e407940318062022c02e871d0aee027a01bc05d0cc500c600480310bd2220c0358037039501ae02e80e914c100c600485e90116025c441802b037606fc43580a3014e02a410e8031009a02b4035885311622de43ac40ad80561cbc3f18b790f8900c6018802a815300244f5805d01d2021a053c02b0a8a268c42c40a3801200ac0df888300ba282a04fc00911060174015847f1415025e004869916d501760048b8700ba061c5a18b6a811b0ee4314408b80fa0022034c009063a27a202ec00900ba0a3c4da859f058e255c034405d801201745c3407596d6)) (q (ReplayFast.packedGroup 6 0x13a400280ff005a000c0a640178012002c00b80210066235c484809d11dd00ce00b80090016125c4cd8023044e01c407740218352005e000801309d2001400180090026005c010802f800a00dc0bf802d0106007a010c00f000a1ca43b28021027213743ad806103fd005e0048129002e0384000803101d200bc0028c4b14d500be094801700120384005800d008e1dd2009c00b001200045ba803100261fc43f08731000a037c015ca0714d5004e00481bb0026002430b82450a2e0c1a009c001097218140ee400f807a0002005c00f0013002c000800901ee20fa005c001001203b400580010062125c26c84450016000401884bf002620e424b8b7502a2280c502815b0d76028a009c00b002601cc07c873b043a140c3db402389b20002009c005001320f4000800908f200c403e400b89e2210a004c001001203cc41f84b90a82210c2b980788013017c00080310972020c41180e90cc625541e1400781e60002002c0ed000300140048007000200d405e40018e621d9408b873b01360474005800109ce044c116400780120014009802309d21dc43b287330056169463285b7029a00843ad8505097e1dac3bb83db000d00ae00285730ef1008e39d8731001617040dd874304760a2c03180330aea046a009c00501fd0026021802b09d60024042802f000a1cec00980d900462ffc4be80a10e85010e002873b0eea0106045847e805f00ac00480050e76045c3ba818b005e1d0c0728730805f045c212829109d603d415081448057001439d802b0eea057c00d402b800a026c0a28219060605f46258af2802713ac0428291084a24d40c28149032e050c4bb818f008a0962004c005019e1cec00480e101261dd2004c729000b001401580df021a151400480af00850026015800501be026c025804c800b00ac331882301f2150c0028009107220ac149817f00261ffc2bb8c64802708ec01740098056198c04d81450082005404d81450432108c08b8009002602944d780a880830864415883f0436312c5d78af6800b00ac020882301f2150c4bd800480830104015804f0846026c0a28048809f002c38c40498056036410c8c2d080611444ea80130d3e01540528141092a054c03d8b10808300ac331809b028a020a015c0410056026c0a280f9107205fc411882b164a0ab2020ca070432312c536402b8082012402788af009a234c0158ba719b90136457809b022e007c0a28067009a002403a404f8a8a013c05788d2809f026c025c14500ce035446b40498082011c08b809b028a047410c8001084203540d1803b0195011e048813711d10106086819d01b5009e28a80588007009c001403d8232000a018c0e30005005600a80f308a100a6051801b01a50056001803d0082190c00a802908ae029c0cc803102da21c4432403d800600540148457014e0664018816d00820fe41998195015a27c40f54031802a00a422b8190805300a4081803103fe15d4020842502ea190c01e804907ba265463280d0806300c402783ad08ea14dc0208047002a00a402581030516022c09e8175098e06c432181eb13b2319421580b8809f00a40a184f6806300c4014801502860ce418c40318006012c2c281150062013a025c0290096040a027c475002a00a408a84b3062a0fe201ec047005200f4081404b985a24ec0a381610291011e49d80290206011c11d82910286012c09f8b3f086e2d4a025c0290206011c11d812b02c2051a023c003002a00a40a18103014e0594023892f05aa053a023c029008205d40238049821a015c024812d1155012602b804b11a5011e014804102ea0124023404b8c861122024c6430096012441c81310ffd012e3a187710aee01a2024c0df0242242402d80dc808f22e440d88b30eb602740884041802a00a40a1846f0082011c1978122808f11bc0278490808300541fc8029822a05142284023804204d40b94015822a047408b81870205004e61685950b2e155a006c01701d20034056801302ee24f4156862f0c5619945b680bf021620a2009c003031206345ba81930e76004c0248bff0e86024c144812501561d6402880b10081003600b80e9128a003439d898701ce1dd2009c73b025e004c3ba400d81d22514011400b800603a40c981fb0cc6002c006801516ea251402380290047008c00b404783f603145948053080630041c4402983961e0452f402382ee20ca00ac66301d207ec5ba8103128a295c0378170801b1cec0fd866301d22dd44a2806e8017198c086800b0019004e06b806a801b1cec0dd80890171002e086866301f206ec12586190c122d3c05c40079152049a002c6f30085000e001818302aa047c00280d90026059c5db8b571686005459b869908a202cc04c809f01f6001c00581b5008e2ba2003c155023e114459b818316862d5c5db8b2901b207ec0d0800703461f1c0068a0a8027000c0aa811f0026014a002c00302aa008c002811f140d00160aa811f0306136424b840314c22ca40b38b370d3200145388a6f00ee027a011c00302aa047c08b81790029007e00b87b28007000c014804b165205540118bb7166e1a642288a07013e0c3c3a5801f14cd012e0798023830e066a00fc043079a06cc04f80df0119001e5508a6f149203c455d40038136000c23c800704ca26b44bb83b10a7614d409d40078096) (q (ReplayFast.packedGroup 4 0x245ba89d300310036004800d0a2601b44cd400d801e006c0118011002a003409480090026151400e801703962dd401d87f115660094596401781b224d462f400f8036008c00a800d0012151400e806f0fe20a4445e8017001e13ac04281891739006e23f80088023002403388d6801f003c0084017801e053a006c017001a00240698a0b00361ea401f81568037034c004801302161dd2006c001003600c4006801f09d6000c0cf401f80022dd40e5878102b9003600480130036034c011810b01c2005400f817b001a1dba00fc00901a60384000803101d2297200dc023001e006c0008031001200544cb83b3005206fc00084b900721a8a00dc001097200240df81ad11a6087400d4017803e01740044013801e000425c80dd002604340058017007203cc010818b0349008600080dd021a005c01c80f300160024066810e802f003c00480dd037e000425c8013021a002c18084850d26186c00b80f3010e062c61c810e802f002406e8013000212e40df84850d26186c0118015002e06fc12580d9126a05ba00bc0dd00820022009c0dd000212e40868013007230240044013800212e4086800b001203cc04081088017005c08680130016002408080df004d004e0098021000a020a010c0210016005c06e40218012005c08680010026) (ReplayFast.packedGroup 2 0x2001c00580090006019448b4003800a0006006800101ee002c3bb8003001a000407b800b11b1000e00080310012037c0018b750055000e007800d000213a4001400f806e003400080f7001602dc006800101ee002c3bb800d001200bc00080310972))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18726 : (runProg 6 (evenMask 217) (s18726,get4 s18726 0) p18726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h63 h64 h68 h76 h84 h87 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s18726 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5347 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z6694 u44 44),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,Z2310,Z3505⟩,⟨⟨Z291,(R (R Z5631 u63 63) u127 127),Z291,Z291⟩,⟨Z1497,Z7158,Z1497,Z1497⟩,Z2584,Z3759⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z5833 u117 117),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1757,(R (R Z7728 u24 24) u44 44),Z1757,Z1757⟩,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z780,Z6292,Z780,Z780⟩,Z1972,(R u126 Z3197 126),Z4931⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5380 u90 90) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),Z6894,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2388 126),Z3594⟩,⟨⟨(R u71 Z331 71),(R (R Z5692 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1591 91),(R Z7249 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2646,Z3827⟩,⟨⟨Z647,(R (R (R Z5871 u63 63) u117 117) u127 127),Z647,Z647⟩,Z1818,(R u121 Z2949 121),(R (R Z4741 u76 76) u106 106)⟩,⟨⟨(R u65 Z840 65),Z6400,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2012 71),(R u126 Z3306 126),Z4986⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5413 u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1279 121),Z6976,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2454,Z3641⟩,⟨⟨Z387,(R (R (R Z5749 u63 63) u117 117) u127 127),Z387,Z387⟩,⟨Z1654,Z7481,Z1654,Z1654⟩,(R u56 Z2677 56),Z3873⟩,⟨⟨Z699,Z6124,Z699,Z699⟩,Z1858,(R u62 (R u57 Z2970 57) 62),(R (R Z4822 u76 76) u117 117)⟩,⟨⟨Z882,Z6476,Z882,Z882⟩,Z2058,Z3376,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5561,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1390 91),(R Z7085 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2503,Z3696⟩,⟨⟨Z459,(R Z5794 u107 107),Z459,Z459⟩,⟨(R u65 Z1703 65),(R Z7595 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2740 u54 54),Z4203⟩,⟨⟨(R u71 Z733 71),Z6200,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1921 u117 117),Z3102,(R (R (R Z4864 u76 76) u106 106) u117 117)⟩,⟨⟨Z1024,(R Z6564 u28 28),Z1024,Z1024⟩,(R u57 Z2100 57),Z3434,(R (R (R Z5276 u63 63) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5353 u90 90) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z6710,Z1103,Z1103⟩,(R Z2319 u46 46),Z3522⟩,⟨⟨Z295,(R (R Z5642 u63 63) u127 127),Z295,Z295⟩,⟨(R u126 Z1535 126),Z7166,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2598,Z3775⟩,⟨⟨Z615,(R (R Z5842 u63 63) u127 127),Z615,Z615⟩,⟨Z1765,(R Z7757 u28 28),Z1765,Z1765⟩,(R u57 Z2936 57),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨Z799,Z6328,Z799,Z799⟩,Z1977,(R u126 Z3201 126),(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5384 u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),Z6898,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2401,Z3610⟩,⟨⟨(R u7 Z338 7),(R Z5710 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7255 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2657,Z3831⟩,⟨⟨Z652,Z6044,Z652,Z652⟩,Z1830,(R u121 Z2954 121),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6411 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),Z3319,Z5006⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5521,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1312 u28 28),(R Z6993 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3647⟩,⟨⟨(R u65 Z415 65),(R (R Z5759 u106 106) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,(R (R Z7518 u24 24) u44 44),Z1659,Z1659⟩,(R u20 Z2681 20),Z3877⟩,⟨⟨Z703,(R Z6131 u28 28),Z703,Z703⟩,(R u68 Z1862 68),(R u126 (R u121 Z2996 121) 126),(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6496 u24 24) u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2071,Z3385,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5571 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1427 91),(R Z7123 u24 24),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2509 57),Z3712⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1723,(R (R Z7689 u24 24) u28 28),Z1723,Z1723⟩,(R u126 Z2816 126),(R Z4259 u90 90)⟩,⟨⟨(R u71 Z742 71),Z6232,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1925,Z3117,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z1041,Z6584,Z1041,Z1041⟩,(R (R Z2131 u106 106) u107 107),Z3446,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5363 u90 90) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1118,Z6886,Z1118,Z1118⟩,Z2336,Z3563⟩,⟨⟨(R u7 Z305 7),(R (R Z5652 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 Z1546 126),Z7190,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2610,Z3782⟩,⟨⟨Z625,(R (R Z5852 u63 63) u127 127),Z625,Z625⟩,⟨Z1790,Z7774,Z1790,Z1790⟩,(R u57 Z2941 57),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R Z807 u76 76),(R Z6359 u24 24),(R Z807 u76 76),(R Z807 u76 76)⟩,(R u7 Z1990 7),(R u126 Z3205 126),Z4968⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z6906 u24 24),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2429,Z3616⟩,⟨⟨(R u71 Z363 71),(R Z5719 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1638,(R Z7348 u24 24),Z1638,Z1638⟩,Z2662,Z3859⟩,⟨⟨Z663,Z6068,Z663,Z663⟩,(R u68 Z1848 68),(R u121 Z2958 121),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6432,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2024,Z3323,(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z5534,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u91 Z1370 91),Z7038,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2489,Z3656⟩,⟨⟨(R u65 Z424 65),(R Z5772 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1674 1),(R (R Z7578 u24 24) u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2694,(R Z3983 u76 76)⟩,⟨⟨(R u7 Z710 7),Z6152,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1871,(R u121 Z3046 121),(R Z4843 u76 76)⟩,⟨⟨Z917,(R Z6516 u24 24),Z917,Z917⟩,(R Z2079 u120 120),Z3415,Z5229⟩⟩,⟨⟨⟨Z267,(R (R (R Z5583 u63 63) u117 117) u127 127),Z267,Z267⟩,⟨(R Z1470 u30 30),(R Z7130 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2541 121),Z3737⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1729,(R (R Z7695 u24 24) u28 28),Z1729,Z1729⟩,(R u56 Z2826 56),(R Z4383 u106 106)⟩,⟨⟨(R u71 Z749 71),Z6248,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1945 u46 46) u54 54),Z3124,(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨Z1054,Z6636,Z1054,Z1054⟩,(R Z2161 u46 46),Z3456,(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5371 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,(R Z6890 u24 24),Z1126,Z1126⟩,Z2346,Z3569⟩,⟨⟨(R u71 Z320 71),(R (R Z5668 u106 106) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z7217 u28 28),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,Z2619,Z3806⟩,⟨⟨Z632,(R (R (R Z5859 u63 63) u117 117) u127 127),Z632,Z632⟩,(R (R Z1813 u67 67) u107 107),(R u57 Z2945 57),(R Z4734 u76 76)⟩,⟨⟨Z811,Z6376,Z811,Z811⟩,(R u7 Z1996 7),(R u126 Z3209 126),Z4977⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1245 57),Z6926,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2450 u107 107) u127 127),Z3620⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5737 u63 63) u127 127),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1646,(R (R Z7434 u24 24) u28 28),Z1646,Z1646⟩,Z2666,Z3863⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6100,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u68 Z1853 68),(R u121 Z2962 121),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z873,Z6460,Z873,Z873⟩,(R u56 Z2044 56),Z3337,Z5036⟩⟩,⟨⟨⟨Z194,(R Z5545 u106 106),Z194,Z194⟩,⟨(R u91 Z1381 91),(R Z7072 u28 28),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2499,Z3675⟩,⟨⟨Z440,(R (R (R Z5782 u63 63) u106 106) u127 127),Z440,Z440⟩,⟨(R u65 Z1695 65),(R Z7591 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),Z6162,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1894,(R (R Z3092 u44 44) u64 64),(R Z4853 u76 76)⟩,⟨⟨(R u20 Z974 20),(R Z6532 u24 24),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2083,Z3427,Z5266⟩⟩,⟨⟨⟨Z272,Z5606,Z272,Z272⟩,⟨Z1487,(R Z7134 u28 28),Z1487,Z1487⟩,Z2560,Z3752⟩,⟨⟨(R u91 Z531 91),(R (R Z5822 u63 63) u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1744,(R (R Z7719 u24 24) u44 44),Z1744,Z1744⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z4435 u107 107)⟩,⟨⟨Z771,Z6268,Z771,Z771⟩,Z1954,(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩,⟨⟨(R (R Z1075 u87 87) u117 117),Z6664,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,(R (R (R Z2290 u76 76) u106 106) u107 107),Z3471,(R Z5333 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5350 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z6699 u44 44),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,Z2313,Z3509⟩,⟨⟨Z292,Z5632,Z292,Z292⟩,⟨Z1498,(R Z7163 u44 44),Z1498,Z1498⟩,(R Z2585 u54 54),Z3760⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R Z1759 u106 106),(R (R Z7729 u24 24) u44 44),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R (R Z4587 u63 63) u106 106) u127 127)⟩,⟨⟨Z787,Z6304,Z787,Z787⟩,Z1974,(R u126 Z3198 126),Z4935⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),Z6895,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2390 126),Z3595⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z5701 u63 63) u127 127),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z7250 u28 28),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,Z2649,Z3828⟩,⟨⟨Z649,Z5930,Z649,Z649⟩,Z1819,(R u121 Z2950 121),(R Z4745 u76 76)⟩,⟨⟨(R u65 Z843 65),Z6404,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2013 71),(R (R Z3315 u120 120) u127 127),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1280 121),(R Z6978 u44 44),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2463,Z3642⟩,⟨⟨(R u1 Z389 1),(R (R Z5752 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1655,(R Z7491 u28 28),Z1655,Z1655⟩,(R u56 Z2678 56),Z3874⟩,⟨⟨Z700,(R Z6126 u24 24),Z700,Z700⟩,(R u68 Z1859 68),(R u62 (R u57 Z2971 57) 62),(R (R (R Z4825 u63 63) u76 76) u127 127)⟩,⟨⟨Z883,(R Z6480 u44 44),Z883,Z883⟩,Z2061,Z3380,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5562 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1391 91),(R Z7097 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2504,Z3707⟩,⟨⟨Z460,(R (R (R Z5795 u63 63) u107 107) u127 127),Z460,Z460⟩,⟨(R u65 Z1704 65),(R Z7596 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2741 u54 54),(R Z4215 u106 106)⟩,⟨⟨(R u71 Z736 71),Z6208,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1922 u117 117),Z3114,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨Z1030,(R Z6568 u28 28),Z1030,Z1030⟩,(R u57 Z2102 57),Z3439,(R Z5279 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5357 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z6712,Z1105,Z1105⟩,(R Z2320 u46 46),Z3528⟩,⟨⟨Z296,(R Z5643 u117 117),Z296,Z296⟩,⟨(R u126 Z1536 126),Z7173,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2602,Z3776⟩,⟨⟨Z620,(R Z5843 u117 117),Z620,Z620⟩,⟨Z1773,(R Z7761 u28 28),Z1773,Z1773⟩,(R u57 Z2938 57),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z800,Z6340,Z800,Z800⟩,(R u7 Z1981 7),(R u126 Z3202 126),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1222,Z6899,Z1222,Z1222⟩,Z2402,Z3611⟩,⟨⟨(R u7 Z343 7),(R Z5711 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z7261 u44 44),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,Z2658,Z3832⟩,⟨⟨Z653,Z6046,Z653,Z653⟩,(R (R Z1844 u4 4) u44 44),(R u121 Z2955 121),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u65 Z851 65),Z6416,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2021 71),Z3320,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5522 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6999 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2481,Z3649⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z7520 u24 24),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u20 Z2682 20),Z3878⟩,⟨⟨Z704,(R Z6132 u28 28),Z704,Z704⟩,(R u68 Z1863 68),(R u57 Z3020 57),(R Z4838 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6500 u24 24),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2074,Z3386,(R Z5206 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5576 u63 63) u127 127),Z247,Z247⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z7124 u24 24) u44 44),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u57 Z2512 57),Z3713⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5803 u107 107) u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1724,(R (R Z7692 u24 24) u28 28),Z1724,Z1724⟩,(R u126 Z2818 126),(R Z4263 u90 90)⟩,⟨⟨(R u71 Z745 71),Z6236,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1928,Z3118,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127)⟩,⟨⟨Z1044,Z6592,Z1044,Z1044⟩,Z2145,Z3447,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5364 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1123,Z6887,Z1123,Z1123⟩,Z2339,Z3564⟩,⟨⟨(R u7 Z312 7),(R Z5653 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1553,(R Z7192 u28 28),Z1553,Z1553⟩,Z2611,Z3783⟩,⟨⟨Z626,(R Z5853 u117 117),Z626,Z626⟩,⟨Z1791,(R Z7808 u44 44),Z1791,Z1791⟩,(R u57 Z2942 57),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z808,(R Z6360 u24 24),Z808,Z808⟩,(R u7 Z1992 7),(R u126 Z3206 126),(R Z4969 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5397 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z6907 u28 28),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,Z2431,Z3617⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1640,(R Z7400 u24 24),Z1640,Z1640⟩,Z2663,Z3860⟩,⟨⟨(R Z673 u30 30),Z6080,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1849,(R u121 Z2959 121),(R (R (R Z4789 u76 76) u90 90) u106 106)⟩,⟨⟨Z859,Z6440,Z859,Z859⟩,Z2030,Z3326,(R (R (R Z5020 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z5536,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u91 Z1372 91),(R Z7042 u24 24),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2490,Z3663⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R Z7588 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2695,(R Z3995 u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z6154 u44 44),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1879,(R u121 (R u91 Z3048 91) 121),(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z943 u27 27),(R (R Z6519 u24 24) u44 44),(R Z943 u27 27),(R Z943 u27 27)⟩,(R Z2080 u120 120),Z3422,(R Z5231 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5586 u63 63) u127 127),Z268,Z268⟩,⟨(R Z1472 u30 30),(R Z7131 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 Z2542 121),Z3738⟩,⟨⟨Z515,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z515,Z515⟩,⟨Z1734,(R Z7710 u24 24),Z1734,Z1734⟩,Z2838,Z4397⟩,⟨⟨(R u71 Z751 71),(R Z6252 u24 24),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1948 u46 46) u54 54),(R u62 (R u57 Z3129 57) 62),(R Z4889 u76 76)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z6644,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,(R (R Z2162 u44 44) u46 46),Z3458,(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,(R Z6891 u28 28),Z1127,Z1127⟩,(R u126 Z2377 126),Z3570⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1580 91),(R Z7227 u24 24),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2623,Z3808⟩,⟨⟨Z635,(R (R Z5862 u63 63) u127 127),Z635,Z635⟩,(R Z1814 u67 67),(R u57 Z2946 57),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R u1 Z817 1),Z6382,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1997 7),(R u126 Z3210 126),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5406 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6929,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R Z2451 u127 127),Z3632⟩,⟨⟨(R u71 Z368 71),Z5741,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1649,(R Z7445 u28 28),Z1649,Z1649⟩,(R u56 Z2667 56),Z3864⟩,⟨⟨Z680,Z6108,Z680,Z680⟩,(R u68 Z1854 68),(R u121 Z2963 121),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩,⟨⟨(R u20 Z875 20),Z6464,(R u20 Z875 20),(R u20 Z875 20)⟩,(R u56 Z2047 56),Z3372,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5547 u106 106) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1384 91),Z7077,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2500,Z3677⟩,⟨⟨Z452,(R (R Z5784 u106 106) u117 117),Z452,Z452⟩,⟨(R u65 Z1698 65),(R Z7592 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2717 u84 84) u120 120),(R Z4191 u90 90)⟩,⟨⟨(R u7 Z722 7),Z6164,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1899,(R (R Z3093 u28 28) u64 64),(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28),(R (R Z6554 u28 28) u44 44),(R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28),(R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28)⟩,(R u57 Z2086 57),Z3428,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z5607 u63 63) u127 127),Z287,Z287⟩,⟨Z1490,(R Z7135 u28 28),Z1490,Z1490⟩,Z2576,Z3754⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5827 u63 63) u127 127),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1750,(R (R Z7723 u24 24) u44 44),Z1750,Z1750⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z774,Z6272,Z774,Z774⟩,Z1957,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨Z1076,Z6672,Z1076,Z1076⟩,(R (R (R Z2291 u76 76) u106 106) u107 107),Z3472,(R Z5335 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6700 u44 44),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2316 u46 46),Z3512⟩,⟨⟨Z293,(R (R Z5637 u63 63) u127 127),Z293,Z293⟩,⟨Z1499,Z7164,Z1499,Z1499⟩,(R Z2586 u54 54),Z3762⟩,⟨⟨Z599,(R (R Z5837 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1760 u106 106),(R Z7743 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z4595 u107 107)⟩,⟨⟨Z788,(R Z6308 u24 24),Z788,Z788⟩,Z1975,(R u126 Z3199 126),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5382 u90 90) u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1146 7),Z6896,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2394 126),Z3606⟩,⟨⟨Z334,(R (R (R Z5704 u63 63) u117 117) u127 127),Z334,Z334⟩,⟨Z1606,(R Z7251 u28 28),Z1606,Z1606⟩,Z2652,Z3829⟩,⟨⟨Z650,Z6032,Z650,Z650⟩,Z1821,(R u121 Z2951 121),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z6408 u24 24),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2016 71),Z3317,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6979,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3644⟩,⟨⟨(R u1 Z392 1),(R (R Z5754 u106 106) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1656,(R (R Z7512 u24 24) u28 28),Z1656,Z1656⟩,(R u56 (R u20 Z2679 20) 56),Z3875⟩,⟨⟨Z701,(R Z6127 u24 24),Z701,Z701⟩,(R u68 Z1860 68),(R u62 (R u57 Z2972 57) 62),(R (R Z4828 u76 76) u106 106)⟩,⟨⟨Z897,Z6484,Z897,Z897⟩,Z2067,Z3382,(R Z5194 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5565 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1392 91),(R Z7107 u24 24),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2505,Z3708⟩,⟨⟨Z461,(R Z5796 u107 107),Z461,Z461⟩,⟨Z1712,(R Z7641 u24 24),Z1712,Z1712⟩,(R Z2744 u54 54),Z4245⟩,⟨⟨(R u71 Z739 71),Z6224,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1923 u117 117),Z3115,(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127)⟩,⟨⟨Z1032,Z6576,Z1032,Z1032⟩,(R u121 Z2126 121),Z3441,(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5359 u90 90) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,Z6884,Z1112,Z1112⟩,Z2328,Z3531⟩,⟨⟨Z297,(R (R Z5646 u63 63) u127 127),Z297,Z297⟩,⟨(R u126 Z1541 126),(R Z7177 u24 24),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2607,Z3778⟩,⟨⟨Z621,(R (R Z5846 u63 63) u127 127),Z621,Z621⟩,⟨Z1787,(R (R Z7764 u28 28) u44 44),Z1787,Z1787⟩,(R u57 Z2939 57),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R Z805 u76 76),Z6342,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u7 Z1984 7),(R u126 Z3203 126),(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5393 u90 90) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6900,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2423,Z3613⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5715 u106 106),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z7322 u28 28),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,Z2660,Z3833⟩,⟨⟨Z654,Z6056,Z654,Z654⟩,Z1845,(R u121 Z2956 121),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R u65 Z853 65),Z6424,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2022 71),Z3321,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z5528 u117 117),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u91 Z1368 91),Z7024,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2485,Z3651⟩,⟨⟨(R u65 Z421 65),(R Z5761 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R Z7529 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 (R u20 Z2684 20) 56),Z3879⟩,⟨⟨Z705,Z6138,Z705,Z705⟩,(R u68 Z1864 68),(R u57 Z3021 57),(R (R Z4839 u76 76) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6508 u24 24),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2077 u120 120),Z3412,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z262,(R Z5577 u117 117),Z262,Z262⟩,⟨Z1447,(R Z7126 u24 24),Z1447,Z1447⟩,(R u57 Z2518 57),Z3715⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5805 u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1726,(R (R (R Z7693 u24 24) u28 28) u44 44),Z1726,Z1726⟩,(R (R Z2821 u117 117) u120 120),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z746 71),Z6240,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1931,Z3119,(R (R (R Z4882 u63 63) u76 76) u127 127)⟩,⟨⟨Z1046,Z6600,Z1046,Z1046⟩,(R (R Z2157 u44 44) u46 46),Z3449,(R (R Z5297 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5365 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,Z6888,Z1124,Z1124⟩,Z2344,Z3566⟩,⟨⟨(R u7 Z317 7),(R (R Z5662 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1574 u27 27),Z7195,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2612,Z3801⟩,⟨⟨Z628,Z5855,Z628,Z628⟩,Z1794,(R u57 Z2943 57),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R Z809 u76 76),Z6368,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u7 Z1993 7),(R u126 Z3207 126),Z4971⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5399 u90 90) u117 117),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1242 57),Z6919,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2448 u107 107) u127 127),Z3618⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z5730,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1642,(R Z7401 u28 28),Z1642,Z1642⟩,Z2664,Z3861⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6092,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u68 Z1851 68),(R u121 Z2960 121),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z864,Z6448,Z864,Z864⟩,Z2041,Z3333,Z5031⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z5538 u117 117),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u91 Z1375 91),Z7048,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2495,Z3670⟩,⟨⟨(R u65 Z430 65),(R Z5777 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R Z7589 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2700,(R Z4059 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z6155 u44 44),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1888,(R u121 (R u91 Z3059 91) 121),(R (R Z4849 u76 76) u106 106)⟩,⟨⟨(R u91 Z958 91),(R (R Z6520 u24 24) u44 44),(R u91 Z958 91),(R u91 Z958 91)⟩,(R Z2081 u120 120),Z3424,Z5233⟩⟩,⟨⟨⟨Z269,(R (R Z5597 u63 63) u127 127),Z269,Z269⟩,⟨Z1476,(R Z7132 u28 28),Z1476,Z1476⟩,(R u121 Z2547 121),Z3739⟩,⟨⟨(R Z517 u27 27),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1735,(R (R Z7714 u24 24) u44 44),Z1735,Z1735⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z758,Z6260,Z758,Z758⟩,(R (R Z1949 u46 46) u54 54),(R u62 (R u57 Z3130 57) 62),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1073 u87 87) u117 117),Z6652,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,Z2207,Z3469,(R (R (R Z5309 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z6892,Z1128,Z1128⟩,(R u126 Z2382 126),Z3589⟩,⟨⟨(R u71 Z324 71),(R Z5674 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1582,(R Z7241 u24 24),Z1582,Z1582⟩,Z2630,Z3809⟩,⟨⟨Z644,(R (R (R Z5865 u63 63) u117 117) u127 127),Z644,Z644⟩,(R (R Z1816 u67 67) u107 107),(R u57 Z2947 57),(R Z4737 u76 76)⟩,⟨⟨(R u1 Z819 1),(R Z6386 u44 44),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u71 Z2007 71),(R u126 Z3302 126),(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6961 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2452 u107 107) u127 127),Z3633⟩,⟨⟨(R u71 Z369 71),(R (R Z5742 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1650,(R Z7446 u28 28),Z1650,Z1650⟩,(R u56 Z2672 56),Z3866⟩,⟨⟨Z681,Z6111,Z681,Z681⟩,Z1855,(R u121 Z2964 121),(R (R Z4816 u76 76) u106 106)⟩,⟨⟨(R u20 Z877 20),Z6468,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2052,Z3373,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5549 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1388 91),(R Z7078 u44 44),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2501,Z3689⟩,⟨⟨Z453,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z453,Z453⟩,⟨(R u65 Z1700 65),(R (R Z7593 u28 28) u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2718 u84 84) u120 120),Z4197⟩,⟨⟨(R u7 Z723 7),Z6168,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1902,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4861 u76 76) u106 106)⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28),(R Z6559 u28 28),(R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28),(R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28)⟩,(R u57 Z2089 57),Z3430,(R Z5271 u106 106)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5616 u63 63) u106 106) u127 127),Z288,Z288⟩,⟨Z1495,(R Z7136 u28 28),Z1495,Z1495⟩,(R Z2581 u54 54),Z3756⟩,⟨⟨Z547,(R Z5828 u117 117),Z547,Z547⟩,⟨Z1751,(R Z7725 u24 24),Z1751,Z1751⟩,(R u56 Z2884 56),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z775,Z6276,Z775,Z775⟩,Z1959,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z4921 u90 90)⟩,⟨⟨Z1082,Z6680,Z1082,Z1082⟩,(R (R (R Z2292 u76 76) u106 106) u107 107),Z3501,(R Z5338 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5352 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z6708,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,(R Z2318 u46 46),Z3519⟩,⟨⟨Z294,Z5638,Z294,Z294⟩,⟨(R u126 Z1530 126),Z7165,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2596,Z3763⟩,⟨⟨Z609,(R Z5839 u117 117),Z609,Z609⟩,⟨(R Z1764 u106 106),(R Z7746 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u57 Z2935 57),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨Z798,Z6316,Z798,Z798⟩,Z1976,(R u126 Z3200 126),(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5383 u90 90) u107 107),Z35,Z35⟩,⟨(R u7 Z1148 7),(R Z6897 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2396 u106 106),Z3609⟩,⟨⟨(R u7 Z336 7),(R (R Z5707 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z7254 u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z2655,Z3830⟩,⟨⟨Z651,Z6040,Z651,Z651⟩,Z1824,(R u121 Z2953 121),(R Z4749 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6409 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2018 71),Z3318,(R Z5002 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5516,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6990 u24 24),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3645⟩,⟨⟨(R u1 Z398 1),(R (R Z5755 u106 106) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1658,(R Z7517 u24 24),Z1658,Z1658⟩,Z2680,Z3876⟩,⟨⟨Z702,(R Z6130 u28 28),Z702,Z702⟩,Z1861,(R u126 (R u121 Z2992 121) 126),(R Z4832 u76 76)⟩,⟨⟨Z909,Z6492,Z909,Z909⟩,Z2069,Z3384,(R (R Z5198 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5568 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1393 91),(R (R Z7118 u24 24) u28 28),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2506,Z3710⟩,⟨⟨Z462,(R (R Z5798 u107 107) u117 117),Z462,Z462⟩,⟨Z1714,(R Z7650 u28 28),Z1714,Z1714⟩,(R u126 Z2815 126),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),Z6226,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1924,Z3116,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z1038,Z6580,Z1038,Z1038⟩,(R u121 Z2128 121),Z3443,(R (R (R Z5284 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z6885,Z1114,Z1114⟩,Z2334,Z3534⟩,⟨⟨Z298,(R (R (R Z5649 u63 63) u117 117) u127 127),Z298,Z298⟩,⟨(R u126 Z1542 126),(R Z7178 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2608,Z3780⟩,⟨⟨Z623,(R (R (R Z5849 u63 63) u117 117) u127 127),Z623,Z623⟩,⟨Z1788,(R Z7768 u28 28),Z1788,Z1788⟩,(R u57 Z2940 57),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R Z806 u76 76),Z6348,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u7 Z1986 7),(R u126 Z3204 126),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5395 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6902,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,(R Z2425 u63 63),Z3615⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1637,Z7338,Z1637,Z1637⟩,Z2661,Z3854⟩,⟨⟨Z657,(R Z6060 u24 24),Z657,Z657⟩,Z1846,(R u121 Z2957 121),(R Z4778 u76 76)⟩,⟨⟨(R u65 Z854 65),Z6428,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2023 71),Z3322,(R (R Z5017 u106 106) u117 117)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z5531 u63 63) u127 127),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u91 Z1369 91),Z7029,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2487,Z3653⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R Z7568 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 (R u20 Z2685 20) 56),Z3881⟩,⟨⟨(R u7 Z707 7),Z6150,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1865,(R u57 Z3032 57),(R Z4842 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6512 u24 24),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2078,Z3413,Z5227⟩⟩,⟨⟨⟨Z265,(R (R Z5580 u63 63) u127 127),Z265,Z265⟩,⟨Z1461,(R Z7129 u28 28),Z1461,Z1461⟩,(R u121 Z2535 121),Z3733⟩,⟨⟨Z493,(R (R (R Z5806 u63 63) u107 107) u127 127),Z493,Z493⟩,⟨Z1727,(R (R Z7694 u24 24) u28 28),Z1727,Z1727⟩,Z2825,Z4371⟩,⟨⟨(R u71 Z748 71),Z6244,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1937,Z3120,(R Z4883 u76 76)⟩,⟨⟨Z1049,Z6632,Z1049,Z1049⟩,(R (R Z2159 u44 44) u46 46),Z3454,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5367 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,Z6889,Z1125,Z1125⟩,Z2345,Z3568⟩,⟨⟨(R u71 Z318 71),(R Z5666 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1577 u63 63),(R Z7205 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2613,Z3805⟩,⟨⟨Z631,(R (R Z5856 u63 63) u127 127),Z631,Z631⟩,Z1797,(R u57 Z2944 57),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R Z810 u76 76),Z6370,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u7 Z1995 7),(R u126 Z3208 126),(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5401 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1244 57),Z6920,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2449 u107 107),Z3619⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5731 u63 63) u127 127),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1643,(R Z7413 u28 28),Z1643,Z1643⟩,Z2665,Z3862⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6095,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1852,(R u121 Z2961 121),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z869,(R Z6452 u24 24),Z869,Z869⟩,(R u56 Z2042 56),Z3335,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z5541 u63 63) u127 127),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u91 Z1377 91),(R Z7071 u24 24),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2498,Z3671⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R Z7590 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2706,Z4071⟩,⟨⟨(R u7 Z719 7),Z6160,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1893,Z3071,(R Z4852 u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z6524 u24 24),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R Z2082 u120 120),Z3425,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z5603,Z270,Z270⟩,⟨Z1485,(R (R Z7133 u28 28) u44 44),Z1485,Z1485⟩,(R u121 Z2548 121),Z3741⟩,⟨⟨(R Z519 u27 27),(R Z5819 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1741,(R Z7716 u24 24),Z1741,Z1741⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z4431 u106 106)⟩,⟨⟨Z770,Z6264,Z770,Z770⟩,Z1951,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1074 u117 117),Z6656,(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2285,Z3470,(R (R Z5312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5376 u90 90) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),Z6893,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2384 126),Z3593⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1585 91),(R Z7246 u24 24),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2632,Z3823⟩,⟨⟨Z646,(R (R Z5868 u63 63) u127 127),Z646,Z646⟩,(R (R Z1817 u67 67) u107 107),(R u57 Z2948 57),(R Z4738 u76 76)⟩,⟨⟨(R u1 Z823 1),Z6394,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2010 71),(R u126 Z3303 126),Z4985⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6972 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R Z2453 u107 107) u127 127),Z3635⟩,⟨⟨(R u71 Z370 71),(R Z5748 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1652,(R Z7451 u28 28),Z1652,Z1652⟩,(R u56 (R u20 Z2673 20) 56),Z3868⟩,⟨⟨Z682,Z6112,Z682,Z682⟩,(R u68 Z1857 68),(R u62 (R u57 Z2966 57) 62),(R Z4819 u76 76)⟩,⟨⟨(R u20 Z879 20),Z6472,(R u20 Z879 20),(R u20 Z879 20)⟩,Z2057,Z3375,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5552 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1389 91),(R Z7084 u24 24),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2502,Z3691⟩,⟨⟨Z456,(R (R (R Z5788 u63 63) u106 106) u127 127),Z456,Z456⟩,⟨(R u65 Z1701 65),(R Z7594 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2735,Z4199⟩,⟨⟨(R u7 Z725 7),Z6188,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1920 u117 117),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z4862 u76 76) u106 106)⟩,⟨⟨Z1023,(R Z6562 u28 28),Z1023,Z1023⟩,(R u57 Z2095 57),Z3433,(R Z5275 u106 106)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5624 u63 63) u107 107) u127 127),Z290,Z290⟩,⟨Z1496,Z7153,Z1496,Z1496⟩,(R Z2582 u54 54),Z3758⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5831 u63 63) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1754,(R (R Z7727 u24 24) u44 44),Z1754,Z1754⟩,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R Z4549 u63 63) u127 127)⟩,⟨⟨Z777,Z6284,Z777,Z777⟩,Z1971,(R u126 Z3195 126),(R Z4927 u106 106)⟩,⟨⟨(R (R Z1097 u24 24) u30 30),Z6688,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,Z2295,Z3503,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18726 ok18726)
