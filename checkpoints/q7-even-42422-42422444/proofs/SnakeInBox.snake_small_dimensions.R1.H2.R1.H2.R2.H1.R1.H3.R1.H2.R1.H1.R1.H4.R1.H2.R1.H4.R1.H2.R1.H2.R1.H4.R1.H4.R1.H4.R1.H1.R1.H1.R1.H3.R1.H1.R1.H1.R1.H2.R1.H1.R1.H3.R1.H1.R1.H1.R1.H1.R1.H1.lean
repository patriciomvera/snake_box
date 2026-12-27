import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771235967004) (lf 57349) (lf 57349)) (node (lf 35736342732817) (lf 8043699245025388494892) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182403) (lf 1080976068271849548) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13490069641) (lf 15033524282) (lf 13490069641) (lf 13490069641)) (node (lf 10847144912192639614982) (lf 8855392017465150701620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43985633099844) (lf 125359358820452) (lf 43985633099844) (lf 43985633099844)) (node (lf 2056437) (lf 8781541968785162420236) (lf 2056437) (lf 2056437))) (node (node (lf 5570207763) (lf 125353654517846) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 9150566945342316298294) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 1130493676758532122) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 901214) (lf 111061412429856) (lf 901214) (lf 901214))) (node (node (lf 1269787) (lf 954873082634993692) (lf 1269787) (lf 1269787)) (node (lf 3959832602) (lf 8486457142587358347328) (lf 3959832602) (lf 3959832602)) (node (lf 123160269373598) (lf 16443293766) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195179) (lf 118759067680816) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 94567328989228) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 8855464070661142249516) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172896167501956) (lf 1026943874570682452) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177933) (lf 104462732099592) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 105562445267008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11812520072) (lf 8486529193584326639668) (lf 11812520072) (lf 11812520072)) (node (lf 5436465223) (lf 1117024657037197418) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 8781442893991406600212) (lf 2007269) (lf 2007269))) (node (node (lf 29139004465157) (lf 131956428857456) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174817457) (lf 13422477370) (lf 16174817457) (lf 16174817457)) (node (lf 189121973370964) (lf 1130496975696117792) (lf 189121973370964) (lf 189121973370964)) (node (lf 3318163) (lf 891817190830424100) (lf 3318163) (lf 3318163))) (node (node (lf 981870491076804746) (lf 1116978477548617756) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 1116998268758081600) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691488) (lf 16845881424) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3293511) (lf 122059079008326) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 98965107064884) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 8855256909476329340980) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 1035947767908483158) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927759) (lf 855768600991186956) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590002182) (lf 13422878826) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11476942986) (lf 7527136373262611120182) (lf 11476942986) (lf 11476942986)) (node (lf 62127843434573) (lf 1130494775330652172) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781943) (lf 972881983183716374) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295670933) (lf 136348770959466) (lf 14295670933) (lf 14295670933)) (node (lf 819754100241744018) (lf 125351037157434) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 51683154083914) (lf 1103503965503078436) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260687) (lf 118758396592166) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186389) (lf 1116978477548781596) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 1117009269243183188) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442500) (lf 134705073340496) (lf 57181383442500) (lf 57181383442500)) (node (lf 3342681) (lf 1071964476205285444) (lf 3342681) (lf 3342681)))) (node (node (node (lf 188423) (lf 100064886964278) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 954873084245606452) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385855918090) (lf 1117024657037197398) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129789796400) (lf 855780695619272716) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 2214731785) (lf 981901276328181844) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 8412634131997808754742) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 1130514567077117972) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 12751945754) (lf 2056381) (lf 2056381))) (node (node (lf 10805764245) (lf 900819991501651996) (lf 10805764245) (lf 10805764245)) (node (lf 64874877435926) (lf 1080990361923141690) (lf 64874877435926) (lf 64874877435926)) (node (lf 14832853149) (lf 138001461362730) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 855780697632538666) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 900825490133614636) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 131956429357168) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 7453160220494521352200) (lf 61029808365639) (lf 61029808365639)) (node (lf 94567328481287) (lf 1071978769856446558) (lf 94567328481287) (lf 94567328481287))))) (node (node (node (node (lf 548869) (lf 819749699509993516) (lf 548869) (lf 548869)) (node (lf 10625612834976808796176) (lf 8855355984270085161004) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377215173) (lf 8486529206778466173004) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 7305676339897124077576) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 221195) (lf 131950724382778) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 1035926877187522612) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 1080990369439416422) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 84672327663636) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 136348502523990) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 1080987068085960758) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587207) (lf 16845586458) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248952545) (lf 882793493264105504) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738740763) (lf 1035937875927810076) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 1026926274868330560) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212121) (lf 2056272) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244337) (lf 13557547082) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 819754097556504628) (lf 1335435) (lf 1335435)) (node (lf 123708011454609) (lf 9150620983040286703660) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511622) (lf 1117015867118256212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906480301) (lf 7453376393276635529224) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 116561655423060) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827026571307) (lf 1035926877456089140) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 16845438984) (lf 6375989323) (lf 6375989323)) (node (lf 991351) (lf 7969876226739257507860) (lf 991351) (lf 991351))) (node (node (lf 10182981046450943836164) (lf 1035953267949748324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 131954818023482) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 1130512368859136032) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 1071961175925571620) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1026943870812586012) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 1026932878649098316) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181492323) (lf 1130514570432561222) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 118760812511306) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 1116991671687872523) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 954862082686664756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972888033719779464) (lf 125359358771286) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957436235982) (lf 87970325725196) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695889) (lf 136352864600071) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 9150449851752004452406) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 138001461116940) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 66528373178456) (lf 855771900465643546) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 117110136283269) (lf 6715389547731715719196) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179412) (lf 123159932780602) (lf 3557179412) (lf 3557179412)) (node (lf 122610245066955) (lf 1130500274633703462) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 882809991709884454) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 900818893063749676) (lf 121506840682637) (lf 121506840682637)) (node (lf 5570617411) (lf 126457259802710) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 138003608305758) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277151) (lf 1071965575716913222) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 123157517262902) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 1026930678283665460) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 1080987070501879898) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124990128) (lf 111060070252556) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5436088337) (lf 123159530528852) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 1008922876978036790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 891817190159335450) (lf 2105533) (lf 2105533))) (node (node (lf 14563942551) (lf 1008906382558543900) (lf 14563942551) (lf 14563942551)) (node (lf 100617327796375) (lf 1117024657037197370) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 1130525563669954602) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 108863060230186) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 918844286689706028) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 1080989268317175908) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526599) (lf 6272586614173472079880) (lf 131407143526599) (lf 131407143526599)) (node (lf 810733704162213916) (lf 8781560015069509140550) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 548883) (lf 918828891043889196) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 8855392013067104190508) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 8855473095452583051340) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361844068098148) (lf 12751798280) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1269899) (lf 109964048785472) (lf 1269899) (lf 1269899)) (node (lf 11879637157) (lf 981883681927544884) (lf 11879637157) (lf 11879637157)) (node (lf 1062970472097464516) (lf 1035953265735155812) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056419) (lf 6272613642368306118676) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 1035947770391609434) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 8855464076158700388406) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641470487) (lf 1130514567479771162) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162371) (lf 855777398694952996) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 9150503880653881835548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 9150566950839874437184) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490593) (lf 16846143582) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195205) (lf 15973466222) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 918833289358835764) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 900819993112264756) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 1035944469642133588) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211051) (lf 6272559594774731063308) (lf 7584211051) (lf 7584211051))) (node (node (lf 7527046286980976582794) (lf 15034024071) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831894059) (lf 1116991671688314932) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1103503963624030216) (lf 7449862223) (lf 7449862223)) (node (lf 974951) (lf 107762206408726) (lf 974951) (lf 974951))) (node (node (lf 99516339626131) (lf 1117018060974129252) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 112157300195386) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930377) (lf 1130525562998865952) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 96768163708966) (lf 3178765) (lf 3178765))) (node (node (lf 17594132414484) (lf 1117015863360159772) (lf 17594132414484) (lf 17594132414484)) (node (lf 141300197744801) (lf 1117004871196672076) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007363) (lf 138001997692998) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 122060286967896) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 109963377033223) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338053) (lf 7822284277342989189172) (lf 29140078338053) (lf 29140078338053)) (node (lf 118760746287240) (lf 136354475212886) (lf 118760746287240) (lf 118760746287240)) (node (lf 131957436235982) (lf 7231862344203410636812) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695879) (lf 954875280517398604) (lf 1695879) (lf 1695879)) (node (lf 24741830492172) (lf 981894682144096310) (lf 24741830492172) (lf 24741830492172)) (node (lf 5839167571) (lf 1103503963892465676) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315284696) (lf 855775199000576026) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10256777031044682629126) (lf 1008900885000323100) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103915996881045) (lf 125359358771258) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675210) (lf 1130511269750145062) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 7453376409769309945894) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939732) (lf 7084369473998944649260) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356277955) (lf 123159933681754) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 5534653800828964536328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309929) (lf 118760007204944) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188959098322862084) (lf 1080963975456096310) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 1117002670831239220) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 9150612001129799385178) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974947) (lf 130851279847436) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1080980466318344199) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 8855392018564662329398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48384216547348) (lf 16845553686) (lf 48384216547348) (lf 48384216547348)) (node (lf 1941725) (lf 1071961175254482970) (lf 1941725) (lf 1941725))) (node (node (lf 14563844233) (lf 9150404801462079504412) (lf 14563844233) (lf 14563844233)) (node (lf 135801968320663) (lf 1026930679088971840) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087639) (lf 16845766704) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 130853293113386) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 123158725492780) (lf 12819095707) (lf 12819095707)) (node (lf 11953868503918561476612) (lf 1117019164847833190) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941351) (lf 87970057289736) (lf 135805726941351) (lf 135805726941351)) (node (lf 109961632899100) (lf 8781650096957661364312) (lf 109961632899100) (lf 109961632899100))))) (node (node (node (node (lf 1138821) (lf 981879286095626284) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 9150566939844758159404) (lf 12953329821) (lf 12953329821)) (node (lf 7822338331541218279556) (lf 123159530094676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320978986) (lf 118756383326216) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 24740957921293) (lf 105562445103168) (lf 24740957921293) (lf 24740957921293)) (node (lf 96768164659336) (lf 1035951071677956148) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854107422429315212) (lf 9150666049822886068324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 8781370836397368541204) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1117012563684425818) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 1116992771199942710) (lf 16174686381) (lf 16174686381)) (node (lf 4353854988144777773126) (lf 137999044902938) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3227907) (lf 118758262374436) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 9150539909450900865052) (lf 120407194820755) (lf 120407194820755)) (node (lf 12886466742) (lf 8486529200181396406336) (lf 12886466742) (lf 12886466742)) (node (lf 1013431976714764448) (lf 16846274670) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162439) (lf 130855037943876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 123157383012404) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 8043600170231632674868) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 1117009263874359380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584210991) (lf 8781316788803793485836) (lf 7584210991) (lf 7584210991))) (node (node (lf 253969) (lf 125357748158475) (lf 253969) (lf 253969)) (node (lf 90068884532267570048622602) (lf 123157516599350) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 1130485979237498892) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 118757322850326) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147990677) (lf 1117019160485757030) (lf 12147990677) (lf 12147990677)) (node (lf 12148170915) (lf 1080980466318344250) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454554312) (lf 16845668388) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 107763280150566) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 1035913683316555804) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231151776) (lf 1026937276695609428) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 57731139264581) (lf 1103503968053215306) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178841) (lf 15972810856) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074183301) (lf 918834388870463542) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 8412580087702768582708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 1080990361923141718) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913457) (lf 8781397853597086302220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140957193) (lf 1035940073810214988) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 109963377459254) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1130493676355878932) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 93468823470106) (lf 2056411) (lf 2056411))) (node (node (lf 12282159251) (lf 7084360458003596869660) (lf 12282159251) (lf 12282159251)) (node (lf 9002857884217955877012) (lf 136354475212858) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 1130525563401519142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 8781559997477323096102) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 1008906383632285740) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1117012567778066522) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 5682272789415183171592) (lf 61029942616135) (lf 61029942616135)) (node (lf 3285391) (lf 999917877283504216) (lf 3285391) (lf 3285391)))) (node (node (node (lf 145136608681990) (lf 112159514787898) (lf 145136608681990) (lf 145136608681990)) (node (lf 8412526040113556504708) (lf 1008922876843819060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 1080983764853407834) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 104463000535052) (lf 811059) (lf 811059))) (node (node (lf 792721505079361672) (lf 1117009265149542484) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3154468903) (lf 1080963973643943990) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1130514567211335702) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986864223) (lf 747685504442744864) (lf 7986864223) (lf 7986864223))) (node (node (lf 118757994446996) (lf 1008911880116764700) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107986125593821334) (lf 1008918479602548800) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025195727) (lf 1130522265537675312) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 972881984525893674) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 1080973873275338796) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 1008922878454431820) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 91268592222216) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981870490002604060))))) (node (node (node (node (node (lf 90117) (lf 1080949681804935196) (lf 90117) (lf 90117)) (node (lf 10625612834976808796176) (lf 1008918478260371500) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747322053) (lf 9150566957436944203852) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243941) (lf 8781397851398063046664) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646729) (lf 125353654517818) (lf 1646729) (lf 1646729)) (node (lf 10847144912193109417990) (lf 9150539922645040398388) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336164282380) (lf 1080989269927788644) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007267) (lf 909804097522712588) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 126452897726550) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 1026943872557416502) (lf 62126769446959) (lf 62126769446959)) (node (lf 9002984002601856041108) (lf 1130494776270176282) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018097) (lf 10738073632) (lf 17249018097) (lf 17249018097))) (node (node (lf 32437539397651) (lf 109961632464924) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959767066) (lf 8855392024062220468288) (lf 3959767066) (lf 3959767066)) (node (lf 1008928926708908190) (lf 16845946950) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 8781541988576371720240) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 1080958477897957420) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 9150611975841031946284) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 1035951073825439828) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 972881982244192264) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 1080969473014235200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11812503688) (lf 1026919678201331764) (lf 11812503688) (lf 11812503688)) (node (lf 6376005711) (lf 1130496974085505032) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 972881983049498644) (lf 2007253) (lf 2007253))) (node (node (lf 46731190509573) (lf 136354475335800) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686353) (lf 15034023994) (lf 16174686353) (lf 16174686353)) (node (lf 189124053770326) (lf 1130500274231050272) (lf 189124053770326) (lf 189124053770326)) (node (lf 3350935) (lf 909831589339938852) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 1008926173768138780) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 532528) (lf 9150666030031676768320) (lf 532528) (lf 532528)) (node (lf 1859683) (lf 138003609010270) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 13288407110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 98965375500340) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 9150404814656219037748) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125705) (lf 119853881704534) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927727) (lf 7453178237092054122508) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187979) (lf 13422911594) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 7822284278442500816950) (lf 1417261) (lf 1417261)) (node (lf 62127843418129) (lf 1130496974353940492) (lf 62127843418129) (lf 62127843418129)) (node (lf 136356019617974) (lf 8191327228716233981974) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 99516339626117) (lf 1117024658043895920) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 7114244154) (lf 1482805) (lf 1482805)) (node (lf 51683154083866) (lf 1130525563267301412) (lf 51683154083866) (lf 51683154083866)) (node (lf 3293455) (lf 122056931524646) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 9150666010240467468316) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 119860189937750) (lf 5033730115) (lf 5033730115)) (node (lf 57181383442468) (lf 138003608223824) (lf 57181383442468) (lf 57181383442468)) (node (lf 3162463) (lf 909835989131280454) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 981884783653765174) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 109963243077684) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1026943874973335642) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303419363505) (lf 7453277316283856453644) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473609) (lf 123159530078215) (lf 3288473609) (lf 3288473609)) (node (lf 103915460010125) (lf 8486421108292781178934) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 1130525562193559572) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 111061009776666) (lf 2105589) (lf 2105589))) (node (node (lf 10134659209) (lf 7527091322972686172188) (lf 10134659209) (lf 10134659209)) (node (lf 531454995955236886) (lf 1117019159478976570) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15101305045) (lf 1130512369530224682) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 7453277332776530870314) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 7822284272944942678060) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 136354475868280) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391780423) (lf 675614716265152520) (lf 65428391780423) (lf 65428391780423)) (node (lf 100064886702087) (lf 130854635290728) (lf 100064886702087) (lf 100064886702087))))) (node (node (node (node (lf 286727) (lf 94567328596012) (lf 286727) (lf 286727)) (node (lf 1297071879269629968) (lf 9150503889449974857772) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 117111478853765) (lf 8855464088253328293964) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621357445551800420) (lf 7453250292487068925960) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 352267) (lf 136348502523962) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 98963160743988) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849485) (lf 1117019166458445926) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 855768601528057876) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 136348770959446) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 1117015865104990262) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775721031) (lf 138001461231642) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248952513) (lf 91270471270436) (lf 17248952513) (lf 17248952513))) (node (node (lf 50031738707987) (lf 1080973872201596956) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559197) (lf 1080969471202082880) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212065) (lf 16443441240) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260721) (lf 14497071192) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 864790093830291508) (lf 1597579) (lf 1597579)) (node (lf 8265006124671624773776) (lf 1080958476085968940) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768159698950) (lf 8486529211176512684116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080994217999302828) (lf 8191246156226359771144) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6346382602072256233604) (lf 116561655455828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438613270563) (lf 8855473082258443518004) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 138001461084168) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 6272586621870053474326) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 125353654567012) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 136352864600122) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 1130514567882424352) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 93469628776486) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1035951070067343388) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421857) (lf 1035940077903855692) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023779) (lf 138001997496390) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 122059347443786) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 1116991672963498036) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 123157382381620) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 126458870415446) (lf 110514207752328) (lf 110514207752328)) (node (lf 16108085478) (lf 855771899526119436) (lf 16108085478) (lf 16108085478))) (node (node (lf 1302667) (lf 136352864723064) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 918844287360794678) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884099088) (lf 1130512367516958732) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121139304) (lf 7453205266386399789082) (lf 8121139304) (lf 8121139304))) (node (node (lf 7822230220957683957892) (lf 7084324429206577840156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140413874196) (lf 1035947767908483130) (lf 29140413874196) (lf 29140413874196)) (node (lf 122610245066907) (lf 16443031590) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 999903582021730342) (lf 3227925) (lf 3227925))) (node (node (lf 103914386137229) (lf 7822230229749414133804) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570650179) (lf 13422641238) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260036) (lf 1103512765488545886) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 999910180702109770) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 1026920779927552054) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 1035937877538422836) (lf 15369347237) (lf 15369347237)) (node (lf 120410416439491) (lf 1117015867520909402) (lf 120410416439491) (lf 120410416439491)) (node (lf 1153054011731837104) (lf 9395896332) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5436219409) (lf 1026937272601968724) (lf 5436219409) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 8412670160794827784246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972369429) (lf 1130496975025029142) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007277) (lf 909831588668850202) (lf 2007277) (lf 2007277))) (node (node (lf 14563860617) (lf 8412535038512355262492) (lf 14563860617) (lf 14563860617)) (node (lf 105015642742935) (lf 954873085050912832) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 138000118644778) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 118758665027626) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 954873083708735532) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 1117018065336205412) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 84671522357256) (lf 131407143526567) (lf 131407143526567)) (node (lf 819740903416971292) (lf 1071965570347958342) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 548899) (lf 918828891312324652) (lf 548899) (lf 548899)) (node (lf 12953329823) (lf 9150539918246993887276) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311429) (lf 9150621000632472748108) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076801067) (lf 107761266884616) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1400971) (lf 109964048818240) (lf 1400971) (lf 1400971)) (node (lf 11208532105) (lf 8855419039062914973748) (lf 11208532105) (lf 11208532105)) (node (lf 990904631520952460) (lf 9150621013826612281444) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 87970862596116) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 119853881704455) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333661712) (lf 9150611981338590085174) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 47834326425623) (lf 137999044706330) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 8781415881189735350308) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 1008922875233206300) (lf 87421711769747) (lf 87421711769747)) (node (lf 864795044384964764) (lf 1026943873228505152) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709890961569) (lf 2007144) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227973) (lf 111063828348996) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 954862086377865268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 7527091336166825705524) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 8855473099850629562452) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856929839) (lf 81373255860236) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7527046286980775231620) (lf 15034024075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831861283) (lf 9150666023434607001652) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 1130525561388253192) (lf 13893198023) (lf 13893198023)) (node (lf 974935) (lf 108861718052886) (lf 974935) (lf 974935))) (node (node (lf 117108525670547) (lf 1117018061242564708) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840803) (lf 1117004865827602490) (lf 3959840803) (lf 3959840803)) (node (lf 15101272265) (lf 1130534359092019232) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 7305703377987562766374) (lf 3195149) (lf 3195149))) (node (node (lf 17594132414476) (lf 8486529180390187106332) (lf 17594132414476) (lf 17594132414476)) (node (lf 141300197630113) (lf 116561655021652) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1103512763877933126) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 14496366680) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 109963377696822) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 864790090273521716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1035953265466703958) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 7453223273088327909388) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695903) (lf 112159514869836) (lf 1695903) (lf 1695903)) (node (lf 26391299260428) (lf 123158725574710) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107603027) (lf 1130525561656688652) (lf 6107603027) (lf 6107603027)) (node (lf 140754200477940) (lf 7305658335394219212826) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10256777044238822162438) (lf 9150359765465805717532) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1098981675319574692) (lf 126458870415418) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956933029675162) (lf 1130512369261789222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 891803991053746214) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939724) (lf 900819992575393836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624713411) (lf 1026940575230492762) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820014244) (lf 6124949611188743929864) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342697) (lf 122058542137424) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1188959098322862084) (lf 1116992772475125814) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125906229502117) (lf 7822338320538517733428) (lf 125906229502117) (lf 125906229502117)) (node (lf 981896882577490058) (lf 1035947768177016922) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974931) (lf 882809989965053964) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 1080980466318344203) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 123157516828726) (lf 3288719403) (lf 3288719403)) (node (lf 46734747664404) (lf 138001461198870) (lf 46734747664404) (lf 46734747664404)) (node (lf 1941693) (lf 8781541976481743814682) (lf 1941693) (lf 1941693))) (node (node (lf 14563942537) (lf 864776894657544220) (lf 14563942537) (lf 14563942537)) (node (lf 855784546461073558) (lf 1035937878343729216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376054863) (lf 138001461411888) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 882809991978319914) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 1026930677746794540) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 131954818023530) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143297191) (lf 855771899257683976) (lf 131407143297191) (lf 131407143297191)) (lf 918820095219302428)))) (node (node (node (node (lf 1204357) (lf 123156846174252) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 1026943871886327852) (lf 15100813469) (lf 15100813469)) (node (lf 8412634141899923931268) (lf 1117009263874195540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 60480320782378) (lf 9127657480) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 24740957888517) (lf 981890281211904064) (lf 24740957888517) (lf 24740957888517)) (node (lf 11812520100) (lf 123157382774836) (lf 11812520100) (lf 11812520100)) (node (lf 1062970472097415308) (lf 1080990361923174502) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1728691) (lf 91269397528596) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465171) (lf 125359359090788) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 9150666024534118629430) (lf 132504104607917) (lf 132504104607917)) (node (lf 4353827965996922093590) (lf 1130534358689366042) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3252619) (lf 11006705700) (lf 3252619) (lf 3252619))) (node (node (lf 711654513434574986) (lf 123155771998236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12886466718) (lf 8855464081656258527296) (lf 12886466718) (lf 12886466718)) (node (lf 9445746397716005191840) (lf 138001864179780) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211591) (lf 111063962566726) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 123157383045172) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 1008906384169156660) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278150) (lf 9150666041026793046100) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449960551) (lf 5682272791614206427148) (lf 7449960551) (lf 7449960551))) (node (node (lf 385035) (lf 125357748478052) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 1080963973643714614) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1130488178260787212) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 122055857782806) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 1117019160754192486) (lf 14295474325) (lf 14295474325)) (node (lf 12148170899) (lf 1117009263874179130) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 138001461313572) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 108862791794726) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 8855473069064303984668) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231053472) (lf 1035944475950366804) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 57731139264549) (lf 1130525565817438282) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211609) (lf 891820491110137924) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221666949) (lf 954863182198259719) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 8486367063997741006900) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 1117019159478976598) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 93467883945996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 112159515033676) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 1080973873946427446) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107586627) (lf 1130500273425743892) (lf 6107586627) (lf 6107586627)) (node (lf 2105595) (lf 855777398023864346) (lf 2105595) (lf 2105595))) (node (node (lf 12282224791) (lf 900818891990007836) (lf 12282224791) (lf 12282224791)) (node (lf 1098981675319459988) (lf 1080989262411497530) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101305051) (lf 137999850209318) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 1071947978161913894) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 8412535047308448284716) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 125359359590500) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 6272568599774962565128) (lf 61029942616103) (lf 61029942616103)) (node (lf 3252619) (lf 118760007336024) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122437) (lf 116557561364538) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 8412670159695316156468) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1117012562409242714) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 972881982512627724) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 15033491542) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 1116992771199778870) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 137998776270870) (lf 119311307415701) (lf 119311307415701)) (node (lf 7919747166) (lf 12751994912) (lf 7919747166) (lf 7919747166))) (node (node (lf 118757323341960) (lf 8412580074508629049372) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220062870) (lf 9150503900445091135552) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025195679) (lf 1130525564072607792) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 104465013997610) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627843104918) (lf 1117002670294368300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571876035) (lf 8412670172889455689804) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 855775197792616456) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 123155772432412))))) (node (node (node (node (node (lf 155653) (lf 1116978478823964700) (lf 155653) (lf 155653)) (node (lf 1297054836638056464) (lf 8412634126500250615852) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907840344261) (lf 1026943874033811532) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 93467615510536) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 126453166161978) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 123157382610996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985633050636) (lf 1117018066946818148) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007251) (lf 8191327223218675843084) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 9329000534) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 1035951071812173878) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002017000365523092) (lf 1130496975293464602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 10738270240) (lf 17249018081) (lf 17249018081))) (node (node (lf 50029725442067) (lf 123158725361692) (lf 50029725442067) (lf 50029725442067)) (node (lf 32438948806682) (lf 9150539929242110165056) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160269275294) (lf 16845979722) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309867) (lf 13154893892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 1116987273641295879) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 1035922479409578028) (lf 15100813457) (lf 15100813457)) (node (lf 12027664488512300269574) (lf 123159530258516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676941) (lf 999903580008464392) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136398098442) (lf 1116998270033264704) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 8855464075059188760628) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1130500272620437512) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 999903580813770772) (lf 2007221) (lf 2007221))) (node (node (lf 46732801187861) (lf 136354475212811) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 125357748158522) (lf 132504104607889) (lf 132504104607889)) (node (lf 189124053770324) (lf 16845635616) (lf 189124053770324) (lf 189124053770324)) (node (lf 3178761) (lf 972881984123240484) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 8486484144393913319452) (lf 1286173) (lf 1286173)) (node (lf 532512) (lf 954875284611039308) (lf 532512) (lf 532512)) (node (lf 6913040483) (lf 16845881448) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 130855172161606) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 1080962875944468532) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 864790088797077556) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 1080983764853276758) (lf 119310502109321) (lf 119310502109321)) (node (lf 110620845065368920025317422) (lf 8781343810401557757964) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 131954818211952) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 1008911881861595190) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252525584) (lf 1130500272888872972) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2039929) (lf 6272613645666841002010) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 1117024658312331376) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140480991253) (lf 131948912230458) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033282596890) (lf 1130534359360454692) (lf 50033282596890) (lf 50033282596890)) (node (lf 3326223) (lf 11140923430) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682645) (lf 6715425585324827770924) (lf 121506840682645) (lf 121506840682645)) (node (lf 5570601027) (lf 15034024022) (lf 5570601027) (lf 5570601027)) (node (lf 55531914428452) (lf 134706147213392) (lf 55531914428452) (lf 55531914428452)) (node (lf 3211615) (lf 999907981678854214) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 123157516566535) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 981894682009878580) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813212455107) (lf 1035951074228093018) (lf 113813212455107) (lf 113813212455107)) (node (lf 140753663541484) (lf 12751831052) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5435957257) (lf 123159530496084) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 9150503894947532996662) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1130488178931875862) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 118757591285786) (lf 2105581) (lf 2105581))) (node (node (lf 14563860629) (lf 7822239228152575868956) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841255) (lf 131948912394298) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 1130514568553513002) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 8781442906086034505770) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 1008911881190506540) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1035953272043389028) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 8191029983444245594120) (lf 65428391780391) (lf 65428391780391)) (node (lf 136348770959367) (lf 1071964470836527172) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 548871) (lf 864785695783780396) (lf 548871) (lf 548871)) (node (lf 1297071879269613584) (lf 1008922876306948140) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 125907571875973) (lf 9150611993433217990732) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361843598311524) (lf 8191120055436793167880) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 614411) (lf 136347495383051) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 1080962874132316212) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 136354475212906) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 7453178241490100633620) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 123159933182042) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8486529194683838267446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 1130511268944838682) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248821441) (lf 855775199671664676) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 1117002669220626460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058221) (lf 1116998268757917760) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 16846094424) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 14899724382) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 109963243479092) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 1116987273641803820) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 8855464092651374805076) (lf 113812943986883) (lf 113812943986883)) (node (lf 1957999) (lf 8781541966586139164680) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 119860190339162) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58826892337187) (lf 9150620987438333214772) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989319) (lf 1130514566271811592) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 84672461881366) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925139) (lf 1080989264223535204) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 123158993141818) (lf 3959857203) (lf 3959857203)) (node (lf 14564368585) (lf 137999447359520) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 7305676356389798494246) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 123155772162076) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 112163608674380) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 1103503967784779846) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 13556842570) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 100064886734902) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338083) (lf 1116991671687921716) (lf 29140078338083) (lf 29140078338083)) (node (lf 972888033719779464) (lf 15033253974) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957436235982) (lf 7453205258689818394636) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695883) (lf 136352864600075) (lf 1695883) (lf 1695883)) (node (lf 26391299309604) (lf 954873084379824182) (lf 26391299309604) (lf 26391299309604)) (node (lf 1513271052884082704) (lf 1130514566540247052) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8121139288) (lf 7453223280784909303834) (lf 8121139288) (lf 8121139288))) (node (node (lf 1237015) (lf 900814493943431196) (lf 1237015) (lf 1237015)) (node (lf 3557064724) (lf 119853881704506) (lf 3557064724) (lf 3557064724)) (node (lf 122610245001371) (lf 16845684774) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 104464745562150) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 1008905284120641580) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6644392003) (lf 131954818023510) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820260004) (lf 1130534363252768862) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342687) (lf 111063425941578) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1630343) (lf 1035927979182309430) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 109963243241524) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 8486529214475047567450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140753663541424) (lf 118756651761676) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 9731940489) (lf 1035944471856726100) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486540) (lf 8486457137089800208438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 1130500273559961622) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 972881983452151834) (lf 2007261) (lf 2007261))) (node (node (lf 10805747849) (lf 819740901202378780) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322663) (lf 109964048384064) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 1130534359763107882) (lf 14832738461) (lf 14832738461)) (node (lf 3326241) (lf 122057199960106) (lf 3326241) (lf 3326241))) (node (node (lf 14966595743) (lf 109962706206764) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150469) (lf 126457259835494) (lf 55530505150469) (lf 55530505150469)) (node (lf 127008828350631) (lf 855768600722751496) (lf 127008828350631) (lf 127008828350631)) (node (lf 85771235573788) (lf 8781650087062056714310) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857688331354156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 123156845740076) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182341) (lf 1117004865827848268) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 108860778528776) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 918839886428602432) (lf 1663115) (lf 1663115)) (node (lf 11879637129) (lf 9150566944242804670516) (lf 11879637129) (lf 11879637129)) (node (lf 1062962225558880396) (lf 1080989262411546724) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056371) (lf 855771900062990356) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 119856096428122) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 9150620988537844842550) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 1103503964831989786) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 855780697229885476) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 8412670146501176623132) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372703) (lf 1035951072483262528) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441441) (lf 2056296) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260741) (lf 13153992772) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 98965375336500) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 7822239241346715402292) (lf 3422871587) (lf 3422871587)) (node (lf 927851487757353094) (lf 9150621005030519259220) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584211047) (lf 855765302456254476) (lf 7584211047) (lf 7584211047))) (node (node (lf 139275) (lf 125357748158471) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 109963377066038) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 137997836943368) (lf 14966972619) (lf 14966972619)) (node (lf 974903) (lf 111060741341206) (lf 974903) (lf 974903))) (node (node (lf 117110136283283) (lf 126453166194790) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840787) (lf 123159530078266) (lf 3959840787) (lf 3959840787)) (node (lf 16711950553) (lf 1130494776941264932) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 8781442903887011250214) (lf 3244301) (lf 3244301))) (node (node (lf 15944663597068) (lf 8855464061865049227292) (lf 15944663597068) (lf 15944663597068)) (node (lf 869299194305052832) (lf 981901280421822548) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1035953273856082082) (lf 1130534361642156102) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260753) (lf 14899019870) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074117765) (lf 109963377033227) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 8043645206227906461748) (lf 55528894275589) (lf 55528894275589)) (node (lf 50032947060803) (lf 1080989262411497558) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974385) (lf 91268860657676) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321723526) (lf 981896878281670732) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 97318390292645) (lf 1026930678417883190) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 1103512759985618956) (lf 5704933443) (lf 5704933443)) (node (lf 136905708437720) (lf 747682205907861530) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84023517546408279781031942) (lf 6715425576528734748700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098981675319574676) (lf 15033253946) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956933029609626) (lf 1130514568285077542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 8781541983078813581350) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 7527091331768779194412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 1035947774485250138) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455)) (node (lf 3162479) (lf 12751536208) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1188959098322862084) (lf 105562444922938) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905692565637) (lf 918833285802065972) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 8855473103149164445786) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 891817189219811340) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 1080980468130512980) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 1026920777310191670) (lf 3288719399) (lf 3288719399)) (node (lf 48384216432660) (lf 1130511268676403222) (lf 48384216432660) (lf 48384216432660)) (node (lf 1810621) (lf 8191327230915257237530) (lf 1810621) (lf 1810621))) (node (node (lf 87970997764232) (lf 123155771768860) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107989974220161190) (lf 109964048547904) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376054815) (lf 1130514568956166192) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 891817191233077290) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 1035937877001551916) (lf 12819095703) (lf 12819095703)) (node (lf 11953940565910645915652) (lf 136352864600170) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805189808295) (lf 720650712538939400) (lf 135805189808295) (lf 135805189808295)) (lf 954848892238331932)))) (node (node (node (node (lf 1335429) (lf 1026915282369413164) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 1117015864433901612) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 1008926177526235220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830449360938) (lf 130851011411976) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 42334217805837) (lf 1026926277485690944) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768164659336) (lf 1080987067951743028) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 1117019159479009382) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 6494019607249497178132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46731190509587) (lf 126458870718566) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030833297) (lf 1116998268757737530) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 1130493677161185312) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 130852890460196) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 1035913683047989276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935550622) (lf 9150611986836148224064) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214564941984) (lf 138001998397510) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227975) (lf 13288210502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 1026919680415924276) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 8412535051706494795828) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 123159932780630) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960527) (lf 6272586616372495335436) (lf 7449960527) (lf 7449960527))) (node (node (lf 385055) (lf 126457260073062) (lf 385055) (lf 385055)) (node (lf 11544125578) (lf 1116992771199549494) (lf 11544125578) (lf 11544125578)) (node (lf 16040845519) (lf 1130491476795719692) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 10067181590) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 131948912394247) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 119852807929914) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 1130512369127571492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 111061815083046) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638235) (lf 9150620974244193681436) (lf 103914654638235) (lf 103914654638235)) (node (lf 1153027620096835744) (lf 116561655185492) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 55531981545509) (lf 138002266128458) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227993) (lf 999906882167226436) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221798021) (lf 954863182198259723) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 8855301945472603127860) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 131948912394326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 855777397084340236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1080976070084001868) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511141) (lf 1117002670965456950) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586579) (lf 138001461182484) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 855780696558796826) (lf 2056429) (lf 2056429))) (node (node (lf 100615985488019) (lf 1008905283046899740) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 1117018059967332410) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1130500274902138922) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 8781650069469870669862) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 9150404810258172526636) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 126458871218278) (lf 15235342531) (lf 15235342531)) (node (lf 65427989127239) (lf 82472499068936) (lf 65427989127239) (lf 65427989127239)) (node (lf 3187075) (lf 1071975471321563224) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13490004101) (lf 9328836666) (lf 13490004101) (lf 13490004101)) (node (lf 10846928735012479320070) (lf 8486457135990288580660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 9150666044325327929434) (lf 42336231399437) (lf 42336231399437)) (node (lf 64877763379250) (lf 999903580276899852) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1543675923) (lf 15033090059) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 1008926175512969270) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 1130525562327777302) (lf 121510330671253) (lf 121510330671253)) (node (lf 966766) (lf 107762877497376) (lf 966766) (lf 966766))) (node (node (lf 118757994446984) (lf 864776897476165660) (lf 118757994446984) (lf 118757994446984)) (node (lf 32439015923739) (lf 1008922877649125440) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 2056382) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309863) (lf 1071961176328224810) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 7822338316140471222316) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 8855392030659290234956) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108012517094375590) (lf 7305658325498614562824) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 286725) (lf 810742500255236140) (lf 286725) (lf 286725)) (node (lf 1297071879269629980) (lf 8486421102795223040044) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 112713432342661) (lf 1117015866581385292) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642343) (lf 855777396815904776) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 106507) (lf 9329000506) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 1026919677798563892) (lf 12282290339) (lf 12282290339)) (node (lf 121509793849541) (lf 126458870448230) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 6272586620770541846548) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 131950724382806) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 123157516992566) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834291348) (lf 1130500273828397082) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249018049) (lf 130852622024736) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738724379) (lf 1026930676673052700) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 123158187917376) (lf 12953559221) (lf 12953559221)) (node (lf 122610177917086) (lf 2007120) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178801) (lf 13289111622) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 1204363) (lf 1204363)) (node (lf 15101075617) (lf 8855473077860397006892) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 1080987070099226708) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 1071961174046523400) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 112163608944716) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 9150611980239078457396) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 16442785800) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1071961174851829780) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 136354475368568) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080969475564863632) (lf 126457259802682) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709622493385) (lf 138001461280800) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 104464611344420) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 9150566931048665137180) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362469408) (lf 123158994157644) (lf 4362469408) (lf 4362469408)) (node (lf 7181475939) (lf 138004682752110) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 13556645962) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 1116991672695062580) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 109963242848308) (lf 15235113123) (lf 15235113123)) (node (lf 118760746303684) (lf 1117012562409111638) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507192058063) (lf 6272613637970259607564) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302673) (lf 131954818244720) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 8412580088802280210486) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 16845471756) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 66528440295513) (lf 87971265249306) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117110136348821) (lf 6641602571436743295004) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557179428) (lf 136347495612474) (lf 3557179428) (lf 3557179428)) (node (lf 122610379350219) (lf 1130496976098770982) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178773) (lf 130853024677926) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638221) (lf 7084360466799689891884) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 125357748158550) (lf 5033746499) (lf 5033746499)) (node (lf 57181383196708) (lf 138004682096720) (lf 57181383196708) (lf 57181383196708)) (node (lf 3244383) (lf 108864402686022) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122439) (lf 123157517230134) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 123158725558324) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 123159932911706) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011731837104) (lf 107761535320076) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288604689) (lf 123159530078219) (lf 3288604689) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 954863182332723254) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 1130491477466808342) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 122056126218266) (lf 2105565) (lf 2105565))) (node (node (lf 10805764233) (lf 819740899860201500) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841239) (lf 136347495776314) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 138000118448170) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 12752076842) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 9150449846254446313516) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 125357748207716) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 6125012661583527231496) (lf 61029808136231) (lf 61029808136231)) (node (lf 774704907143184412) (lf 909835983359918150) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 286739) (lf 109962706640940) (lf 286739) (lf 286739)) (node (lf 10805829789) (lf 8412670155297269645356) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 1035940071595622476) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361844068098150) (lf 8781415865796572561416) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1155211) (lf 136348770959418) (lf 1155211) (lf 1155211)) (node (lf 1035927981061849222) (lf 1116991671688151092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 1117024664016584816) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 8781343814799604269076) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1026940571136852058) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 1026920777712959542) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 1130512368456482842) (lf 48934106488855) (lf 48934106488855)) (node (lf 1157561459784024256) (lf 93469494558756) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85232590831888008332066826) (lf 8486421093999130017820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058205) (lf 1008926176184057920) (lf 12685058205) (lf 12685058205)) (node (lf 123710025179297) (lf 16443490398) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178821) (lf 1556584) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 109963243511860) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 9150666019036560490540) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 9150611997831264501844) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929895) (lf 8191327221019652587528) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046280383705464964) (lf 15034023943) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 1080962874132480052) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 137997836746760) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 91269531746326) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 1117018059967332359) (lf 14295408787) (lf 14295408787)) (node (lf 3557187603) (lf 1035940071326974010) (lf 3557187603) (lf 3557187603)) (node (lf 16711885013) (lf 1103503965234642976) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 8781415882289246978086) (lf 3326217) (lf 3326217))) (node (node (lf 144131132739452940) (lf 1080987066341130268) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 141300197744817) (lf 1080976074177642572) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 1130525565549002822) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 852048) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 864791193341919286) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 900825490670485556) (lf 55528894275619) (lf 55528894275619)) (node (lf 118760746303624) (lf 131956428636246) (lf 118760746303624) (lf 118760746303624)) (node (lf 16108085454) (lf 855774098549407756) (lf 16108085454) (lf 16108085454))) (node (node (lf 1302663) (lf 136352864755832) (lf 1302663) (lf 1302663)) (node (lf 26391299309580) (lf 109963377295414) (lf 26391299309580) (lf 26391299309580)) (node (lf 1728595) (lf 137998105182220) (lf 1728595) (lf 1728595)) (node (lf 8121024600) (lf 91269800181786) (lf 8121024600) (lf 8121024600))) (node (node (lf 10256632915856606773254) (lf 7822194192156302082076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 1117012562409111610) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 138001461329958) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 1071961176059789350) (lf 3162391) (lf 3162391))) (node (node (lf 8117288054694580748428) (lf 9150395803058917769260) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3615931174303144902723) (lf 136352864600150) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 1099004218327990436) (lf 134706147213416) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211625) (lf 1071967774740168778) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 100064887128118) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 1080973873812209716) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 8855464095949909688410) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140753663525040) (lf 9396092940) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10805715085) (lf 116557561544788) (lf 10805715085) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 954863183674900534) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48384216547396) (lf 16442900502) (lf 48384216547396) (lf 48384216547396)) (node (lf 2007229) (lf 999903581216423962) (lf 2007229) (lf 2007229))) (node (node (lf 14563942549) (lf 8855256896282189807644) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322647) (lf 123158725656640) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 16443113520) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 11409358890) (lf 3178789) (lf 3178789))) (node (node (lf 10671579287) (lf 981894681473007660) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 1080990367828803686) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941383) (lf 7305604282303086018568) (lf 135805726941383) (lf 135805726941383)) (node (lf 864776899690758172) (lf 1071967769371410506) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 1106053) (lf 94567328825388) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 1116987273641639980) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167502018) (lf 9150666036628746534988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 60480320979018) (lf 111059801817096) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1155085) (lf 954868683447631936) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 1026943872423198772) (lf 11879620745) (lf 11879620745)) (node (lf 1062970472097464460) (lf 1117018059967381604) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859795) (lf 7453205263087864905748) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1080983766665396314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 1080963973644107830) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 1130525562596212762) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 12752027684) (lf 3219847) (lf 3219847))) (node (node (lf 120407060603027) (lf 8855392004271011168284) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935550622) (lf 1117015865776078912) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214564942040) (lf 16443621486) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342661) (lf 13154189380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 981883684142137396) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 819754093999734836) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1080980466318524500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897071) (lf 7453151215494289850380) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 139271) (lf 125357748445284) (lf 139271) (lf 139271)) (node (lf 90068884478223274941366282) (lf 954863182198292534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1103512759717183496) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 10066984982) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 1080990363735162982) (lf 10537312389) (lf 10537312389)) (node (lf 12282405043) (lf 1026937269984591930) (lf 12282405043) (lf 12282405043)) (node (lf 16711885001) (lf 1130500274499485732) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 12752044070) (lf 3260685) (lf 3260685))) (node (node (lf 17594132365324) (lf 9150611967044938924060) (lf 17594132365324) (lf 17594132365324)) (node (lf 1153027620231151792) (lf 123159531028564) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 138002265931850) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 130856782774366) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 109963377729590) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 1008911881727377460) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829040083011) (lf 1117018059967332438) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856913489) (lf 7305658327697637818380) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 123158993657932) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1035937877672640566) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933395) (lf 1130491477332590612) (lf 5704933395) (lf 5704933395)) (node (lf 140754200461528) (lf 8781397861293667696666) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10671546515) (lf 810733698726395932) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 131956428636218) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 137999850012710) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 909818391173873702) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615890572) (lf 7822239236948668891180) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235326147) (lf 1080983770759037018) (lf 15235326147) (lf 15235326147)) (node (lf 57731273482311) (lf 8781280757807751200776) (lf 57731273482311) (lf 57731273482311)) (node (lf 3244399) (lf 130854635290704) (lf 3244399) (lf 3244399)))) (node (node (node (lf 145136138895364) (lf 13422911546) (lf 145136138895364) (lf 145136138895364)) (node (lf 125906229436549) (lf 9150503893848021368884) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 9150621008329054142554) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 909831587729326092) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 1117009264881107028) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 1035927976699150390) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 1130512368188047382) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445858999802391134396) (lf 91270202834976) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 972865490509791368) (lf 1116978477548388380) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1107989974220161174) (lf 1117002671636545600) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12913148743045081579550) (lf 138000521101360) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211559) (lf 909831589742592042) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 109962706370604) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 1117024662405972080) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846534) (lf 6272640657369000624136) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 85771235803164)))) (node (node (node (node (lf 1597573) (lf 1035922481624170540) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 8486529189186280128556) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 9150566961834990714964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177957) (lf 909831587460890632) (lf 16175177957) (lf 16175177957))) (node (node (lf 80999653353768227677749252) (lf 1035933476740448320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11141415048) (lf 1117015864970772532) (lf 11141415048) (lf 11141415048)) (node (lf 5436465227) (lf 9150666050922397696102) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7453277320681902964756) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122323) (lf 15033524330) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460881) (lf 116561655005242) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 1130494776672829472) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 882809991575666724) (lf 3293443) (lf 3293443))) (node (node (lf 981871590655615114) (lf 1080949679992782876) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819284126) (lf 9150620994035402981440) (lf 12819284126) (lf 12819284126)) (node (lf 1153045214564909216) (lf 138002266832970) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260743) (lf 118760544075846) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 1035926879670681652) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 819754095341912116) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 1026940568519524438) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960495) (lf 84671790792716) (lf 7449960495) (lf 7449960495))) (node (node (lf 647215) (lf 126457260105830) (lf 647215) (lf 647215)) (node (lf 94569476931722) (lf 900825490804703286) (lf 94569476931722) (lf 94569476931722)) (node (lf 1071978770998051014) (lf 1130493675819008012) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 130851950936086) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 131950724382826) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 15033090106) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1130514568150859812) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 11140726822) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 1080949679992946716) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1080980472224153684) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1130534361910591562) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277145) (lf 107764891058244) (lf 3277145) (lf 3277145)))) (node (node (node (lf 73735) (lf 954863185889493046) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 9150449850652492824628) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 136347495776342) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129789796432) (lf 7453250294686092181516) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 5435957261) (lf 1117004867103031372) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 7822338321638029361206) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1130512368053829652) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 8781442897289941483546) (lf 2056413) (lf 2056413))) (node (node (lf 819742003734659206) (lf 7084369465202851627036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 64874877435942) (lf 126450951569466) (lf 64874877435942) (lf 64874877435942)) (node (lf 14832853197) (lf 16845717546) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 96768432144426) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 1116987273641410604) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 15034024042) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 7231799291609604079624) (lf 57731273252903) (lf 57731273252903)) (node (lf 3219847) (lf 122058542219358) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1187977) (lf 119856096297018) (lf 1187977) (lf 1187977)) (node (lf 10847144907794593103878) (lf 954862084163272756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 1035953273654001764) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 1071961174314958860) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 15033524310) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8412697182392592056374) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 1130491477735243802) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 966750) (lf 108862389141536) (lf 966750) (lf 966750))) (node (node (lf 118757994430600) (lf 9150449837458353291292) (lf 118757994430600) (lf 118757994430600)) (node (lf 3959832618) (lf 8412670166292385923136) (lf 3959832618) (lf 3959832618)) (node (lf 1008928926708908190) (lf 16845930564) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 8781541985277836836906) (lf 3162411) (lf 3162411))) (node (node (lf 35736342749213) (lf 918828887755554860) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311491) (lf 9150539935839179931724) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720617126) (lf 7453232278088559411208) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1035913685531148316))))))
set_option maxRecDepth 524288 in
private def p38430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df438987210e4a1e848725101801643fc87986890d2218040fa8a271b3244046b851038e7e0302880c6dd0db619ac87e50ff811e0af416c8298a1fb32bc17b86d91a3a34146b18d67194612bc32d8c7516c2062487dc0c10e761cfc389871b0e4a1e74872d0e500e943e63ed879ca1e307d4513839b073e0e841ae83110f0e1c4c39d877501820a0c87850f78efa1f2c3d050f599362d84157830ea1e7018c0328d52a1e3062468150ef845a0b02876c23304fd43ae37086db0d2a1a241bc83bd0731438601682c0a1a3018c13e908b045a0b046ae4d23a186348a844c615078e14f42314a2781224222186c6d90b0d002e6cc830d217a438400581d9073e0a2c6b88cc7058e1b7436d866b219e289c31d8a2a80173664870830d217a425c03590d103d60e6c1cf836b051635c466383a10db20b1c005849d094a12c487580d50452160c6e150eb904218ec40f50d18dc21b6c1de839907360dac0fc8d7105f6022c66382c701ba364467884b100c2030439d87130f0e4342005c08b058e037400550e3a07236ba870c30d217a425c6af4cd981f6040c8398d048d2701c4002814e861b3364047823f1b321b8436d830d03b207e40fa81f103d60ef41cc835d052633c46b88d1d0d25437e3ed8752a1ab145467850798ea61f563ed873e8d2732a403082f701c6342486a81030e8240b40a7430da0f23364047823f00d6366437086db07360e7c06a83a1077a0dac86186930586127436e86db0db2438c05c80bd21be438418687870e261f5487484b9096a19ac87581e119f633e432d861516ca062463c50eb9a263444687865b0c2a19142ec8d18a1d3439c68b81e519c9439e0f081e319f9438e8718d70a1cb002421350e39a3a12740058293195d002e17b86d9061a421c3c3800b00c201943898ceb19ee1dfc81c82b70c2a33e268ec08901163412657c0eb01c632ba349c23700aa023c37086dd0d2a1a4c3488681015e434c1aa811704f240ac1ff85ca99b3023c11f806b1b321b8436d8cd907360e7c1d0836b20f20ef406a90c31a3a357c6788d711a120bec0f08089093a018484380eb1b11438668381e119d9437e68281e119d534766b88d1d1a71434e04781c3210134761628d5e99d31f743a74cd98dc21b74047823f05d2366406381d903f207d40f881eb1abe022c17d90d31a6e33a46808d1d1a86039c25890dd011e06940d380ab00a63362869d0d31ae1437603090aca1b701c486cc0c12107420c39250d39b32023c11f8d5f03d607d40fc81d9058a434c07380eb1a59435e28a8154a1a70bec04590d30f0e1c4c39d90d599e2364403084b10181434e17d90d1861e433e32d8d888ec31f643b050cd87320e7c0f583bca0f31b8436d80c701de41e211fc23f058110ae2ea842aa1970c541cd50c985ea018c06090870e7e0e8438d83990ef20d7413e50c787420d741cc509da13a1dd2862c1e1029d430e0dd90b0a06f0c3481b827ca1831f743ba50bf8fbe1d7285ec6e10dba0bb417890bb812608e416050b9896a161a85bc7dd0f3142d63d784c4a15307ac1d6839a831b0634854875a8fdb1b8436f808f0122074c40082af0fd942ce1cd80d50742127410180c121061d92858c6d9215f02440cf507b8d2a1a24034806b06f241ea856c0c121571cec854c7130eca0812839c1f120e5429e38d872900f142960028070a1471d543ec877aa143053c038909f8e9e42763ee8724a1371d9c84cc7df0e91425e04982bca04b025481250958e421df2849c5a70c2d42460748202a11f1df406087210e85422636c9088a11b0244844508b846609f2844c10d0345421e186908581821e1c841c7dd0e75420602980aaa0ff1b6425684a920fb36d481c8dbea0f7033c1cf5079877a0e6a83bc6b10df941d61378c10a0e71b64838c091034541be25c8586a0db1aa4365506b8d521bf2834c6b50df9419e32980d30735419636e86db20c70c8433750618d46100c2b484fe84870904121869ca0bf1aa437f50598d4a416282ec2ff0745416e26884f0a0b30cdc1aa505783f20e6a82ac69f0e061b4a368c69f0e061b4236ac69f0da9414e8148032a0a31acc37f504f842e04ec0e8504d829a05da825c6b50dfd4126041844ea08f044c34e50458d3e1b42821c2210b410c9619280d489bb134c26e83f1002a1e3c3ee8710a0831a842e586f109fd40fe35a835ea07b1344277503b803600bc20c458187b2160281cc09509660f6423a4c118d4a0e1c1a94c0b9816304430186091825304660b86051821302e6068c0b0c0e302236bc7050dad40de3ba87dd0f0d40d625c81f70afd40ce0368434a063002400280010942143c2128151205f1e7c816c7d90ea940ae06680d1006540a611d823d0d39409e03684b30869409625a8474a0471994810c4bd01a9407e2b28496a03b07b42bf501b8e0e1b5a80cc6bd0da9405e24f84c88f871f743e150158aca126a809c0c5019e08aa808c5310dad403e34f86d6a01b03dc193500b8fba1eba130c12d04c200ca2c0c095096611b22bec6a504de174a13bc58101a615f2132c27704ca00ca804c56d0ded401e22c8540a00b116430d50038aca1bda800c4590a893ffe08a819c9ffb309c28f8c4e9ff71abc3664ff989c2138c0194ff78d9a19d41a34ff58a5a29ba7e2c33106fd3d2e7f08fc50bce3d2a7f9c23f051d) (ReplayFast.packedGroup 6 0x402e06084cb20161cea8aac093047d454e0d281a90c7a331a16ac09305aa0afa8a8d0cf0405453e34886892265453602f80d9013e01cc8a5d0850e694526081814ea28f07c41cd4c0998da1164604514581160ad28a1ca270d2a1a240ba907306ed450602f80e103ba080c0a7913fa1be1da289ec7b70f1a1ce231ec08f01e20b7c31e513b844e1682841d08300e544e66859137944e33ca89accf1224f289c68450cd865a0d220cfc19f1af935c623a8d9e94571b6c36e90cc944b0b046b0419f9ae2067c34a86891afa3424513874903e20e6c1bc831506420a2c515864b224e2892899c5f90bfa44c625d864e833f1a54344819f226235f46848a270e9207c41cd837906420a2c5b28b5f0c96449a898cd711af9192632a8648a25f19543254d719a12435c6b8512d9b62367a895cd9f0956369a655c09105791d260f8839e8d0308b415f42a7807a01d20cfc38107060cd4198832d054e1d2434082c31a1632ac8958cc9144e33cc076910f0376349c0ee912519ba01840a7874f0eaa1f743ec87470ef6067c84580451a9e0a4c69d512b85920b1c69d82971ae51d263408d0b2256349c0f390c3199203643a4512b81c21d22513c1ef144d1d26894805f058601c439287270fba1f7c3ba87492116353c0cf8cc905920b1c69d82911ae5067e04886d9224a337409381a5033e0684063801b0155449604886d9224944a604886d9006e00e46648cdd224b041c0df81a08d031a046844aa9895a12a42518db11a211a0637086df0db202440f89073033e435c1cd8681012e075c8548d708d0307c451390730dc21a0434a8689224a0c841cf835506f20a2c557864b1552449e31a8d98a24b07c437086db198a430c1de50d783e2289c34a868905fe0c241cf839b21ae0de2891c3310701434e07790d2a2431d243ef8726a23f0cb41c0511d9a0a1854688511b8db61b7425e90cd8cde193a833c2ff0dc21b6c866906705fe1b8434a86890db60de40fa839b077a059c15051198d221a242fe8652a22f0bcc17a8d46a22b0bfc1505113897a160a833c2ff06121b8436d9067077a07ac1cf90d7851641943254cd980c235a46b18cd903ca435a833c3990516419a6a9c4ad0952354a888c0ed221d41ce0839072a103031c0659080a21334ac0ee8cf8a20b0cb41a34d5b9ab633940ed8ce6a203076469081db03ba34145138cea8eff1f743bf50ff806e01c287ac6d91aca40e46b150c981260af416082c3045a4322879c0c121d71f5484550cf8ed242163ed87288e27018c3894d539aaa40e46a9471780c2030483c815486130c2400587169b7b034c1cf4db18db240e46d54d5b83ba078467f47178c8a43aa389c03900e1191634a868903d60de41cf43098016191418445e59aaa179c6d443098612002c2f287130e2e355268cc7df0e6532be842830e8e2f002c6cc86d92072354c2ec8d5a8e27366418485e50db2176c38990391b791c4e6cc85e70bb636c22f2c1f5144e0c240058d990bca340c2ed8d188bcb366438981f50612002c2f286150e2e356464d8d530e37178c37f45e59b320c242f2871b0dfd328e6d58c9b1b851c6e1848d990e26185438bc6dd0db61b6429e86350cce31e2389c1f5144e34741848d991ae20bdc00586d91a8e341403185e71ac640e464d8ca31aca35a425581e30a7a030439d873d0e7e1c4c38b871b0f0e1e9c3bc8caf04fa0d741cc83a10c6a0c42657c6d90bce358c81c8d650956004c31d84628c7b0154055430983ea289c6cc8d7105ee002c36c863d2072326c18486451a8e35a46828d6509620234651806303ea326c6b481e3195e0304843873f07421c6c1cc877906ba0a0a651c0e701c634840b38ca2995f07d464d8d6903c602340318a27058632bc06080d701c603746518cc32212443a657c0630e7e1c6c3bc82830faf0d741cf464581260af4160825b05350c260fa863d1936289c6cc8d7105ee002c18486450c2a244c68187d71ab1244e0458063046643b415b87770fbe1e023ebcd99001635c431e81f50612191430a86d90d221a2429e85f918e5191604581f519361b6481c8a271a2235546dd81e3046612c486480e701c634ac0b38cac8613022c64d86d92072289c17b86450cb6196418487d71a2235546dd81e300c643b4258908e8fab1f543bc47d78db218546e187d700c6433c48947d78956370c04587d70e361de48768d5a927b08841de47d78e7e03040f18d128c8b326c51382f7195e12ac30a86450fae1c6c3bc893d1ab243c603190ec927b1b7436d86670db224f463c90ed219f14f46814caf8116326c36c9039144e0bdc6888d551b76018c87684b103c61de438d873f018203ac6db4c9b89720c3231ed0ff001643cc34486910c0207d45138d991ae20bdc36e86db0c7a340c87687750e261e1c3358d1301d6196c87a463d8dba43fc045800b21e61a2434886011b3235c436d866b219e07d451382f70db2442c64d8c7516c2442431e8caf21e143fe00590f31b3235c417b911121fe351c6b18ca3095e038c8809105198544068889100a1ff024c15e90ff217944460fa86e10db60e6c0b383bca21f023c02580aaa21b18c45af510b8db231d45b081871375442637086df02ce441e0b181d0a20b00dc390807504fe1c9400987130f32109a872c4ab095e36a2391c7a301821c8c3a247218eea)) (q (ReplayFast.packedGroup 6 0x132c3d987db0f3a109c1df83c71ae143ee84287b2a1db017c872c51502a240bc21450e380be43ea322c4ab0db2191425884af03da42aa850d0391b751be637c837d0cf910ae0ec912d01821cfc3ed879d0db2367c215903906ba36746a9c5150e2d34e603c91551ac223f468e80d30196017c36c803b0462005415b83bf0c2a35c2681c07901a64284327800b1af933fe8728db5094e36fa554cda303ee33ca512c73b01811cb600380748d2745c46b0407980f207a43498d1f01c223f4681808921c6076402f8d391ab2354c060873b0fba1ebc0698a250c9e19542658d568d27438c0698a250ca6175403c81e91a7223f402f86931a2e34c404480e10e5a034c32986d90d221a242fe8dc32072127c6dd472d83b2030439f87db0ef2032c84790ed0e591a4e87180d3144a194c2ea807903d223f40ec80cb00be1b643498cff01c22aa48a982c1006208b423a908f011a34428a9cd1d1a0a08cc8474693a1c6034c51286530baa01e40f481d900be1b6404491530d26459c84784a9095a4572349c0cb045a08cc34951538112438c0698a250ca617540ec80cb00be1b64348868901c217f4211903922a608b40038233058243d425490daa2a7423c2519137895236da871c0d3144a193c03c81f5019644dc17a82f91ac2438c6b9513780f207d46a750e386320af2512c07903ea289486ccda705fa353a512c07903ea369c03c81f51a7228946d150aba1c636ea512d0ab00f207d486c91371a9e454c0fa8a24a2a712c40ec805f011207d484785e70baa034c06780cb1b3a35841608031087944de03c81f511fa342a86cc07903ea23f468590ab00f2032c36c80d303ea12c40ec805f0112030439e87df0f4e436423884770e761f743d784c51b41436604484b10db2367c29e8615169a118c6a8c37d0df23542855c07903d245a2847d08f04fd01e603c8cf09aa30f2c1e6867c9a7301e40fb81f919e5191636c84ab095e457203ccd7d029a01e43228d248d270b0469042a783da07e4693427d85860ad203cc079054e353436d827d06ba0e6437081fd077a07e407081d91b22354469c86930e521f6c3b4820a9aa323f4684808901c2076402f82d522a6357c85582f90182128c25484ad1b623612349c05f1aa10a9e03c82a71a9d0636081808903190a9e89b88fd1a16022451280e103b2031c065805f1b4210d401a8037007600f46648d3b1b3602ac056863d058612246b98d9f05ea127c843407981c223f40ec80c70196017c1d082a706ba0e643498d0b011244dc5128da1086a00d401b803b007a332469d8d9b015a18f42448d731b3e0bd424f90d900f110d647e8d0b020602240fe814d03f6038406980cf0196017c36f86d90db601cc39287dd0e2200541df847504ee367c2d083c3078e366c6ce843f08692896065822d0466289289bc0e103b20694892c2050ed243fe3ed87291a0303843a7c05f00f11a4e1d082a706ba0e646a742a781c223f40ec805f054e09f4681808922921d3c3aa87dd0fb21c943a086930182340483fcd351aa300ec0384d0181c2031c065805f00e200d401b8cc10c7a02ac6a482d9222d1a4e6a9907e84fb038447e81d922ca3544683827d1a020b548928d0484fb038447e81d901a6017c117827d0d260bf43e58d1b0efa45aa6a8c1d922ca3544070805f22921d3c3ee8725226e43fc662516581c20bd413e513780be07648a487550fb21dec3a787dd0e4a0384069913704fa01c417e8007007645948b5c2810baa194a8b2cd6d05aa351289bc1d901c2449617c827c854f0a9c37086df03fa23f40e98d5180be07646a891490e9e1f7439287550fb21dec07081d901a6017c13e807105ea0be417e8007007634dc14091590baa194c6b64d5181c223f40ec827d05ea0be468391591a090a9e37086df03fa23f40e981a501c2076406980cb00be1b646818089020645243a787530fba1f6c392875f031e44946aa847109120a9c6a851258a7a41fe6ac81f91a9d23f60f891251a9e44dc0f381f301a645548b288fd20fe45aa47ec6df0db6022c04690f50a2a167447e516ba2aa07c46b081f1225245aa8b9c05f21b545c61798d72a2d7459489b8181033e079c0f981f103b2034c02f86df0db645ac8b680c105f60ac46d386530be616746ce916f8a2a2cfa8b6c05f210545ae0f3916981c2459e0728d2ca2cb07cc0f88da2a2c7034c25384ab1b5e37348b0c5f30ca5457e02f82a69aa71b646a9507f8962128c256907f21df194c2f98daaa1431b6c36e866e8eaf034c065805f0db234fc81c84750eae34f2215c0d3019e032c36c8d9f207211d46ce8031077e1454215828e8eaf0efc28a842484fb017c34987cb0efa09f4007800721411cb68778d688d27017c39687570d251f56258907e85071f54141515d9a5640e46945125a24a44de0f89136a24b079c0f880cb00be1b648948d2701c201c439287270fba1f7c39d874f0e66449405d82f505f235cc6b08cab22b20b041618cc9005a027c0d281a0a24b07c40f38d2701c207cc6d181d900be1b648928cdd01fa054428a8d9d2072367c04684a9018144960f881e71a4e03840f98da303b2017c8928cc9010e0304896c4a9094612b489647858f961e128adc1f506e934de69b90bb1ab90b5611c82d48f271f6c3c947a38f1a1e8a8acc08f05ae0af28abc73d0181) (q (ReplayFast.packedGroup 6 0x337e3ee85d50f0e337c325472d86d645243964cff81c603646624cf581821cec3ee87af098d338e83d832491fb23f46c84cdf8caa0c4247ec6dd11fa025436c84b708e21b7c23a83d30936009403c80d501e228aa47ec53d1b091e066e18089093e1e046b482f921e51e066e1849f0112024c15e90c9062a35ea322c0ef01a909f669f818d818200ec841418381ca368203cc07901ca060c0f58da0830745a403cc07911fa034c36c8183031a343c81c916122a50636322878103f2060c36c818d04fa40e4895427d9b6a33fc2528db0831b09f432280d300f2060c3c081f9056a063447e91551a3a076402f86d901821cec39e87dd0fbe1c943d38da71b3a40e46cf8ce108c509f613e87808c8b034c03c878122c219123c0c07922aa1e0467a8d9905f6357a3c0ccf500f2060c6718d9919be1e0436c903911fa01e48aa8d1d03b2017c060873d0fbe1e9c39d87dd0e4a063467984631b0933ce02f8ce1801201d266fc1831b051e0603c8757a2aa357a21ac745018106360c1818d03d607b421a472d99fa14f467c418d830601e406986d90eae07e415a818d0c8a40e48b0912a8c8b07e40c18d9c856b33dc17d8d9d22c2369a0c6c8fd00f2455468e81d900be03043ab818d0e761f743b281f903b20814693427d83f234320c6c187031a02fc13e82b50c8a34ca15ac07922aa060c39680bf030e069468188fd1a3a017c0d381a90f0212942558db119c2333431e90811a7e0b0c01d8231056a1e0c3ed872900e51e06554849f1b8d1cb687a84ab1ad909f60c18d0311fa01e48aa8d1d01a6017c8b08d6304fa429c3c1418d8eae07e403c915519e644b43ab81f919e6061c0c18d0311fa01e48aa8d1d03b2017c36c80c10e761cf43ee87df0e4a1e04686827d2072061c0fc8da7031a23f403c91551a3a017c39682ba84fb069469481a70352337c665863d210209f469e4d0d80f233de8aa8d6099e7060c03c80d3169745846ce4757830623f403c91551a3a076402f82a719c633cc0fd8cf51b320bec060873b0e7e1f743ed87650ea61d5c5a58cfd211234c25a5c75700f245540c182a711fa33cc67a8d9905f6338c68e81d90db214f45a590391a56437467c4b4b830623f403c91551a3a076469490dd19ed1d5e47e807922aa34740c18ce303b2017c1538cf51b320bec060873d0fbe1e0436c81a5030e1d5c5a58dae8eaf061c0d288fd00f2455468e8d030306338c0ec805f054e33cc67a8d9905f6030439f87db0ea61e7439e87df0f021b6429e8d0d207234ac67c81a703523384666863d21020b0c3ab4d0d830a076467b857122c933d603c818301a645846c14cf3830607d421a4ce381a61b6467187d51b5e458c8504ce3a2c236bc2518daa969734c481c81a7035236ec6718cd30c2a420416182b895531b6483e47558c9e458432a84cb1b5510d636c8d9d1b4640e429e8d9e854f43d429e8d68830723f403c91551a3a076402f843521ca060c68d8d051a1a0bec060418d8c2a367a0c1c6d91ae2060c0c68b4d086a108c34886891b3218ec2fb8b4a831b35c40c18aa903b234e43aa81f9054e063467947559552439421a88fd00f2455468e81d900be366467a80c105f61d540818cea99eb34e46b88cf49a7335c455490e5086a061469c81f90eaa35126b8caa9086a01e48aa86d903fa07ac6b88d611b4e366c67985151b3e185429e8c428307060c55490e5086a23f403c91551a3a076402f90c722ea03048b586d922ce36628bacaa911fa01e48aa8d1d03b21cf43ef875d031e040c67850c783062aa4872843511fa01e48aa8d1d03b2017c0c590c701821d548b5c1f9225b358417d8da68eab01e48aa81d901a6032c02f86d91b320bec6758d690a2a14f48b28d650eaa11d43ec83bf0f3e1092863c1d90e761f743b28cf5040a0a9a67ac73f0fb61d4c39d87dd0eca2aa447e81d900be07ec6928cf52113080c863914899eb2aa406980cb0db233f429e8cf908ea44b41e98cf49553439421a88fd00f2455468e81d900be05340fa8aa91ac2369c17d80c10e7a1f7c3d38d9b2112367a6cdc8fd00f2455468e90e503b2017c21a8da71ac20bec06080d301961b64215c475225a0f4c6cd4183886a23f403c91551a3a017c36c8187030645ac0fe81e903d635c46798d611b4e145417d8c430c2a10aa8b5cd3903f210d469c8d9903ea01e48aa86d91a8a459e17d8ceb1ad2145431f8c429a8b34e40fa807921ca23f48aa8d1d03b2017c060873f0fb61d4c67891650a2a364269cc1a521ca10d468188fd00f2455468e81d900be35846d38d2705f6069c0d480c119ba332439e863d21021f7c69d82c30e2a1e0469c475791fa01e48aa8d1d056a0ae41188d451a8618543ab4d0d886a23f406980cb0db2454c23a912d07a6343213ec23104f9459602f8150806b017c01a8074a2bb145467c515380f2455447e911d833e447468d44638c2a118a896c73b0fba1c948af50e5886a12bc2508dc6886b10d425684a11b8607e46d0443591fa342406986530baa076402f84351ae244b469381e919e6040c872512d83d634926b8c2a71b4607ac698443581a6193c32a86530baa017c6b8856f03f22aa46d08435084e1e64876c7dd0f5e132a21ac009002610d26b8cd9101a6193c32a86530baa076402f8d7103ea33c408190ec9ae3034c06586d91b42) (ReplayFast.packedGroup 6 0x22402f82fd030a1b64633863b050534f61e590a91a7a076c6924d3d998e36646a6807907960e7c1ae808900be0bf42f38282998f331c6c4428385060302663c3cb215212f467984bb198e360a679c1e303b634c2663ccc71a99338617c908a998f0f2c25b80cd00f20e6c0448ce105f233cc6c283c7198e346a679c5d50bbe192c18d82bd1ad5331e0c280890f361f7c3d3845d08f6357c8ac8cc699c301e41cf835d00be030439d873f0fba1f6c3d7879d0ef22cbc686801305090f2e1e58da09983127436c9119207244dc6e143cb8796330424e88fc9983353c1e580790db2161c0c28089097212f425a8d9d1b32367c2f383c71a362d7c3cd8b318fbe1e9a238c09301a90f3604a847087970614044805f0db22cc41e58b651b46353c6ce81e300da40e46cf83cd21b23664060873b0e7a1f743ef87250f4e33cc5af43cd80f2193c32983cd0baa358417c86f896cb1b64251849f2155064685281908df3017c060873b0fba1c9403a8007211d0f3604982bd063a03521e5cb31030a022402f86d9019a12746d18d9d03c640e425d8d9f21b23664060873b0e7a1f743ef87310eba1e9c5af800900220f2c1e6819116ca1be46b04b65a2b20af466482c308f6028a5afc46308ba358423d915919912cc60c2808900be1b64348868908461284598911921b218046d18d4f1b32078c5af4b318942108c0c2808900be1b6434886891b46353c0f18b311b3243643008b5f8bce0304639873b0c6243b2598c4a1030a022402f84b71b3e0f1c5988d1b0bbe3692598c79b0f3a1f7c3ed87a70e7e1174060847b05f233248ac8d608e5b017c3964b2f8baa1f5e325865509950616699818484fb030483c8150830b09f436c8079030a161a396cce108491c6e0c081db1ab6349c153c36b073d062e04a8474830b09f425c8d831b1209f425e8d99096a12742b7808900be1b6c36e818505f6062c33582a70016367c6b986150cb62d940c480c10e7e1f6c3ce871b1a351796597863516c9178632d84ca831709f425a8d85031609f425e8d99030a12e436d86dd0c2a17845af86350cca2d922f0c6910d1217da0c5c2a704fa12d403c8187031617846cf839f073642a41ae836b074234ac8a08cf88bc31274044827d097a36640c282fb00be0624060873f0fb61e741be853f0bc2346a153c27d030a12d41538d8504fa12f434484b90d2218046cc861516be179c6a642a784fa12f46cc818505f612d424e808900f2017c0c480c10e7e1f6c3ce87791a9a08cc2f38d1b050a1f5c6cf418584fa12f40c282a722aa002c6b042a784fa12f436d86dd030a19ac6cc84b9093a060434886890c0217941538189165e179c3968d48965f44345b042a7854e1c8e17b82fd1a91179602f806f1aba351c2f390fc830b1d5c13e84bd1b3212d425c849d019a022403c805f0d221a243008cc10bca2cbc0c291591ac2351c85482fd1a8a440439141859992061485481db19792cbe36f86dd012e11ec24b8b2e8bcb35942f28d9f057a44341cd831b16c12cbe598863b165d330624e80890312061c69f8d3d030a45646af418584fa12f46cc84b5093a330c0c28cc09a7f09f425e8d99096a12746b28d55030b0bf40c24d3d806e11ec0508ccb8e661f7c3d884c4997f326c6944025812a1b6423a83d3004a11c436e80d501e2405247ec07906190a9e044805f01820a9c049873b0fba1c9402f82c1047241fa153c09300be179c160822d211d0616049808900be030413e807905aa456415e82c1058608b40c28c9b1b521cf43ef87150e761f74398808900be34f4665803b054d0616044805f01821cf43ef87150e761f743988cbf007623f46aa8cc1078e061247ec05f11f932fe39e87df0e2a1cec3ee87310112017c69f8cbf078e00dc0c2c185013d35162f38d1b1acd34e636c8079168712f42c348fd8bce423a396c6db0dba196c335863b16c909f613e8d908e2f1aec33e42a7999a027c22a8185830a005213ec8fd0e5a09f407080e51b422d0c005427d91fa1f5404481e3054e09f46cc82fb00be030439f87db0f3a1cec3ee87af0e2e36222f0c5e30bc219f2396c72d1a67038407180e51b4235dc5a1d0a91a591cb647e87d50112078c1538d9905f6017c060873f0fb61de43ce873b0fba1ebc36c827d20721cb438bc6d920721c5c6c1472d9b560bec03c805f1aae368411985e7073e0d74142471780be025436c8571084a13141df847708e50a9e47e87d503c6022403c8d990e5a45541538d61073e0e6c0058d3306ba0dac1d090a919d63484081851522821c5c0c3863f16851cb66af88fd1b3209f4699872d05fa3532396c6d9012a0b04018847308ee0af4161868920721a4430087d503c6022402f86db0dba030439d87dd0e621ebc666872d22b202a433589b9221613246ab85e71b5526e63188635221a061c4dc4d3381c603640728d671aee45646674ccd806e028a396ccc11996179c871427d91fa14f46df827d1aca0bec3ea81e30112017c39680c101c2038c6958d752152367a396c8fd0a7a36fc13e8d6505f6078c03c805f0e7e1f6c3a987791b3e0e7c1ae8d1d0e5a355213ec8fd0a7a36fc3ea81e3011209f407180d91aea4564666427d80be024c13e4d1d80be422a13ec23f0582355411c82fd04f9346e24f805f078e109a686c05f084d340e84587750e42)))) (q (q (ReplayFast.packedGroup 6 0x78c32a82b50c9d06160aa8075006a01e41cf835d07360e8402f8d67012608fc84b82c11aae0b0c11682f5206d055601a8da0817b017c0384075804a35dc01ac0350942129424f8b651a722aa201ac02500ea0c2401286db0dba01d43358035030a02f4153828300f21b641e5807521b202f401286db0dba19ac01a81850112017c6cc8d4f031a196c0aa80930baa32bc84782c30d010a0e05e80250db61b7403a866b006a061414182a7a2aa063636c8d991b3a358432d903903190a0e05e80250db61b7403a866b006a061414184b919461b640c2803500ea009436d86dd0cd602f4141903921b20334044805f1b32367c32d8c79195e185416182bd1ac10a0e34886891b6a18040aa40bd804a35ca03ac035004a2d7c5154035804a061436c86910d121b6c36e842300ea19ac01a800b1b3218040aa830d1a92179c3188c72806b00d403c86d9079601d41419155225a061401286db0dba19ac05e8d728507009436d86dd00ea19ac21181850d221a243008d9902aa35ca0c8c7250e9d055632d830c80eb00945158035804a061436c86db0dba00d48aa8075001619ac6b98155194636646b084b50cb606366cf861518f105560c28025006a455403a800b0db61b743358d73225a02f6044805f0db2030439d873d0e7e1f743ef87db0e4a1d743ce8d61017a0df46cc865b18f2184c31d8d0d08521acc1e4867c817b0614044805f032101d601a8079097a01d465182a721cd01d625b84bd006a4554012818500f2017c36c8075073e0d741b580bd02aa0bcc1418c4305622cf20aac08900be030439f87db0f3a1d4c0aa8d91031a4572141cd7b0a2a33b205ec4231ad2359467583c719b214543ac87a3084901d625b80250112017c36d86dd00ea45c4141407599ee00d62118025030a1a4434486db0dba00d4335860100ea3664186865b017a35ca186c6d918f218ec63a40bd80be352418685e70e4101d63918d98806b009403c805f097a00d405e81e3194635646bd839b073e0e841ae80751a0635a203ac0cd05820af411682c3206d00d625e8025011201e402f8035073e0d7403a8d591af60bd406090eb0df101d60128075054a0c4c88b82f91a910c4e03a8079006a0e7c1ae84b70112017c060873f0fb61de40c68d1d1aa90636044805f01821cfc3ed879d0e761f743d78b2f1a3501d603c803507360e8425b80cd004a022402f818d05820af4116823905861be438d82f51aaa34d401d80750e4a1ca43ee87db0f321e2468d83130baa44ba38dc0250112017c6ba8d37078e00ec03a87250fba1e643888425002a145428580ff19da35e40b28cda8df3033403c839b0742063415e82c300be030439f87db0ef2421c186c079073e0d7406690d11a91063602f8d5d1a8e0bd406086f919be1cea01ac0cd004a022402f80351ac20b0411c8d4f1ae634ec17a818c8507030418685d50cde192a01ac4b7004a022402f91710fae0302012c079050600d424e871b0eaa43bc3ea8d99095600923aac71b093a129c25680258db2370c6db80250b051c6e24e86d90942129424f8b651552160c8b080251b5110ae25d8daa806b00d46c442b5897a370a01ac28300f21b6401a82b50e3642a41e5c58719450ad601a82b511fa364215ac2b50eae0a0c03c839f06d60d741cd90a9006a45540c286df0db21b6c2b78cc10b3a36645a4864f19c60c6c48a82af10310ad603c83cb056a368c64d8d9c856b022402f803505060f2c15a80c10e7a1f7c3d3873b0fba1ebc8aa81850db210ac6b08d991b3a40e45a68d9e885700d43aa8282879700d41e588fd1b450f2e01a828322aa0614044805f0db20f2c89680c10e7a1f7c3d38d611b3232e46cf809508550f2e01a828322aa01ac0c2808900f2017c36f86d90dba193c32a83cb1a4e03dc06a808f012a332424b8d9f08f623521e5c56f0796402a01ac28322aa01e46be90a9073e1c6c1ae836b006a2d7c6cc8cc18112017c6af82fb01821cfc3ed8753229233c25afc4bb1b0500d66be828300f20e7c1b5839b074242a438d9155030a022402f80351b322d7c6c884b50eae0bec060873b0e7a1f743ef87650f4e32e41058d2a99730f1c2314155884a00441e3815519f11d5e3ab828296bf0614044805f0ade2d7c17d80c10e7e1f6c3ce90d50db2330201ac4bd1b2235f41418079073e0dac25e90a90db61b7c2ce871b22aa0614044805f0db22d7c01a80c116920ac46334b498db22d2201ac4b71afa0a0c03c839f06d642a438d805f0e7e1f6c3a9803519f2040c61ec51502a100d639f87db0f3a1cf43ef87a70e761f743928d7d050601e41cf836b0736032406681850112017c1e38d1b084a11742ea851508ee11ec325803519720c6c0574b5f8db61b7c2ce86d919d6145461e4b4d8c2a2d7c6a88b4c9983310c31d84289947078c6d143cb8dbe1b6c0fe859d07951f5e39d830d0fba17543d787d687971b645a48c6705623582186c73f0fb61e7468d8d9e850701e4141849d061a0f2c88c8c9b19810f2e6cc87d5095e328a186c49d09420c345b2428385060f2c03c839b2152061436f86d90db60c342ce8c67121a338c3278c690c62366265fc3210c9d0a0e1e58079215234f414181db197e33ca141cd3d0796331c6cc8d4d00f20a0c64d8d82850701e41cf835d21521b7c36d859d050534968548d248507) (q (ReplayFast.packedGroup 6 0x1b421c443b80da10ea010c453004110f635e86d088570f6481343cb80d63fca005c00b19650f260058cac8777002c65243b5801632d2038d15100e1073e384866e839b073c37a81cc861b0e3431482e884ff09fc0d481a71c6d09fe72681ab1d2d08fe3148490833f01b421e418583da161a060c58f017707b42c240758dce1bd41db402587761ba41da40219afa1a54344823f1afa00841cf80d307321b64348868900ea0094190864f18f217e413f8d98804b01d40cf8d7d0042009203acd091afa00841cf80d307321a4434480750642193c21540759afa00961cf81f9004900866be86950d120de40fa839b00420c5484b4021857a35f4344869506f207d41cd90a90dc21b7c348807503a603040cf8021193602ec3008d9906421b6418685e5030e26e44df4021833e07d41cd86d90d221a241908297004217e46cc81850a7a0c36186827f8c6a31ca0c2cd591ad2334c6a18dc905f20b242ed891280eb35f4344869506f242a403a8d7d03ea432a060cd7d0d121a541bc81f521521b8436f86d90d221b740e980c1193602ec3008d99223a18546a38d211986358c0d485e7134a116424b898e81831b7c6be90a90d121a541bc81f507361b6c36e80c11a0a32ec24b8d130b3a11ec59682af062a280a060cd7d21521a2434a837903ea0e6c06080cd030a348430a8cbf1b31061637086df03a61b640c2853d0ff221fc0d48cc3055e0c5440c4185819a35a40c283c919a503066be90a919e60af407a86890d2a0de40fa907b011a035424e83cb1a3e34c46908cbd00c60be429e86151b3212ec13f8d2d1a52030423d83c70e8a11743c687ac879735f4344869506f207d41cd835d0d220f2c1908021085717e46cc863106190f2e8548cf3073614f46ac8cd300c6036c3c043c98c9e06a418d87ed0fcd0c4e3ee875a862303f40a74185830a35a2184c02f083d0af60058ca8856b0cb433e42b183d20352153c031083d0a0e0ac811684ff09fc69680df197909fe07480db199d087625e864e83471acc37e418d8a7e19f20c2c6151b990556031827e80f31d04060407581da1b8436f9107221d01ce29985a0806b136480340258a7a3642010d14f0c95002e03c802100e600d41cd839f07420d741b5800b004a42a46ad8155096a0632012c00b006a01d4010400b8042061486b8035004200940058079030a024403590b107361b6c370839f077a087406a84bd06d601cc67681e51af500960c28021006a01e41cf836b06ba0e6c1d09155215206340128155097a36620c2c021006a01e41cf836b22aa01cc6ad90e9030a42a488d402580e600940cf91010c2a44220aac6d9012201e40d180fb21620694513807302aa45040f28d3082ab339c0ef8cfc817712f488c4073804202ec01a807300eb0a0c0054073804202ec699803500f20e7c1b5835d07360e848aa80950db242a403a90b103460a9c0c681a501f612dc03982fb1b3102ee6998021006a01e41cf836b0736455437086db02aa0ac48589073034a0ad41de90c321ae02ec012819f19b6357466280390552453215ac2b100f200841cf806f2152450a158c02100f20e6c012819f030a341417982b10552341c85482b50c9e338c18d880a856b339436f86db097a12ec68b859d22de343a0aac021006a01e41cd806b00be1b8436c86db00ea024485881a301f60a9c1de821d01aa127415a80c1011602340aa42b5804201e41cf835d00be1cfc3ed8753029e009489a42a78db2024403c81a301f642c40d2802120e60e7c1b5835d07360e848aa806b00be42a40c680730192127404590b30182335c01c916c847f289c1bc874880eb009468440358042009403c86950d120e7c89383788043009403c805f0db200846858d732272024451381a3047e00b401780fb006a367c81c847508e6367424e84b7096a11dc03a82c1225a36646d1808b03ca0a9c0604035804a44e46858021047e44a40cf808d006a353c8aa8d610d2618546cc82b522e6079488d8da2856b12742538b4a806b023401291391a161b6404880790346041c66e90b1034a008411f91290e261c9c3ef8733006a07746938da12186332423d80a0806b00846b980251a161b6404880790346041c66e823f0e261c943ee873b05ea023402f80c1093a12a401a42a780be1cec39f87dd0fb61ebc3a982a719f630f46e142a78cb6131a141c4b7145508fe03c80e101c6348c67f4021804a067c03c805f0db2008468591391b3202440d19129005e01d404582fb0c2a367c23a849d096a34cc6d181e521b5063637086df0db206320c2c025223901ce67591411a41008601280790dc21b7c36c8d331a16024485881a30042041c0c280252272342c894805f093a12dc25e84bb1b3e368c6ce83c700e5063604890b103460084083818581aa03c407b81d680e714540398425030742dc3924075804a01e436c8d0b1ac2024403a4155804a01e436c8d111aca01d687081a2804b009407180e51aee01d401280e11a4901d60c18024806b161c6d14025804a01d401a86d91b8e12bc2558dab207236da012c075004a12745154075804a0554184815500ea00d40128079073e0614179818d06ba02246ab836b145633ec21582b5020607846a9418d80ea0614179807902aa0e7c1ae839b074200d4044805f21161df43ba87cb0fba1d0c3c380c10622) (ReplayFast.packedGroup 6 0x6ac7254e419c823b2281bc297077934463528d10a053061c1c050278c623bc280dc037017a452c3ad5019811e02442b3821b03a540462b7905e9fff009c065815e9adb0e246b64e8b89a613c2720ce8b035a390271ac1a7035238d27f9c057015d3a8631d90769d3f0abc1bf4e9d848a091c34e4e97820609f2726c08d09521d1271bc22f04ad373609e835a9b9303c416b80ae9b8f03dc0f580d49b8703dc6dfc1ed01a936ee3048bee9b6f181c3028be89b6b169c2e24db1860e0e8a6d7ce9f1d42185474e4cbd997a109266cc03708f6028215dc53d08b906262f9828e801b12ac30a82fb01be11ec05087310efe1d0c22f8461001a004c66c8189057536ae87d84c68f7f011c3df4da98ac207526d3c4ed017a44840944da58e221c9a13ec06104f9368e02e80329b4316c46cfc6c10d39367625785d9084d366e0f7810d02bd351e2598d469b330cdc1c783549b2302742424d898ce21bea170c2e11b0b03c40574d83855e18c47be4d7b8ada02a40eb4d798a6a1a026bbc2270ac616826bac5a50cf935ce2d285c29ae314d42b3859a9adb0c541de4d6982720d526b3c26706a535960a083549ac71c1c37b4d618ac61bda6aec56309fd356e083819a9ab318c437e4d5787ca13ba6aac6970b95354e1f284f49aa3137c8304d4f8d4e1bf26a4c4df09fd351e1ec84369a8b1c0c37b4d4384a60b4269fc6790b89108630f866e882f105c00f84209a7b0f4c20c4d3ba08a1a2c2e64d398d32174269bc55d09be140269ac4df0a0934ce054849a9a6309bc1ab4d2d8e160c843334d2b84de0a8a694c4090a0d349e3548cf09a4b0e1c137835a9a4703dc2cb81ed2045348638486f69a3f020c0bf4d1d8e12168268dc56f0df5345e19583609a271a5c2e685cb00ba0f5420c4d11870e1bda687c33706ad343620785d09a1718243654d098a3e13c2683c221077134162d780329a071bcc374866499ff020c2284cfd8d521b3267dc70b06420ef267cc4f10ce61b3267bc5af0b5a00ca679c4df0aa1087e35686cc8423087c10880d499e314743664ced828e0d62675c13b0a01339e28f86cc99cb09bc1a94ce3865a0e12670c239057d337e18a83b699bb169c30e4cdb89a6151266cc08d09561d12322c08f0c89335e37986f50921334e2af8556999f0f4421f9032999b015c0564cc9879a062c1e99014998f0f1c6604cc58ace075a661c03d1983109c65ec183017932ee2ad8565033a006c0564cb9809602b265ac1ef021a066a29fc54b0a7d32ce064864e8b3f14cc2ccc59f0dce1662656c113033532a62f286810455329634e9029006616b413c4ca3820e079c0dc819a9937037c021847f014531e60cd90af022a1542639c02f0212042c0cf85e98bd217bc34e4c4387ba0f6c34e4c3d871e0d4a5b2c78708312d7e2b681d0969b1a2c2ac4b4b866e0d4a5a4c4a30e892cf603481f501a92cbe01b847f017a2cb68a580a0856301a41584aa981b21f42513c2fb220528960fc902093730f0421249a5820a057a4c7c02f2065244e10280a111fb34643b3480b8f0e10723f6c037035201c23efc4b9033d10ee25c843a8fbb1d2c39a47db8e9e43ec26247d9a19e08123ebc3d10fab12e481947d388fe02823e8c03701791f360a88715a05a1c523e5c32d06fd0b96063839a85c70b9417186f68f930f4420c47c18a1a081489f81508f7f13b409447bd87a2067a3dbd02904f11b5e84e86d68f5b0f0421342eb89760352173c2eb0de60b9a3d3c1c701551e96016810f06aa09e23cec6d721461b4a3ccc09f0f2f1e3439a4791a10a1d3a3c6d08501791e261e8841c8f0f0f5c1ea869c8f030154172848f015d1df605e909f0da51de6195834686f71c0c807437386e61a3c1bd4775a1ee109a3b9c063211d137626d84dc8e4301943904261827a09823b8c0e509891dae25184ca88c70234231431183ba0c423aec1dd22c91d6e0438ccc8eaf1a7c808407780be01da051c08701450ade04582b6831f02240c7442780ca109a04fc087013d117e046845e884b0194212442980ca10a2140c06305010a16031828482a301840a8415380c2054a0a7c061029d1176046845c88c3023423040a1810e0282052c08701490aee04582ba8573022c15c47138fb61c4a3aac7db0f791d4e3ed87728e971f6c3a547458fba289237cc7dd0df11d0e3ee87a48e831e343e9473f8f1a1f3239ec78d0f811cee3c687b68e671e343cb47298f961f42391c7d90f911c7e3ec87be8e3b1f643b547118fbe1c4238dc7df0f211c663ef8770802b1c7c00a47158e3a0052389c71900291c4638a80148df31c4400a407181c2017c03846d780c63382369c10300c24312349c56b209d1a0634f86d68c271a7c80c45e58d3e406a236c09508d902ce04780b2815f023c05745cd8d4217321abc6a506ad0d66352835888df02542374473812a11ca147c06b051d0b0604982c0857f024c15f45018d4614022a9c6d90aa5155636c85548aaf1b642ab45518db2154221bc06d086d057e034815e815b023c05640ab811e02aa058c08f0161172e35085ca8ba71a842e945cf8d42173a2e8c6a10ba1141e35185068a071a8c28144ff8d4613fa282c6a30a090d56352835486b71a941ad43538d4a0d4a2acc69f0da514fe0488ffe833b02440ce419b8122066a0d0c091034111d636c85588873))) (q (ReplayFast.packedGroup 6 0x454e25a9152a2c7159c1c8870922c5465e11b828ea32b0b5c8c9c0570155464635586ca91cb239428f88faa31f0cac33e51218bce44828c6c5690a09462e0dd80ac922700fc48951898eee05527d5c54d033909f60ee80e704f93db67db8fab0c2a3db28c3c1e50a2a05428c2cd370831460e18383a6838f071c37b518189d210628bfc1dd00e145f62af8496a2f70774102517980d2019c0ba478d8f1a1da28bac1ad22e945de04582330e2145d606d80a0922706b448947dd807e036c3ee51738d2e14128b8c569081e45be6aa8504a2db0b2c051516b8c3e43a28b4c5770e7e1d628b3c63520ed4596129834ca1e30be4878477d806e1df28b1c6230ded0f261c482f0804300841e451618cea0d22804c5ab0b9917fe35290088bf717fc34585faa2bb00e405e47dd835a1f728acc6a90df5454e2a685829a6718a469942f5845e0bd28a7c3c708b93a5e0f08e96a29b134c2774da5829605d23eec0a10fba04a2660cda50179004e00980071981452e30f85caa29300f405e83f322871c6c39351418e4a42dc212513f8d7e06d289cc6270ded44de0368067089d330e1e08cc2a26b1c6c1f84fb18c9e17fa481d135226e240a7d0c6b10c6a1bea481c06900da01ac7d88fa11d763d0c28786d50d7a240c2ef8fb4a26f03440678584a26b14dc458512f80da3e82896c0cf00d601a41b986bf036a0e6a6bdc3911af544ae17f829c8e2f0cac2688716a0130e3c80451298ac21bda69ccd3906a51dce2d585fc8e5b1cac3cf872c85eb0bd43b947218e420552893c6970d360922890c2fd02a94476262911b8f1a1eca88cc49f08f211741f887930f51445e0648652a21f1224886c3d308d9152e2a59070a2170f8434e40c5818a030c1e9805b00650a1617c82848cdb016c20d841f09f6113a334c6690dca19b2884c11102bd441e25b83e108dd440622986168a87061c2a150fd813a06da87bc60920d943d6270841aa1e71afc82250ef8b4e1702876c5670b3911c60f58470a1d71aa436450e98b56172a69ec5cd0b96017469e50e78c62424a872c33b026a0d62871c0331ff204bc28050e1872218a405482eca1bb0fec2068032a1b7020c0bd430980360c22863c52b1a6d42ae02b80b2a14f133c33e4eab8d7a06d2751c0990712032c0478093062a0bb437290aa9c7704641a54cdb90c20262434c08f0126189c13982ee90c3023c049831504ce0b9a091c26706b5026604c8123111e218442688890d5e3564443486186420264065839f004a089c44047ed81060a8a091c0990e0e04742ac80cd0d7a06cc13b887d110a0c4444386530c763eda08ec5350bc90266091870d0132047429a90451042033406586bd103e194c1cf863b1f21047684080cb0126047440082af0fd9047606680cb0122047429d81870b0e3b9c43082af0ae22412430c09301223b6208ec70d10c20abc04a8091023a2452430c0cb01261fb61cf8f668133048c8408099019a032c0498827100a1fb48528945073e193c6c189408fdb237c04e87ed055e25023f6c08f0126396a155c2530599048e04c82ab104e048c3f1cec512811c5635c85a90cf9116e1658e5a85570aac47f4455812a02442b08554866b076c3f643338d7a1562155c0cd01960aac2bf839f1f1a0c462b8890c85571c1c0d98558836b1c1c2ac41b3819a032c04a80910d1a161423a412390d20264439812321021fac0c390db1011048e38380950122218c08ec55b0aae1a3404dc535208902667ff80950122429c8638ea30fd621a486e885f0132218c2ad85550aae21842b784cf0d1a1a5c356851f0a321bec36484230bb218b42fb886c8133217c3f1808f010a024c048818709a6336c2a1809910b2027422a8e3d1c7606d40d982ab0246047438a8310813312a40c387e3011e02140498091214a21c443782af08b638f475583850132026c0f28679066a0ccc30c87110c66455a852c565214943768308863030e436e04980911db20abc43750d9844e0ef2751d0a71d8a247c75186af0d9a1c3486bc51d22754356041817ca167089c1dc4ea3a14e3a8c762c3311d3d3a8e85390c71d8a15942ad8801011e024446d8ea3216542261f585c09d8b1fec844855f121a061c48f83311d8942263fd88d7013a023c04980911cb638fc1579088a18f42048638868a1a30fac27750cb8c3e1bda864c56d092d431e198808f012208640e6811902720d2441d50c58716023c048856b0432074a861c09d05fe0b3a859c09d1c7d42c631686fca1570e7c1db4e9384de1732744ce931d1206a471950a790123ffc35786cd0a3a206c113817d0106203a852c6211d0d428629384fea13f09ac173509d8712023c049831b2051423e1958348a1030e2c04780912101422e1299104a1133a8c2ad891e9e2b0b241628e609d23393c1638f149d0f025404784969c8f169c2e14e3181263a1c71881a903563a42718ce87011e024c71881a71c8d420e065839f1af93a8e7518800a103159c11081d2a0ff116430b5061812a02442ae9060a0fb0abc83dc4591eed41e608c8348a0e7169c15784590c39418626f85569d2b0e3474a504f8c623f82814c62305d93b1615783849d0f023c04980911c7a3b140d68e86998f129c6634ec9866240a2751c18712293a5613382ee9c83023c0488e359c6a3902725cea3035639ea71ace351d2a) (q (ReplayFast.packedGroup 6 0x7529b4c571200d4d9e2d4862f0c314d9625a8584a6c7193c2fb53618dca17329afc091011e07529aec6ad0d5e2bca9adc129213608129acc3d308dd4d5e2b5813b0a5a141a979c13b25e54d56360828b0b5617e29a9c45925494d4630f8d44a69f0604800534d823247ca9a5c5fd0bf24d2625d9032a47b189491e53478ae21bea9a2c63103454d0e312840f21d14d0631886170ce21bf299fc5370c254cf6125933b8b56173a99cc40f0c4a4c7299bc3d308e54cd65f9860917cd4cce12f8ff8a6631ab4365532f80a602aa996c6250b954cae29785e4a6531bc4332532796024c969578a18a6471b042d9869ca643014c07880aaa63f15c4628531d8b5e172a98dcffb146145be09d916ea633147436453178dd219aa98ac11922c14c4e08c908ea6234a945cf530f8b5e097c2e65161a2c21b32986c5af04c61732985c42b0bf54c261f28db4a60f14b4280530599fa0cac28e8349023234da981d08f1ff6046428e8500a603016428252ff8c3e4812951c61f25454bf63859062a5f7187c9028472a5f319a42fd8295089d4bde26c8c1aa5eb134c623c4d1188d4bce10c81d6975b0fac5d650ed843643b2978c5b90cf934fe69f8346a5df15c462452eda4a633f2975c2531fed4ba615282eea5cf06ac24152e587d613ca971c51d089d4b8633f86830bed4b7e2b28596a5bb1a3c34c85f6a52f4a5c51652db8a6e403a96cc67b06954b5e1908668a5ab14dc2f252d38c5a19a2682c5d30b9a104c68252d186420eda963c70b258d4b3e1f28cfea59b1b041bc52cb8a3e2f12964c5ab251b1b0494652c786424752962c25323d94b0e38192bca58307f41d352bf8646035295ec6bf0ab14aee28f8a84a57313ac1a446d18a621b4295bc51f15e94ad602a80b2a56718b417f8668a56318b483452af84a61de28b2d16519fa13b46da52ad87d6337424182c91dd9442e1ef910aa5574024954c5fb052219a2953c24b20114a1e836834d069216fc94352a58b5218ec30b52a38e061992950d0b10cc94a7e25b80d4a53b094c776529b899e13ca67cc11919f14a6604e82d0a52f0fac94ac09d09054a4e02a80aca5230cac931528f8d561b32946c28b0bf94a2e18c9270a51304948ed52878cf613ca942d26f19f94a0e3168664a5030f842da527f896e1992931c24b068d3a66931846e9c733a3c74c81a91c7149f6385866ea3b7476c279527b87d613d293cc12519f149de26890d0a4eb0f64259846ea4e712dc329527184d60ba2937c51f1335180635e8600a4db1824537526b8d6649a62b886fea4cf1afc36a526581a60e72931c4b70cd149862b89158a4bf18245fa525d8a5e140292dc52b0b35496608c90cca4af07f41d252558e12165a929c51f18914946110870d21d9493e10780d4a49b0a2c2fd524b8e121992699c3e51a6549263849218a48f134462252458a3a13c291bc125219948161f09236848f091c90252438a3e2f2a920c60720d948fe28f8bcca47b1014874523b8d521b3428f8a8ca46748cc67e523983de04340ce523787a6172a91ac4b70c9d48ce28f8a8aa46310148f5522f8b564892916c5a50c061702915c1252453134c27951e5862a4792911d223186d489e147829ea44b1af42fb52238c6a30c2910c6310c762fba90fc21307714876318863b1911486e318863b1865486618c866aa42f15c482552158ae2312a909c5f10cd1484609281b6a41f15c47c6520189a248026a2c69f1a894836384859ca4170c6c3374d0989a23422142c28502f9358e34f8d62a41318c48ac5207a3562fca902c2390b99480e28f821ea403049468451ff824a423a8fec12509e147ee13a85d0a3f3101422551f79386049461d51f583ce0352433d08f10cd47ce125834ca3e304941a451ef8c6a45628f6c125069947ae13585d2a3d326348f3c6091315479613582f0a3c7020c0bb51e183ce08aa8efc3190cdd477627891db8cf60d2288ec0e5223947660fb815e8f83077c3e0512581ca44923d2c1050f49464630291909227036c489472d81ca1cb288cc3c322313a4678a8e90a3af03841024c73897631ca28dc6ad0a35468e04791a2a2db01048b6517780c645da6b8c21b1ae138de01d8e369b7718146dd47d381be1f4a65dc56719754756310866e965f037c597476b81d21daa231c4ab08c542862b190a0a33b127c8ce515383e6454a8e9c1f31f5546560789194a2eb00fc8ba4d338ada34ca6b2c3871ac935a61c78d68a3a3180c6b9475b81b21d6a3abc7050ead04560f9811490d30e3443451cf8272366229fc1f30a7d473602a8278a3970f3423784df07a614128e4c0830895471e044808b19c5471625c80d4a38716a430e51c18972333a8dfc2270b3546f635686c8a377149c2cb51b98d661bea3d3c0ef0f4d46de34c85fca36b0d1c33d84ee8e431a6c1bc4285934a05fa009c0130e4108ce1198284a36701640a551b18c12181c6484eed87d636d228dc51f09a2146a725ce4b1dd946be2b18500981f35cc2e185a7181d00d62b88034a35b03c416f8326a35718d43188beca35316ac2fb51a794d22ee40928986a34b30d41f58c129b6f180c3048bf08f332fac6db8be48a9700dc3cc4115822a152a8d1c06701da408265cc0ed1971468626f8552a33f16cc019519d878611e422e479981b21e628cdce9d0581466602485bf07e5) (ReplayFast.packedGroup 6 0xa5c2e585ad04964c748b5948d0e1239b4095902b1f03194c3324e6d843638660e68d3d9b3605d20e0ce190c3e07040e74c478d52316a2f8c5f10d39070670c81c10a3a500a0e0ce1906420c8c7f98f811a7a159c81d83e50c3e50347d48419005616b497f85cd04960a5c73681c1188d39b610d8e6c9f53086c00c805100b639b60ba81cd02b639b48384f818ace187c35094809a7b386481d861f1a261a847c082710b92097c14b8291083234f41a0802107a23ea434e54038e12500a7d4c6a70ace1b0c2fd862d0436346c9064f8186463fcc19082ff1c32187c35085cd0d221a643458b6500a2016c10d81cd1b3605dc28e94909cdb159c0ca80d50af24832623ccfd2882311c2774e19a91e1f2470c946b1c323fcc736825f05824b2c78cc5391f0233f450e4e6d8c3e19bc36d86a10b9a1a643458b6500a20a8a70cc3231fe6425c70c47c98c3e40242d5828b283609c43e44e198c3e3c6413885c9052e0a4420c8d3d07a214e496580139f663e7c7b58e6d1c323ea47a084a70bbe036417c80129e33187c0d286a10b9a1a4434c868b16ca014478c548fa926523c350861f2012173434886990d1616bc5b28051051e0a72a29c6cd28a5524e19092cb05fe524667e83a316ed506e36085fc9e3314e49658e6d28363dac1648f18a91f092ca46ca670ef22b4a429ccfd28a120b6416877910a5439620a90e4a917137c2719070a91315ac09d935ea90f1a64345942ca90b187c33192aaa907199425e8652a903086c6908cc503a61b64095945d1af951fe2d78f0ea8fb41c40678032a8f70b0417754798276086c295859b039a045428054779d3e317aa3ac3371b41419e15783828383016c0e0841907aa155a5b6cb6b0a3e2db21ddd067077551ce09d90c6a8e30b141d1546f858a1f2aa36c6e903ad3c3e30f85cc88b73d7c22d8f0e9f033dac7c082c71cd951ae88b86689d233a447b08e5d05963c42a2cc09528b151a6346934aa817065ca0554678b0a1552a32d2ff08dd518e88b8666a8c301742e547d380861f4aa2fc2af059951760f89070a8b70abc671545987a600caa2bc61f0cc9515607e8150a86f50dc4e75453953e44145ac5451a63e31aaa27d105169d513634b8556a7c3031c9f04c5b8d66316aa25c4b9086d345e35a8d169d2f145474b544988d21242a23c2af05a14bde2b084e7032e51149c28556988f4bdc62354458ac2503c2a9846f032e40aaa21d2f7188e307aa20cb3b220a2a0aa1fc6c1285e1a72a1ec3d1286547668ec8174a877137ca07543986f2044434e5437949a0abc55854358b9a1a641a94131826200caa19c339067600ca872c38f08024392a17c33d285d5036035940ca86307dc0be542b84ee137ca15542f867e00caa15c2770ac2155c0ca8585097a19a2872c14721c950a6019942b285212faa16c375284b50941bc542b80660354107819303a150a613b9427832e155aa12c1f50735508613b94210b0943968728359067200caa11cb670c762d8aa10c195041e0742123c61f048e0b02a0fc56b1ff200cc09985009a43159c690541d83ae07541079070a19302a4864541b9c32152c736541982720d6a60ec21b0b31306660c857118393b867c4853d1dc1505e0fb8372a82b0424085869c95f71aa457d524f8d7a17f210bc217249d504e0f5839aa823074c0b781d4a81f15842a8540d80d2033c1cd8372a817139c2a954098af6167aa03c26b05dd501610d859ea03f12e42274cc9a03e33242329024a48715bc2cf4bc3a4862ef25dacbb50a3e2f0aa01c56727f1410e2b3870d208550066cd81d0a7ff18143048aaa99eb196c67a4c5b8d62316a9fec491015d4fee3468ceaa7f3086c2d053f787a210e2923c4d3248d4fd69e48352a7e7038405e53f187d62ec29f7c5331a394fb62b78596a7d7317c93b8c14a7d3020c9f3c53308a12bee35986b515f54f9659887b0a7c71af4382853120894f860648586a5ef134c97b5253a4a630829efc5a90c314f767fd8af4a7b70f9424053d98a3a3fea657c65d195d467e2d8919ea7af18842018490a7ab094c2e153818b664e029e9d32300654f461fe8504a79f1cec3b653c38c624f0a968c70b25a14f36041829ea797094c1a68347023219e49d78504a79309741368032a78f1b0414585b1085e17f2976d2ed184144ae1af83a304f644aa9e2c6051ae54f0e30493bea78315b40df8492a77f391c33082c527454ef63168618a7770c8c3344baf87d62eba9dcc3eb174d4ede03c87230aed4ed62b786fea76706040e853b18ada4e926c4cd890c314ab622c92aca75f0f942e253ad8d664e1a9d5c6312745497609d925ca75341e40e853a78b4e19f29d2c6211a894e8e2d38618a743100c9ab42eb80da0baa9cfc66f052e112a922c11924894d969b28556a73b12d41e6539b84de173a3cdd0990f354e663728558a72f43742e553958c6241a29c9c68f0ab14e463588bc8a71f0c1c330538d881a173a9c5c2c909054e261949262a70f18c437d5385896a11ba9c1cffb14814ae695c8714a7030a242fe537f8c3e40229bec61f0ba54dee0e881d501de02ba9bcc01d006210629bbc6cd0ce613ba6cfc6a11b3d4dd622c84809b3f16ac6cf5373a59633f29b8c2710ba54dbe35786ab15d94db619586af06bd4b2e5db92cb17c54dae81985fa8d2715ac09d86931fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x129c1e38424a90303fc0ed818ea60f077c8eb51a1821a474a6d3c0ad003e11ba1d8c0391b4d0eae1d883ab0ded44de1e0912f89da0fc2809c55d23413e7e13c829c9d8344dc465477d81b21df23bac4af045e1dd2675c56b19d53ace2b5813b260d248e2968d3691f718b48ac48b18aba4c0a41cc8fb107222c449180d1019e161467e850d0a1e44ba481c40908a12396035806910cf1a643458378907320e428e88b1043e248a41cc8b1124601a441c88e51d7120e6034806702f604640be8141027620e4809886700d601a40338373075a0a82458ceb3120601b445888fb0a2a143429b8f9e9d67240c0678069225a3acc458853725aa23ec1ce850b1d813ace03680691d6551f6198835ea8f34e8c12582a505d1493e2d5806d00d6493aa32c61f28a71024874544583f20e7aa20c38d20b147961c491e4a43f1c1c90f5419871e5062a05c38719f549762b5925ca7af15a49eb530d8c3e4dc28d1c62723d534363128d0ca2db07e48d1512181ba45b26b8c7051ae135de2b0940a9a93189c9864cbd8aba352204dc6bf0e0a026a24ac70d1aed124e24a86f109251dd62f3877522411d760ee94548e5b1cb4816875d0022001465e4e6587460b1c732543b8632099c151542b84d640226b3c38d1acd50362e5930f21b9500e1c686f6a617016c20c51bf82be0cec1aa516f8a5646ba749c52b237d065e2d58e928327034c32740138c3e004c1c7826f2869004e009856d0c3e065c38486650c5a45bc0c9906b119545be30f87090cca45ac93984908327187c009856d032e4294823930f07fe00cc30f87090cde0c8c332821b0256483481184bd0326055c8388653201216ac148934a8933023c04a84989f17024404a8556832f004c2b6861f032e103c8b741979162004c823861f261e3e2c2e586970d3216b49858197006640ac065858508a94c2e30f8f8b0b9616b434c8697261e004c12390470ada126c047803302564b2ca01812b0c3e15b424d810d037614e40bc4f8b8026411c30f930f07fe4c2c34b86991f16065ca2c80330122334a0cbc56d0256502c0cb81170aae055c23385849f17091ca0680cb073614e49658f8aa81b4b2ca06542982b20de2a06c61f00264c2c2e483ff1a0a04ac34c8697048e5034a01c11702b2500aa06c61f00264c2c2e483ff1a0a1a2c34c8247021a500c8a38376a8070e6413b853919fa3f62985c61f261617329fdc34d263b13d4419530b8496299c8828b229fb351447ec50718d1a1a3c08b50478c3e104c9b842478c3e4bf2009c61f00260e44123928a9e3316ac690c6c105164d2a652c0ed015d20b62d684010b951a4ea2c85568383174c2e685ad0831004e30f8013039e187c3499009049607048b584010b56198c009930f194a3484a0f806b00da506c4164d2191825222652c1c10d2645ac20086630026187c98784f7194a191ca328d2128565112690c693194a18b48b581c109f613dc30f801324fa1004331930f118216ac2b586a129124dec8a38d7d28fa044c6a7869c994b004c33446938026187c0e780130c3e4c3c34988c18dd219ba349c6a10c3e07042b580132912230433786db0cc63fe434985d30b96141434c868b02663292349c1c1291223043318401283e004c0e084010d42187c2b5866f0db6198c78c851d09f6075c0b982a1054601ac12585c90d261a9ca2946638c3e10549b840138382187c009916b201216ac20082910cc615ac9fd934a8cc7198c3748013064645ac7f981c10ad651e4009916b038213ec27b86630c3e4024148829704be092c1918ff3082a10042d5832126961a3c3608399105a38640de8169022e40ac01980c120c23e3418888fe90a7451c1b946638c3e004c8048297057a0a4412f916b0382105420085ab064215ac3508d2129121bdc33194850bf24dac985806d09721a9c360941f28761474366839928a23e32009c3230c3e0c8400990711fe607042b58853208d4bfe1cd8374a0e3174c2e58291290d411e0099097038241c4681813b208d23064608ea1117941c620a84010642187c06680d101a650bc1cd907108021054815815925f5340e3298d02a5f70dcc14885cd21c71a643458376a08f1054200909706460c84a448439281a50bc82390718b5e097c1438248a08f15ac20a8ff303ae5224200861f0d42438c0198ff902e64bdc15e92fb0dee198ca144013864607042b5907104e202bc00988538e1251e2009c1c10ad6187c8b781c1080241c4125882d052e097c138813b00261474a0f8fff02f5004e0e0840108720c8c8388271015e0a4414b909710a6137c27b92fb0025214e30f86a103820c84838827104be0a5c15e824b105a10042e486c30d261ba4a418399288a214c7c64693a9121a4c0198ff9208d41c619181c10ad6187c2e985cd1fe61a5c2d7828f027641c428086e90a3a51e430f85cd0b5e0a3c34b83230ba63fcc0e08415080241c43749483288a33f462dd45118b61bfa838c56b027614040eb8e6d82e60a7a0e0c61f1cda073c96581c09e3351ac05741c18c3e0704736866f0d42344c98e93710ba6172c2d690710d2249f43458699057e503497f812b0066023c78c52ffa81a1ba4373937b26be32940ac819307360dda838c24b039e52327d4d0bf0e4d39b630f81c10ba60a4419085cb0d161a64a16861f03824dc419180af0ba6) (ReplayFast.packedGroup 6 0x47ee313841523f553de17780f1015953d62d782631a1953ce1c6826705d10cbe197811b069153c69948596a9db53b454154ef8dc61bac3374aa5a7fe2a843038aa4a9db0fac53b42358a9a40720a9c0fd02a508be1178235068d53ae33c8346830701dc0c19482a9d3060c03b478fa16e1e3aa73c489083d457e072915ea5c7020c97154e58dda1b8c2cb54e388f64472a70c22719f5537e4d881251851537606986e30dd6408aa6dcbb90c122efaa6cc6a10d3e1a8c6178c3b0c0630d2895c32b0d6a1de4125912aa9af08640bf54d584964412a69c6a10d46534c30386091855534e35086a3185a53463028c32a99f10c422754cd8dc61bac33284bb089d532e37686e30dd6348aa64cf330cc9348e0e78d231a39531e37686e3298b08942d05137808e44daa61c62d2745118617f846087bf0f7c2a4818aa983014c05943c984d6189c1e454bf84d652f631385cc9ea715a420784fe9e6712f46e14e578abe1542003cf531eaa3ccc0038e56a977107c293841a9beb038c6fa54b985f60be41798f349beb039c0758df4a96f1bc437981d2a95f1a8c36c855d0ded52b62958506a6b703f40ee935a994b012c652542b8c4e50aa763d4af1d8e52b2a5ac6250ba552ce083810b0aa552c62b58504a95f06b4a564fef9f0e177c79b4fe981b202f27f3c28b05353d662b485069eaf1c1429490448bcf3d447ab8fe70bce3fba7a8cfe91ea217647ac4fe98bbe176c7f454ad9c92069c71f4ec783563b1aa55c933104e094c42551ef918e22fc8f788ce91fb036c0d6917511fa08323c5c71d0f1552a6015841aa94f00dc04f478d806e1e32a52c10302a1528e081818ea9430e2c0e94e9d9d3a0afaa4fc4b50a9a4432715ce2b0a7a38a2a4ec78d0419526e25a910ca8eb143c2905361878e129c21353338d5e1ab456751c58336421e00d9086a31307cc0cd51778a5616822e4c5c919c9421e017841a9f77022c17982c5210d3d260b18e9a8e671ccc39c4f0d9e1a177c79085bf1f753c3678685bf1e91410638285a0941303a41024a0789660f640cf4a0587a64e12501c61f1a5928068bb918893ff05041ad49fd86ea0de4150831f167920465008a0b102233f2409c219071633ea408c9ff1402282c28f89fd1406158c4f4851d1022204c8e28a090c12181c5028a070b56102469485cf208204fc99951c581061c2468e8597089e085411291c499cb017413c4b4d8c8e17e2500ca010e0a280a3d2c7a5141627545028b4d0e0628243018a07267e27a25a6c7a514162806807853713d1275613789d506a61bcc3748b4d0b992756347869926c215623d2c7a513aa280450386050c0e28144f48a090c3e15f42048ce494031e945008a050c122824a3a89e8a93350cc019812d06a951e67fc9478a92f0e1ca059495a5a207ac1cf547593aa51d4672cce513f951d68258a030ade46ee2b18709237533967fd851f13fd2806408881304de16ac2e785cd0de627a420683fb28660d4a3d2ca0114161afc2ac86e91696416402c905514120cdc408881319ca281430189e9140e4f1c14593c90f4a0de2500ca01140e181ca3a8a0894030cdc352881110261b04145837506f207d4a4989e9278e525413693c90f4a043408886e10dea27fc34e928524d62802a4acc110735524e13785ab29230d4c37985cca8f305042968502a8eb4b0c50583371022204c9e28a050c0a281c4f486c105164f1c0418379053e05649e453c58c3e09bc987857d0b9a0d5c1eb805b025a00ca6ccc1471b314a1634b85530aae0f849c252638db215846a24d0b896a11b24aec6a528e91f162bb818f217e1f123c2c9790f0a1bcc4ae8d0b24c626c494293c5135d4a16190928519f54f168b389aaa50b17940b982a2a4c7342c4d5878524c649044d752638c3e46444d44d0b8f0a25744bc8d0b06420a8c04189849a1725e43c2895d135e3aac4d88d0b135226142d585cf08124a144c94d0b9362182483689b092bb25e41259263135225744d58eab13621aa49e28d0b135d4f164ae89ab1d5626c437986e50ff620e41908985076e0c8467d81eb0cd2191c67e80d50a3a03cc22785f3054125768e889af278a26c4a4892c328f22572931c26f12ba498c1968974a4c709bc931895ca9231bcca0581b50bca1a3c0b78354a91f0a943e5542184260e5401252fd870e2d2a3c2c78512f149f61c387ab84de2d2a3c2c78512a21eac97e89af24fa26c483692410c1226ac80489a8a4fb3aac0da89ab0d1e1a2c60885cd12ba26a412986031e351eae12594211356523c4d7927d136246444d4826f0f5549f6190927ca91f50844d5824b248226c4a4791d11351523e125826f12ba44fca3cc77912d1508675589b120da33f497e89af0c1226144d490e9081249be93789928f5725d4882895c8f0b0c543d589a924fa1e144d8527d9d561c1c4d591670cde26ba3c2d06d0c121e123d5c315071209ac174877f136241b42e685ab1356181c3c2d27d135d1dfe755913f09570f2c14d44618b4e51e42e142b98dd21b9c09d9420856f14f476741c783ce066a006c1c9038d001e30a82f7095611ec00682c70012001c22f82b70f0a1eaa006c47b058e185417b80eb0956003405187310efe1d0c15c818708c13ea601c80ff034e03840c78fa9017952360f2850d28a9521e25689b8a90b128428789b8a907)) (q (ReplayFast.packedGroup 6 0x18d403145d78b46175c2e682931bdd0df629b880e80c7023c04880dd00c639141638ede81bb21fc157891480c7032c1cd809511020df40c68fce800f024404a80cd0c9a023c0428093123a3d446ed94b9000e1ea403180650bbe129c76b8e591eba3d6c06e82c703c632ba031c08f010a02447aa8ef31d023fb47f5806301ba0b1c0f184a9195d001e0498ddb012a3d4404780910bb617640038ed29bb738242ed85d91e5937461198de91bc21e8404989411276209c6ed888f055e37426edc2331bd237844138941111e0abc702808f0126376a703c0931c0e0a4c7164df78196024c1cd8df69c1338247bf4de98f420bb406680931bd244fc1908315128224ec447864d128a209c157862f1c1e3dfc14a8e098bbe3cba6f4c7a105da08cc0498de9128224ec7058319104e223c1578e09052a3742704c0cd012638242ec86531c1d3846157888e9c1737a449d8941019a030c04780270032024c048864d064e25144348627297e09ac317884b111e0bbc2e988cf0dea0e442028409250a20140a588f9123204940c38e8e9bd3030c0478093257a4b0c37286e9280e0c9a6e8cf2b0bbe3da23d0c2ed259208ca176c233019a0bb43d08dd1052e0a549bf8de89ba316ac6e894bf013137a632785fa9ba3032c1cb8e108f43382c6f2823305da37a406686531ba21e84a7f4e0b8466189c1768de90196023c8f28319072e37447054de9811e024c748862723ca52fc135868b05de1ba42ac8de89d230a5c0618099064e187c2e6868b20aa37a6065839700520a3c7f7893a85db37a41764e298d1e4d8a70fd2910b990bb617682329bfb187c3334dd1819a194c014828f1ba237f2705c0cd0ca624dc49a86311c4d380638183328f431e8449a8dd18bbe3742176ce011c160bb404a80930122387c71483310d6a275471694d50ab23e2442186bd03660abc41b883f1db616a40c64e2d811e024c7484e29812621bc1578f669c3f382c1768de11c3e06cc2ac4e1f812a024471688191dc23e32176c0cd011e024c37286e90e0a1c0c176864f245e387c706881a9c3f024ca5d89371bee24fa706c0931b06247a705ce0b0e0a2202705c0290ab21af41478e039fde2212700cde11bff209c4a088731d8a223a6f0c08f0126427a3d4cf350bbe3e0a119c2331bc21ea26f2c0cb1bfd1ea66f287a89bff02641cb4de981960e7a6f3c68f236d37966f28703019a032c047802b003200a404880830ab2403c0b986bd02e214bc0e6839f051e194c20e8669052e379c7868e350ffd379e0478091039a39043fe41b3812a024434681b30ab6155a6f2cde51bd21af43408de69bf71b9c24b4de98d7a14d46f34de5812206d42ac86e90e0a1b9c36a808f02e605c4a0887fb01960e747204de19bc24b0c35f92bd0e0a37946f3c91d1242180c48d4de1926637844a2860312761b046f2c28b0a2d378611980cd012625046f08de5111e379c19b8d67104e0abc6f4828b1276194c6fbc63b1ef937a6047809106e6473c6f44de78122024c447808f003200a46f3829304f20a5c1b9862305da0e446f4c80502ce058c71a4de7811e024c6f3831905cd379e049882729560abc7884de58742378e065839a9bc325040668019012600a44528321213a223c41382af1bc252ac13c8fe71276194c31d8f129bc322941198387281605b482c4ddb8526116a3d4c083119d194623e88de8467376c11980cd019602540498de1127644fc1cd8e1f258619443d489349bc338542ec90769bb708cc6ed8e149bbf03343294dd1819a194c014828f012a37fc0498dd11c06176449a4ddb80520a3c065839f0f4224d42ef8dfa8f43033404986530f521e826e8cdf70c2a380a3d4ce070c2a389a3d0c0951c3d08ce0658e1104661b041cf42339c22032c11987a10a2f03347d842338466384470a80cb073e4b0c48585170a2a1bfa3d0c28b073d08ce2ea8e15019a032c04a808f0056006404882330f4237446f08e2d0a7641842c2855b0aae1a3434b85f70f52377c20e8e2904391ea61e384a708fa1ea23d0c7a11c2137660d482048f4303340658095004e02440af85850b0e0dac2ad944d283508ce7088095012602441198de91c16376c706853d0f4108ce6ec8233012a385a119ce110f4203340658027046611640af86c106d617ec327905512811e86065802702be033404a80910d820dac2fd941b0c9e1a5c23a9055123108ce70a83c7094e38442ea80cb004e02446f184270f4242540af835d06d608cc6f3853d1c01378e1e384a70f5137662ea8e15012a02446ec8de51bc214f425683c71bc61ea622e87a921f2109a6f1c0951bc2023c6e8847b1bc538160498e04aa0b030c047809305460bbc1934cdf811e024c04c8389062a337c37282ec99bf0e2466f5503851617f434c8374a977208c49f82af111138b606680cb0b0d38ae015801911be107c22c9061123138a60158019214a113ca5d844a9bdf02446f780931c12025471480cd0196540c2ac86e70e0a1c0c32785850aaa38b471586151229540e06680290d7e194c1478dfd9c5a176c6fe5501819a193c21e8652a9ff024c70480951c5238b430a8941245e24d2682c6251a0953f637486f323bd5246345868f2921351e6a38496a9f70a2c18c829aa9f3099ca0c51738c463512686c569081e45cc6865189805e139466991890aa1) (q (ReplayFast.packedGroup 6 0x38c4708832d1c624184a5f8e2b055e47c44774e2ba0c247c440a4e11908652fc15788069c1f102499d4dff904652ec6ff88dc9bb718946ed4929800e23d430488ea90c3001c430892d0c0e24a2430c861000d383690187f69c170e1c82c8cda9c131fbc450889b112a381443a4e07811e024c3118e949c0b0abc6ff4e03811e024c74a4dff812a023c0498091013a397c71e8459030e221a6fbc7f9103203747184de584de4dfa13fc095011e024413f8de51d9606b47214def8a4e34726f4cde51c62033404780910c2a38e41a6824b26fe194a6f2c095011e024413f8e8c9bc31bc420480cd005643a40cf84469bb715a420784989ba304641a4832d069a221495388829a3745840034cdf800e21143048607107a20bc91e883e997f001c48b8609121d280e2b185271a51247631391e48d73006401486b8914b149c8d748a3800e227430488a29107001c4418609111121ce47089151dda2352430c6050c1224da3f1d27d19b51ea60038605117d1e8600387ff0c0a1ff20d9c0071046182440e40078366001c49346b9863209e2328c095011e101424945e78c4219922ebc0cd019602540489466800f001c066802b033e001c066802b267e40ca28bc08f01261b9437482ee8793099c19342ed81960e6c72042b38a6e1b52119c833106249ec41e41b3800e033401581b320664f8c0cf41b3836608cc41382b325ae429446f8941111e0abc176891908b2032c04a809307363dda176c0950122156c2aa890b0ade4142159c1b30c5a429446f894112161acc159803512310ace04a80910ab6346c2aa42338366429446f8941012a024484e82b30c5a08cc2ad8555121615bc8dc4233914a246422c8233111d0ace0d98623249108ce3168233212624ca119c8690fc506ce4a089451ab21acc4854063863253f428b400785da001c03182330365018e031893b1d4225020d9c3370d7e4af49338de306ee1ba40b29058800f018c17680cb00520a3c66d83971c060bb466d8063000e01bc15988a50366227a159c06300520a3c176800700de032c04883a1072e0acc0d9887306621e8443986b901960bb41d0839700c600a4147800700de0254048829f05423e24125826f04ce0bfc49988270b4a063448c867d099e0b4c2e28cd30ca106ce065839700520a3c06680c3012a024c048829f0542099c3d083270e0615640d985870ca6179c6ed8f4b0a7a037440c42b381960bb41d0839700c600a4147800700de0a7c1e48267103e0abc49a406385da001c03780cd0196025404885d5056608cc35e80630ab20a2c1ce86e50dce1ba438287030b0a5414327855504ce175c44388211c1a24fa2ebc88101960e741e482af103249ac40b43c9811e024c2eb42b38baa0bb4003806f011e024c44783c905664b746b388271bca250415785d79cba00dc06c809501263ddc6638f748567001c03782ed0792223c2ea83430196025404780930c5a37fc1618861071a099c434839705de24cc31489410f52175c15993a28f5324cc04a808f1cee393c71585bf1ce5175e06c80371fd21c9c38c82571e42331c79143c9911e0cdc1458d6705420a7c41382ff0496517c4a042ed800e01bc06682ed0bae1ea445283c914060a2c48e8cbf0bf5280e00382ed0792209c3d488a5111e01bc00c80291276337c19082a304f2280c4a0862d1b4b16a44364cdf800e0bb449d83c9104e223c4a28941195f16a4317886d855e18621e4c5d7000e0bb43d488a500de023c18a909d07920a844a289330516180c49d47a9800e0bb4425808f012621b465783190f52223a657c5d7000e01bc00c8029195e1b04145877304f20a7a657c00705da32bc4134611806e18447f487410e5d32be00382ed127625042d483a1111e0abc9de8df690db0e842eb800705da01bc06680c3012625144368827064e0c1c48e893b128219343178e111ec9247600c80290d820a2c3b98f9e90db001c176888f0fc7212c04780930746441417f824b05cd175e00382ed1d4622942eb894510e6032c44783970fc641744258091123a21b476e491d811e024c18387a9104d1f8e00382ed1d46229443980cb072e175c4a2884b011e1f8c48e83070cba152c73c491d811e024c7b087791cc23c542a547e3a0ba22922ebc00705da175c447887306321f8c413486d9096061c48c906123fe23e22ebc00705da3a8c42588730196023c049888f072e175c3d4d4d505cd175e4258827252238b228bc08f012640a21bec08f01220e2c10c81d30dce0ef418a809885db175c1198fff00de0df435e82ec86fb08cc06585d7073a145c037802901220a3c14f824b06fa1e8677485df1da10df61be883e8baf145c11980cd01221afc95e92c31bc6540c382864f1242175c81389348baf024431a8ef08a2f032c119839b00de033428b85d71ffe0bb40d98587106a483c41b45d7a4ce14dc417451780de145c933809b0a6e22ca28bc0cb04660e6c066809500523ffc17686bd03660a3c3298587053e092c1be8f510ef23d2c29e886286fb1de443642ed8196030c04780270032024436a85590a6a14bc37386e9282208ac6d24233819644fc1cf8cde80c71af482a8516800f37a43d082ed046603340658dd1227e1afc95e92c30dca1b9c38286d50b0a24746f0881b019a032c1cd80070c9a175c7038091012a1554a5d837d0d62) (ReplayFast.packedGroup 6 0x245440c8327072e24aa06ec1c5046641840a080071206235422a88190d72243c30288ad122214b404190db01ba3ffc8e7828b0ff2430c15046b984660714137883e88ab381c0e24233838a1154703823288b704e49af42338fc6001c0e286b904660bfc1d1845a8d730e3c09c901911d22432119c007012a02443fa87fb04661ae43fc47fb812a024435c881888b7225c9018898846711543fa8007012a0244119855b0aaa0b462b788fa846708cc46a809d011e024c06e82d10496116a3fac7fb0dce1fd23fdc7fb0496023c049881b123e2204157845a903b05c415147fb838a08cc22a87fb104220543d28eed084220723fdc23311ae247c44087fb10e70274a2347e38466071422a8007070e336c3858b4b04961f8c04a80910d52417c37e856f0c5a199c378861f0aaa21cc48747e38642115611981c5000e030c22a8cbf122e21a430388ad122209bc041949305460cdc66d832688ab032c061845510d21f8c1938863072e2384482891b1a3624ac475880e9a3723ac449492b855e024c1838f60923723ac43b4905918623ae0418d2a91c32224438893f1d8a208a431c0c310d20c9c0478093239e20dc46e88032976208c04e8e5a906f0cdc00380930c0e20dc43188e1060e23ac1578f5e91d7524c44248e190d2524c40f4863a92624d241bd493113d1f8e3f1845588aa001c04a80910d73156c8088554846703340658095011e024435c88370466046447087ef0abe218c70884550a660e6c327917d0de6392c7e88fdd26be195c40148e1811e02446f4892b039a018c6fb4837838a20dc495940a906f071466d8337106e41d465f4837812a02442af85550bae15bc113870d11d51ae600386b9106e218c494851f120e18244804863812a023c312917c906f1ae43f7c007197e245c30388ad247a244235ccde9214a2432119c095011e08cc6f488e11aa6124a119c1c504661bc42af886304de32fa119c08f046632fc312849b080a22b2119c0950122334c26782330c4a13c449444559236001a119c095011e45f20e2c095011e009c00c80910d7204640e287ef029652dc41b85610aae1a5c119845491d7024404a85570d2e1a3400386c5019a00ac03990330c9e17dc8f74455800e115445d90cd10f6147c43e48bb91d620ca22ac0071a36211498e860907ca172c41e42338032009c0a5856108aa0334065802b046640cc9f78584902f205c00342338032009c0a585610122025404794b70aae1a5c0038de91176046422a856f04661a342fb862d22b2001a45dc019004e052c04780910ac202542ab8697296e046401583e5083e173412593fb0a3a34743fb42339bd2001c2e587a901064f9c3fb8233219a22023d4c7a91175218e0038cbf122e40243038910906f20dc35c811912091fbe35c8119000e418441b87ef121e1814456891101060d24195834d10c6092c44ec28b053d1fbe83086b9023220dc3f791f3107f187c83085d3081222b23f7d061000e32fc48b8607115a2444204933b04960d2c196887e838b1ae43f7821b038a1fd62eb890c8fdf1ae408c80270032052c8308905106d1ae635c883f0fde418447f80068fdf1fd470681fd000e0254048822704361c242ad85550b1e024404a8557099e15542b790611b521fbc419883d106a20c41f5851f09dd1fbe00c90610056107c7158897113a226444a87ef07d6147c0928ea89c570e9c17f88fb91f619a26d4c091012a155c34b86850db2187c2e684210dee0b741c947f5a0c2001c3fa88f52406241a3fac00720c21fd447fc7f7043e23fa474c08f012236a23fbc8e90a3e23fa3face0d000e181c83080cd012a024410d855b0c9e15542ab92850ade163c267868d1c5633fc1f28e2d0fea1fdc2774e2d9c5a48244774e2da40613cc09288349c57033401588bf206617da708c007118e182445d4e0d812a023c706917c92372484304891a9c1b37a42af80cb0186006401486250c5206cc13c85d7044e0c9c1cd8e2c9bd3157c85285d69257188485280cb0186025404792c7092e15b41154903812a4f5c456483f907e243435c88371206033406587090a56158c2c38596907f20dc470883f0ff20494482d0cd10fd20fe41f86b8920707f40038cbf122e181c4568911010648f42d588d5297e20643fe88e110021fe441fc21b1219200604e92108ffb14b448146b98d72001c456808319fa14740bf46b9811e02440e680070ffa1ae440087e9108638c441f827e91d7147c41a47f7a0c21fd428f87f690bf147c4824801800e023c04881cd10be001c830880111de49e448f851d0ab6347242fc08f012207347158ec71bd11ae60478091039a41840038e0d011e024476386b8907f185483546b9800e1ae483088331a1220d235cc7fd20c2001c41f88eb211e181442f88ab11da0a2c04182a10d720a7a41fcd09250e24023fed061011e02440e68007019a20fc4948e390c1220f43fe8e11125538e60478091039a0334422893f1c22200a41fd061011e02440e680cd107e211449f880311ea3846718827f024a1854721483fa0c2023c04881cd000e03343038e110c9a1ffc49a88ed107e38c413f8615024a38e2708ce111c79390e3278e389c7b21dc041817f0a66220240bc8152406205a715d0611c1b38343fa4e118b56023c04881cd1c2220043f4832d297e3a7c3f34e118b56)))) (q (q (ReplayFast.packedGroup 6 0x26400c80290106063413c882b04ff0c84151418d810a001c0d986050196063444f88a1079221d4762884e831b020c00381b30c0a02647058cdb28160c849638119027207f4150828b0f4243f446c4085813206cc031818d04fe02141b18815100e1f8c3f3881b079f159c10d93ee86c709fc0428083031a001c06e81b3012a023c1b1884310664ab4418849307ca22ec81e883486c74bac12983470cf217141f293e70fed021600c802900c6063413c80dd013206cc04a80830a5a4f5c1b18481100e1f9c408832f1042116466e909305f60f3c0428187223d0f3e04a808f01220d3472981ab1d99021606e80630366208422c85a70fc202142df824f04aa45143c1844f0e26108c26d83ce8903037404c81b300c606341b1809527ae006401482790196030c04784811062210c3f4809d08b2120c2df8e52890314b404183a104a60d1c1a68679023217141f293e70c390d8e0d98063011e024409d81cd043620ec40d908b1101063613f8083000e0e840d9860501960634442836307930cdc1e44363909a3ffc7fd851d24ae05f20c6c0070742018c0d9809901ba032c04a8363072e12042d387a510121abc1989123031a3e223d2c095011e41cc15793a31f8a18b442c86211bf6179a240c08f104221bc7328fc486c7001c1d081b30c0a032c19b8363126a0f2614586c125fd0d8e8e7800701ba09fc04180630366181414e881f0f42061c833429d85164174150427f80c606cc066802b0f52203c43b88c3055e4e8c7e2862d10ae0a2c9b54233828e08ca031c0630131071688288808367037493589008133001c04c88611c2209fc30480830366220c0e2829d04f60a2c43586af28f90a76061829f07920a820e2c0990366001c13f86091c1605044949203120106ce04c8e11000e09fc304808310c220f40d988a3038a09ec145936d10d5071600c8029038906ce04c800704fe182441e8e1101062184061801900520e8424081b304f20c9c183829d04f60a2c435832b0d5e3fec1d383490a3a07f408c904d06c5120604780930902092c82e82e689030264882888284ff09fc422808f01221e94401813909011e9613f8845111202647088083000e21842ea80dd011e024c04881871c7e3b646f5803700ee1c9486090f1120e3b3c901821f051623d428e8fff0282436a13fc0991c2224b4041886104fe200c3f188f50f4a0464847887105161fbe8f9829e8fc7001c09292868f4b0264708852d01061e94451817f044e24823d2c0991c2214b413f8007125a020c3d291af099e241c3568889065a44142dd867c8f4b0e8406580c30c3b08ac0bf427f813224b4047809104fe12060e6821b124109fe04c8007023204ec9438928838b0a8414f831504f1026606e80c3012a023c049827f0f4a11dc04c893f104611646ff94bb1006397c2408845038a0b2c7b1832721022482240d1cf11c1071604c91051111026606e800704fe1e9424084590c0e07143f787f301321fc417f87e3055e517c802861d0496195c2d193db0b9d1f8e3f1881e8fe3001c30387f1055e203c40f87f981061fd614582a08fe7001c0e2827f0f4a12043f780c3064e1fc415788168fe3037422c80950126401432c8f628fdf21ec901887c8fc7033404c864f26a9120624080dd038a23bc00387e307ca217c8a647e38b564e6c99d88430496441444347a58f4a236c240923d11851e963d288c711121e9400388dd0c4a03740e288f509a648f420289370afa1aac2d482b50fdd1e9613f80070c0e1e943f187f110ee48f444247f1800e181c3f9824b055e517c32c86190cf23a7a3f1c7e3000e09fc3d28607114e236404187f10496026443c828b222a517a3f8c007114e020c30388d904fe0a7c14580988fc7001c13f87a50c0e030c19387f1060e1f8c48d82af28be3f1412587f3106e21623f9c625296a402420288be8f4b001c30387a5103d1fc644a889f247a224a3f1c007038a1f8c468920311a51f8e00380dd0fde0e9c0fe8607038a023c04886250fc637440e647e3819a025401380190126052c3f1864d11da1ffc0928dae8fc716ac3f1923d265a22ac1f2922a8fdf337c41847e38fe248f43f947a5902248f4407427f838a001c047809310d2189c3f7826b297e0bbc80485d30b460e441f28405090209fc46e860711b11206003893f0c0e24d213fc0dd08b2185c2408657108a23d444492371005071613f81c50f4a1ae444947a58d72431446180dd1bb6229c22c880f0fe20254047809d1cd107160e2827f8d721fba0e2c27f027604641d081c51bb603740618095011e024c19387a5108a237449f88231006116404e8e631cbe0b141a647a5800e037430387a5100e203c40f834d08124cf23d2cddb060e1e941a690cd049621dc70788848f4b0254047884310621fa422c809d1cc509fe04780910fc61fbc3d2827f039a07f48c188c684ff1f8c3f7827f0fe11fbe00388c70c0e50ac45f427f81ba1f8c6ed87a5118e0c1c13f47e38a5a3784694427f914e230c1d3845903fa09fa3d2c80f0d73020c3fe41c59bb6037429d80cb0186025404888690282382c4318327072e241448d823308aa07143d287e708b2061c77544559c122032119c38f0ad64d7a0e2c09501260abc495907b11b9037606580c3038a08cc830814110fe382c44d80dd0fde32fc48b886910c6) (q (ReplayFast.packedGroup 6 0x4aaa21cc68b0d321a4421c4cbf8e124b7a5d7cca905092a6e28f903c8a6314c454d4b498d42432a558c4510f7a113a557c4df1d652a8e29b837a952312e48244a8b827e102c2814a6d8b5608742fb453194da14c43ab8ab094ff44244d28500947f0fe427f48418a5633aa298c53120da2abc536860910822a8a504c119276524d6215823e90871a8489c45318a6229b23e4c53506f51b463e4916a8a6314cc2988709126a165c2b18a7f24662ac2298c9350e121b442988a8b0d7e165c51f855b242e2a42420ccfd1082210c545851f14fe102450190a1027e04bc7fc825f114d25762b18e92913f1a8c44f493f8e1215942ce4937881e45aa49ac56f20a22a2a349c62707120c54938419b8d360cf40cd8692925b24b464f863b194124b63188635193924aea4c813d20b124a604e82d2924310148a5491f8e1a344248dd4c90cdd245e2b484fe922324444e489172626274a1a5c32d0695245e35f81190daa1474297891713d52446488814102321c0c4f5900f0a3a245e82d89ec922327e40a089eb122227c438290450d7a24568b389f4922327b42689244921f0d4c3479044921b16948444907844623fa482c4a1098d1cce02183f10e660282481d4eb0b852406a4581cc91f72ebc5df48e591ca23ec82b838b097a213438688ff863e0ef2472c06d00d607e425e839f11ca506c329472d89421cb247dc1f9144a02441cd94a12102158488948f58d320cfc19e90dd229523be381921891db1014a5a48eb80da50f2474c19b034207cc2a848e1988640ca46ec02d00624de4682841c9017016c40548db81de02c21fac5bf00ee450c1fa48d9a60e433c9f948d79412426c3df42bb89520aea46ac7ff09424502469c1d300a60742468c0c3019608aa06ec5630282140434d84e109c60372463c33712ba4f4a461c3890c4652ba45fc1070339079e08381e7033922ee07788ad80a602b221ccc43087122ae01882be914f33dc2e748a387c211ca450c6210e12400a44fc7091ac1226e2708d20913350349878cf721ba4dc244bc53724cd2256385862324150d662e785d30d321bcc1ac489388224632444c38706b5221e2d5938c910b0cdc09e8356910703c415048818722074243fc5cd0de62d2a43ec38d04ce2d2a43dc49b092e0f4c0c54879844a167a43bc09500d64a7a43ac095096a36fa438c6f5077121be386838b1a0d08de035823690d71a94a01486988063d62431c38f19d921863a5812890bf0d84286904a90b3147c93b484fa80205d2426c1f90b092116373883f8dca124241ec629219120eea2886fa906f1a6434583749007039c40148358dce51b2419c0e9169120c61c390588f331e646dd8db717ed20ae02b9458905312247f942358b1e08d211bc2370f0d1e9601e87a4886f01b406a802b086d200e17b91028f5b12dc401436989421eb2120c24106d20a3a411c1df1c9908d625a82348beb14ec9f045f1831611bc2af85528bdb17b42fa869c8bd717ac2f8480783be201a410c49f0989207e40b85a09037110c21548198e76131240bc6f10cdd038e071874e902b1d643d18428902317cc0cfc4bb033d203e0fa815e901b0e8c10542b181ee0ac2404c49f0786117a326c4bb0c99201e251900a9007019c07a80d48f0f1e1c6d147ff81ca02f23fec0eb0cba132a1efc4b507bd1fee2a690388fe711dc93a47f18a0233ac6ad407d80fa11423f5c623063253ca3f4cec71d111f9e8cb82a28fc7038410147e1970a25fc0928a5e8f5315b424847a581ca446c24347a1a34a324a3c1c4a109951c4e0e1861c8ca3036480d461d80a6052a27bc0570d421a8c27b454780b6052a27bc3d329cd121e23c9016854f1a84351801d054d1206072911b0995115689e84c687930f4c20e436380221092176c2150b31071610a859a836728ec4ec8253160506362c185d701a905de359939081bb4f241ab40998a6a09da031c4870a8e526a003c0630132187c066817701ba0634003806301321b146ed90a526e5063604c80dd031a03340d982ed000e018c04c80dd003200ac8b5841926fe092c84180cd004e00a47ff834120660d8c34683c926d618b422a834d1fee071408c851d235d1156834882887930a4490943638b561a843b9869d052613e427b817a85db0374031802b1e32063404c80dd019a06ce329866905fe0e8c44940dd81ba018c04c80cd0c3e05de137943526fe1ba47c040dd819606341cd800719fa037404180630132001c066802b05da1474041861f019a1fdc384844f1f02515c2f9937f0d8222ec9c4837481bb02640418063000e187c066802b05da03740e788fe81bb063404180dd0a760264031802903660bfc18c802b019603341768177000e161ca0288fe85db1024296916b033e11320bbc0dd0a76018c3288455000e3ffc06580c3004e00640a581770a3a14cc7fd822b05da1faa0d9c26f26fe489a0bbc0270032052c9608176831b02641238062810b0c8421040638132001c00c8029036618140318085031a2034407881f0642020c15082a30516336c13c418d803200a4031818d068609e40d98253010a001c3028363113e224c041829f05161de44274363803200a4031818d068609e40d9825301320c8415180830f523f9c3bc8856831b021404c818d0f52224c4178e0b19b6502c190828b02da0a820c6c08500c6) (ReplayFast.packedGroup 6 0x5ca2c5089802e507a841c017286541ee00b90e4a0e7005ca175061802e4f22682c0171a09414e00b90dc88e3005c2384dc3802e370a6e3c0171b8d191600b86448423005c1084a25802e2892192c0170649408e00b902284c3005c1304265802e099206ac01701a900ce00b80329ff3005c7fc486b8c5221aa760d2c3159d338e8d38d08928731e42aa493d8d5a134419888bd237924e60c082a519c524c69018bc6922f2c943048b288f4f015c3d349098c5202a4177446188c2198247bc3310d5e51f49018e5306c123be56d860915b9232e9018bc8916f4b0c565488b8c4623ba423c51f178d20e61f5922c86972f049f88bea82632b3c531898323fe2eca067c01727e901b6310901480d7005c047861d00663fe4034c3fd122d019e00b81430261005e00b90611071008e1e083f0802f414c0358067053e005c13788470496008c08c834b1115008e0348838802f414c49e80cf0642250c18a806b00ce0a7c125806d002e008c4988279070e3b0428e88cb116e242447b84d109e204648e883551bce24e2760cec120a7349c829883884e709cc3139434a0d70e1c38690b2927b01ac03382a080d3033c0348067044e05d2106c70d071624f2103c20d0172081a830c53520a7033c0348067044e05f2828c69b235d413631d93a29a6b157469a45299eae14a434691ae9fdf12842124fc58d3614127d8d4711f8935961c882e8920314b44808cea99f30e44054862905e1242629b8908918b02e405e48bda5e213ba45bc52d02823592067c067019e20e4299806d089d22a60ef82049123349c0be439d828e0e3ca58869b06a903462958d5c819f033c06881fd074a2242068c8cb00d2019c8bc817d01a222a4295883881a3147467c40cfa25a4134067839d01a201b403588b7249e22f47c740d180da01ac06888c50e063e3c2ac86bd117b3fbc45e40d18caa034445e86031f1d0346068806d00d61af47d8504d8eae20e2814c62310d519ae384866aa04f158c2cb4891912201b441c8533209137be2b18dee95172a2c296852b204e41348148be10c122f6a826c38720b2525467d502f84260e7a813d02720532a2c297852d0a562f8a813ca8b0a560e1c82c935d26322a2a111c22307793a8e4968fe295170e1c0a090591aca336c5454d6580ce01a40bd4a8b8282359434d916f1d460e1c8138a8b02460ca45ef8e9f13e13a8e24a90271aca1a6c0a08839070e41647518b2315172a2ca4c83f928f1409e19c8d64a04318948b8501b8ad6141a805c62f1fdb3ba432f4f7b9fc63f3430a8f7a942b285428f8a0c8eb711ec3ad4feb99020abc5a84fe98dd61b8c3324fd1997244442b2823e9f9f4cd464b925f19413ea604891f49f3f14e49658fb293db27b401a89e88dbf140436f85ec9f13107420c8f838c4a40227bfc3d1088203248194815902a05427bbc4af08513da624f847b098a44f40514f678c46073a7b2c5271ec7158c2834f619ff21412242c3eb0909381e0448e069ebf10bc96e4f5d9c8a140a7adc6d90d3a3d462738f509eab086c2b388809ea313940194f4b83d608aa2f0c4a50bc13cd607b83ad064d3cbe2d081ed0b2d3cb68d985470ba13c8e2468ccc9e433ff46474f158192031c2c24e33817a2aa401c8e3282470e340914f13896e11ba788c09320413bce2868da29047127c074882321693bae0f88cac9dd311e430b4ee18256073276fc36b051d3b768b38a289db707a40af4ed9839a075c2b0945c9daf40bc6d14ed381160bcc8814ed18de21b949fc49b9937200f4a744ecd8e121594337849701e23b1a431c69b09c2138c9e488629d971a3c34c85f89d8f125c8c984909a471bd437486f30a66348a4c8c991134e268401a89c09d5312dc8864e9789be3a562959259235d3a4e37486f323be0e444d089c30d6635644e04e918a4e33fa747c40319fd0a0e19f82829d1b14b44344e898a5a354252ac3191d11291652a8959030e291243dc6f50de621ea744c6e908413a0600c94a89cf30c6421046598cb20e8a720ce41100939de017801f029539966a493969cc7022429e84a9276d09a612d82690065398681d85469cbf49b45384e5d8dea1bcc94285d09cb7421c7254e4d834e0e92343c68f0d0e393272cd1e71369394e891837f1b46428c8784e4f821e203a726c6950d36466a188d0610621392e47485568227044c0d04e45825e04fc0194da983b636a2721c1db1f5138fe01e88d89c7b03a43c14e3988d246223f1c1dd0fc537ae0168dea9bd31a5c6f44e31894e453a404c47910110ea61d49146951714b454544398d0610e24aec70d12b938b6314923091871c2c4614e2b894226e2326c5f30c991eb604a87ac8b9315a49e8423d847a1722708d4d329b1383e29994c69c1b142ca434e0b834e5202679c55d19e522ee0e188ba83cf06e40f34e0983de4232703c4ad1d2d37fe19f94389bf70e24a3d4df78c4651ea24ac52b092937ae00d92f69bd31394a344de18abe5122039c56500e53766313928a867b0cf49914dd1a2d251526dfc42b092d1f9e3f382a09b7703bc6664db781de462a6d7c05920a536a606d8dd89b470784a524d61842600926a9c4a908f246749f2877086e30dc46214d2b8aca20fc2d04d1b858e529a688c05707a6122420d4d0787520ebc37b4ced8a9a4092390c68d0e41337e30f86470862))) (q (ReplayFast.packedGroup 6 0x20c8c887f5053e09a419393e110f1465e814895b23134f1c14586c1000e14cc04187f5053e46248c8906104d246cc806817ea3230cfca1451898db21a8c26f90c7025e36ba814d0290d8a1e644ad918918aa256c10d8533010605fc08c813b1a1230b28c4c60718a6181c10d8533010605fc08c813b1a1230aa8b0c533208543c61c582210e1a0ee41ca90f1077940a64ad902922c214cc8218ee0a2c32ee48a1c89b108143c618f914301a940a681490f0a28710c49288a25249940a64ad886f072a0834003831f01aa473c76c9029228649ac5e951438af24942878c95b12623b8610d828b0d82001c9e38533010605fc09b90731dc20dd2865c083027614b4a6b5029978e3b6614586c10716086404187f5053e0c5472986970d221a6434185b3106e0de43db91cd02b204dc76c4e538516394a770c28b000e4f1c04187f5053e0b948549147064e46b4770826892b7256c641860718fd256e5ed828b0d824f1c5a8895b152e0cdc1bc8a65800e020c4428a649cd70cdc418895d020a0de2729c6c10bf2506c218864e94cb260c0ac803293df056c06a4983850e097414f488584da22124aed06125f9256e882824b279909861c68337288209841a9494da406536a49ec6f109fd233611488fe908f12545ed40dd81ba0d8456e8201108e2f8c59588cd228623bc5ec48cd931a2f0446691ff14e123367648bd90ab61b6438588cc908f0d844238be2919b40a4464cbf51d8a27ea423c0dd04020e2ca70420186c22f8c1b08add040229c442380dd0e122cac19888c90a56158c5bb8add0d6a4562464c98d10bf47c45e0484786c208045958add17d629c419887790692432c08c912303023d5241ac33b21e108061b080dd0e122ddc5958add0d6a080428e8835131a3b245ec855b22b120d63848b7715ba1ad42b3915884030d845f580dd16ee2cac56e88c9119a211c4c68ec904022f6441a8bc084031ad476483a5074641a437f81fd03fe080417b84b10ade4edc49f93f12079211e35280dd0e120d845958add17ea4324198916117b21b648b18e9f13f50d8606e9189127a0d8442f884716462f6c41a8ec915162994957889513dd211e8c4893d108e0d8242fc0dd1cd6462449e8361130e2a2c4ad8895255e2532423c6af276a25721b0c93d01ba462473591971306467c42383310d5e0d8442f8bb286c3147c19886af06c20d7c8c88e52a33f2c7c591822723fe502c52351979ff624f288ac38725a124f606e918915aa2ad449e8a8b1462225488a51938ade25728c4ce6b01ba46248c9919716461abc4c293b52246466e0c0818720262f428cbd1930d5e3fec28e93b50ac649528c9cabf15a633f428e86a9231b1c242b19159874a07f48ac518b8a561c242b1859aa313037467e893d25962db428e9182908f211c5dc51778e1245da8c1c3a503fa1c241d1905f05fe15bc834859b0c5a1bc433351778aca1682878c567043633148b188a1194a47649064e6b9cd645dc87886af1ff6147409d8d3722fb1bfc8bccbd10ae22f128bbce6b21e24b2c7fd50f181ba43c473551718ade412a8acd3b50b3543c62b387091ff6147410d90110b3542261c880a90ada074a735c0dd15a624f438490c8927b2b349018ace81bb24f406e8add165639ac4c68ec917b220d6825856f106a448a735c0dd127a39ac5ec947317c539ae06e9142906b060480940dd927a037441a8e6b122e45648448e5f23d21824764930517ad23be2ae870d11dd4226735891722b220d406e893d14d2261c764930517a523be1139176906b39ac49e883521e218243549473179a49a45eb48359cd61e64003893d22e22f6c28e813b043645bc864901b0d1a1a5c270883500ae4d2c144908881bb23bc8368007127a45e43048ffb0a3a03745f05179a0da001c49e91710a3a03745ed48ef91de2b52431c8630a01458619886b517d645845e050d98e1a4362477c8ef20d924f649e8bf715ba3f3e35a8d5917e924f673594db0d523f3c304923f1cd6536c48b86a91f9e18248ac893d17993f3e5f48d591f9d45c67fd915888c318c423051698aca21aa8b0c4d30cfa169c5fa515991de2b528a7c567043607447048178a28b2efc5b58db113d5450e9358bce9307260c4c04d2da98634b289ec9ef0aba44f28a0c4df0aba4f2a89ec9c913de137c981513994d644b695789f4a22b422c4e950fda20a2caa7cac779157d3e4e29580dc951705045454e6ba6661b2a18bc31701a9331e0728cc69cd314ac1154e679cd639a423d84791ccd39a67c9847f1cd139ae7358fa708fa3e52878c60917c143960bf817b041e057a865d0cb14e124261c88908a1bb3fe4144934a922f245c595489b8d2e226a865c25313f543262b5852b27f1431618f80d49307263428f89829ec303c40584017802e3d82788c0171e213ea600b8fa89eb7005c7ad4f51802e3d427aec0171eb936be00b8dae90c7005c4314269802e09a2722c0171c89348e00b8d229ccb005c732419b802e066a495c0171255246e00b891aa187005c95f40dd802e0372453c017114d23d600b88f490eb005c43a48dd802e2372859c017233d231e00b88c69057005c4154787802e1e1a851c017287d33de00b8cf6831b005c0c6509f802e537284ec0172995426e00b93c4a12b005ca4c4f33802e3cca44cc0171131085e00b8216a11b) (q (ReplayFast.packedGroup 6 0x295c5eb866d17b61a8c027852d010604ec9ab8eb3057a0902336ca5713522f6c5eb804f047a001c296808318923a3c602866d18de0a1c63a8c6309b2401c6404c758a5a34dc8db8cbc98df0a8414f82ff0632092c4948a1a8cdb15bc9778c6309be157469b8cbd0aa20fe4503866c97af4bb452bc22314ae020c302804f19fa147415e8c4b0a3e308c3518c6f20be15bc2b88bd718c931be09d93571d6609060bd817f08161a3434d84e30482504c1ba4bd79a6e404c2ae94b3196a071c0be4a57809e18145ee42378ab61bda111c23d0446538419088c084472f5c11e823714ae0e5411184bd096e33cc5b084bb188714b4824436587164bca11bcbd7047a001c6218a57072a088c25d8321258e020c83294ef0542112c151836506da0c2411b4a5794ae08f2621cbd7047a1c2c19088132842088c33784bd096e1bc463c855516c1295e1908a5697af4b5c11e4b79a5de318a5b0c6a922f92d3680984b51455088e3858007064a03544608222954334d48e2901294af1c2c46083b69457137c2ae8a1f9c96041c2ab49fd8c8e17da460c6f3118127be2058451009a141a28dc4230a3521e6384853310f2191ca784879800e14cc43c82ed01a926d63799316935f28aca7785ea82931c249944135829204d24bcc3d1269110462b484110a0213fc1fe8e44882315a42708ff91c8a1044283494d8b661a5c2d88e450a01231e10b813702e9179e38485e6903f1c241d283a303fa0bfc40f4817902e165a3cec709000e188465f891b22ed096e37886e70ccd013e67e823d009e096c363851d0e121bf437f862d0ade53c21b8c3191ecd08462b382111a39013e19087f51fce013c14586c1000e4644a10807f0f390a762298cf284b70a745b7823d118e096c14593c701061fd414f82ff0632092c1b8863d12f22df44f2892916f21884201856909350a7611e88c705161b04362829d19fa1474965889b19d650944c28eeb20ae2c8c809919b22f23b9a14ec0830539096e14586c1047a001c8c888c704b60e5419087f500fe01ec3cec0d521662d3212dc25b0d8a13a429c92cb047a231c3ce8b6e918f0a2c360800706ea540c1b98ecb0976056c06a90c300fe1fd23cecd8b05163d046c686c123220d74003829d00fe01ec8598d21283610cc6218b3d0d0e451c75c8f6b0f3a3b9212dc23d09d24f1c14586c1000e020c8c887f5053e0c8c830825b06e246cc463851d1e9605fa463c2ff118e417452b48c7874649e43c243718d82001c854839b02b60de40ba813720e5096e14586c1000e540c1b9843113dd08f612d860906e2181411e8007118e30cc7c993ff16c218143048c591d2e46e463a48c784b61814304837118b2134428f823d0d8a1e6445ec533259e13ba1b8c6c104b6182411e800705160dc40d288bd118e2f3454693c71cd64622463c8bd06e2069414586c1047a096c30486c5232225348cb88c7143e49ac5eb494d85161b048c48e5f066e50b248bc15b073522f612d8609047a22f448b91971799245e45e823d06e2069414586c104b618243629191232e245c4638a1f0a862f5a45ec371034a08f412d8609117a46245e648bd86e2096c304823d034a0a2c3608007232246249008bbf0a56226c8b78d5d027e42cc69083d128350dc61b8823d04b618243629197179a47a4821851d239e397c11e870d04b61aa4362800721e2432448b88bd29b50dc611e825b0c120dc44cf8ee117990dc611e83711dc2450c4a64371847a096c30491891cb108f612d86050c1208f46444241800e0a1c120803307f20dc42264901940e112a11ec25b0c122f8448086c1000e0a2c9e3808323221fd414f906104d208f48068327018e26bc4da86a30a5a05fc67f84f91b5d26d612d8609189e2a749008c26935f0e6c6be423da78e001c360828b2322020c14f826920c2394c34c823d13fa10c422548bd865a134445e495b89b231a2480c25b0c1226bc360828b2322001c9e38083053e09a43fa89b5235a0c9c80680c712b604ec48049b58d820a2c8c88007278e020c14f90611db1256e12d86c50c123c8467e47ef8106001c8c8829f0f0e00cc19ecc430899096e12d87ef18de46e462a425b8fde315412d92031859096e3f7895b067a1b143cc80830a6640a44da80071aa2431c65e8c0b07f2391414382a1053e0bfc125825b1252288209ac1350065287e2ad8de91c95231e21592350bf51fbe303833d18a640a44d986c50f32256c3f787df844e14cc67f90490b3e1f7c21687bc8fdf181c5cc87ef237231b23f7c6c50f32020c4ad85330c0e001c463851f18563e4c8638cbd154204641fc8e45050e1fba463c6c50f32020c4ad85330c0e001c4638aa110fa3e4c50f8c2b060e1344278811919c74b040bf48c78c0e48046159315218d0cf64ad833d118e465c5e348ef8ab61682463c33d2052256c3629197130e245c4638bd30a8713642b88542918f40a44ad91970516001c36c8de911de231c67194daa32f1b041459191044e001c9e38e530a66020c34b86910d060a7c6d7817e867b40a44ad833d178e46268c4919e867b40a44ad9197067a2f4c8dcc57120bd0cf62ad828b1bd21b644c386c1000e46444638a69240233f45dc851d0d4632f469b833d00b6423472548c78d820a2c8c886a5110a231a8dbc3f91c89465e4ad9197233f4f1c14586c1000e) (ReplayFast.packedGroup 6 0x1aa494a92990c2a1bf27a5c77914cd27de0038f9293db27b44fb41b783fa04640db4f198c8e19a249ecee5108220b4271893c9deb001c34690dc9dcb14ac7684d2584de50621acc00706b2349483a8401067204d25dac26f13fd22468b584150c3e20b4003930f11212dae0f9858482633fec58140859d7250ac0428131228a2dac09880851d7209bc0108ee5176d2dae0988021159a2984948813113d600845668085177e1abc75c90090dca1bc45da8db116d52ed65db90d70d9904c675c813104de2ed4a0c8130976b04c475c826f02623ae499d90090c4a40ec9bc86f30de20f941a9835b0d36046402d84f509e642342698a1f17693b9699d83870b56001c1a9835b2922016c475906b0bee3b0e0c9839e96db09bc7c1413196da147c5318b6d0a3e147475c8131004217547618acf0ef2092c76890089d872b4c47b8b2296db00845b6931a82630084761851f02612db65b68eb89db335dc63a4b6d96da3fda761d31b1d862db61258b6c9d9b47b43bc89609d873fec4b08e85824a4b648fe4b6d9d9a4cea042ceb926fe09bc75c808526fe092c0108ec2810b3ae46f280851d724dfc12586c50026008476c8ee51d0a2db2772c98523da299a76cced91d713b8627784f509a2049451b4ed9a2d63b361f293769d872b343bc8a60810b1c2c0428eb980423a5e36283609d0b147428f9183159d399638491d4906b1a946b4838f02721a5441a4b5b9d8a2d6a717c16f0771355630389f89aa30e444214ce794aa376266fc3ff26592fbe2d5877307a24d2a45ec3230841204620485630a4e03422e7ca6f0c0e29aa1acc26f06b10346003881117de13fa027c24b1021008645e804f0d72034430388bd009e00842008f191792181c0038bed23564824930856f17ba2f5429584df0fde409c372930e8043013c01088bd01a2181c0038cdf0b9e2f74138825f0ac614ac7fc84fe99bf001c36085ab05164d5469087731966064c21980d498670604a2d40d1917a013c35c80d097df13842718c749557020c296845081a3008466f864b117a013c0038aab17e618ec068841508024fdc7d28be10bbe3d1c143889081a3008445e804f000e173c138825f1ff203445f04aab8042337c5f745cf800e173c2e986970b5a16bc3788e450a092a269018a88919748ec54048bd919600840278cdf117a2aac303887f14f92aae43f8a80917b013c43f804f1196337c555860718662a2428f84d1117a2a62619ca6b10ff221443f4aab809e00844658c331556008402788cb07ca103443f8a9b151921fe003826f10fd2aae0278ce71196008466f804f15563a842984ce7800e09bc4428d0f025a229a619c007186629ba555c007155630ce137888510ff343c43f899d825a33da465c8cb1866181c66f86a91ab230c2465cc3319be1aa44658d5119ce181c041853319fe0f948ed92890232267410d817e9aa330cc66f86a919ce181c62548cb8c0e232a678d3550d820a2c89887729867008466f8cf1186630dc90d907699e300846788cfd0a3e3a8462e4d278de62262678c0210d52339c62c4ce39ea2154266fc021009e001c360828b26aa1dcc659819305d531d6138825f006524f600388f5a0124c3c138803291233fe43f748118b9e174c34b893c8da3416437a801686b3001c2e783590b5a16bc09a415d8c4e3992010c04f0c3e008436881cf000e23d43de83230c3e22643608cdf0516057406a477d8ab61df23f7ce4522dd1df62bd859c8da3013c01086d10c3e20b43318007261e3fe4354877d19e246ba3bec0071c891b4602780210e1239e402780210d8a004c36887091022187c337829705220bfc5eb82711aaa1df444887ef2295224602780070d16464467b415d82ba0de2408c04f00421c24210804f0c3e008436280130da22f5c6aa877d05fe1b14009861f0ba6070402887ef9cc233f428e8ce316d91df638480848da31b048b585ab05161b441ff934a804300840278d510c3e001c44c808302b204ac693817a84833a147178ec30efa3bd2010cd51009e187c003889902b2020c1238021112231d412040219aa2013c30f80071132006c987881111ea1a8487486c126fe16ac66f828b1eb636348868773087e00843f74e5f88124d5a0cfc19f0cc93966204852d1a39394e66680f128d5090612086689bd30e540ad837280431b6c01084209b1b110414987729b172e1c28f8b7c924350540bd48118c3e001c44c89210b5a1a2c476808323f2464414888110cd135569878007066e09bc2be85cd06ae16b409a930a9aa3013c30f930f0d8a004c00382471aa220b43318ff91c8a41cc0198159022e349c0bc817b00fe47826a8c6c526e5090688b82410ca5347641680070b961a5c2d78f5c98f3001c63c4ceb881e35547a94c79806633dc1ff914a98eb187c97d83231e95295e003882d081e40842e585af1c8924c6064824181a608aa11ec5e70c42295c76642238632188c337404f98ea24c41208223009e08f429586a90f7a46345b84c75847a013c1118241126218142b187090a561aa43de915916e531be8558ca5016202cc22593bb003e067a604d0ab194a1142498c23d048224c402787bd8e1214cc8248cff0f7a12e425d94f0926330244988bb89813013c30288cb17752f5e2f3862124e63b3252bc62d22011a8e6048c908cdb480c4ce42418446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c4f24359810a0c84168832b0b9e0d1a168c3ed047a021401082d1158e0e940fe8def16050b4601083ed047a02141ac89d109d60e9c17f89d905a246ea275c1fd1bde27621acc021036608f41f682531fee0d341a3851d0d8e046433c85c507ca141c1ac82ff2162096a1acc2d3125206b41d38ac084530c8438580070a4e37bc2b18f2f0cd208a41ac43ed86420ab635483e6847b08f415689cb0a62008451a8ec514910f9e96986fc855b08f401082ad12ca2654957894e855b08f40d985d50caa021401082ad0c162fec5078aeb0e8202741958cfd0e5e0d2428e8121181201dc3ce42ad847a06cc04280210e2a0ab43bc850309d50ab619789d715be2b0c577885d10b6094c04e8d4305a63fdc1828db5055a14741f683e7181233043cec0831ba91c5611e81b3010a0c842e787790042275c56f8aef25320abc55b45cf84961fb211ec021036608f42e78cfd0a3e0214542917110f1198e19087ec8b9f28cc51e8859146d08f611e81b30042173c3bc8021036608f42e780850cc6020c38a8253225625ea38ad12b1295198e1d083210f0a2304a7045cf92c625ac4b6929d129108f68ff8125004249e428f928715e906ce042823d036513ae4f1825316fd08f6310856908064f5c24d911108963a2481c41b3836608f435786cd0a3a1e742758a788a07020c89544eb836608f404292c71ff614743ce80832256362a11ec0850042275c5758aef146a094c2d38cfd0a3a4b3c2e241b383660f9411e93770a3a147c3ce899a836713ac0d9423d836602148ff8531047a140c1f28a9b1b6a2a1a281d3d919fd08f629884eb07ca2a6c54385bb047a2a12275c0850a0644449ec8450836700840d984eb12aa25ac4b69165129113ae0d9802109d60f942e785311b6a28f22e7c02124f2147428f879d15e513ae04280210a064444228851d24f2087c51b41b3804206cc4ed89c5129216fc94441b3804206cc4aa825312d506ce042802103660f9427591110d521b3428e845083674a242988a3d0b4e08f40d945038c42124c24d855f20724722275c02107ca16fc0368b0286c31b341b08a7312520bfc0e78a7886c3147c5428a75039e0bfc49440858d8a02141b084eb0f3209cc27585cf0c0e355427580850a062fca2e7c08509d62fb44fa850393da3b144fb4273871a09ca275c3611d72001c20ac26f1e1e1a6484d44018676426a1b0c08506c2173c20080210d8a037420a94bf0d2e27b4275860711222f82275d3030ac62f7220ac40106c2105404285cf0a0615ac4f680210d8a037400393030d2e13842718c751dca173220ac4010a06158c04283610b9e27b420a860709d62fca20ac4010a06158c20a808506c2262c2e789ed0d5e008436280dd17da27d45d586cd2606147426f80d116e62f52281c08506c224f220ac0210d8a0374200862514ad0d861b08401010a29ac3028a690cc6001c30f930f1ff220b43f78a6706c30d8420a44eb86561c542679302882b1004042841514aa10540428371164d10564588401082a158c53793030d2e1de41258f0e882b2f7c20a8a6f065610042758ffb06921c5428e8119099e1de469b850307ca2e9c4f88b612716470a5b0c45917a129be20088b10c3e20b40038663261e3fe43f7802115a5105620a88b189d61814200808500422f9c56a832b14de2ea438a9353099e22c45e94a6f97ae2f6a275c401010a008456b8bed13ea262419584eb0c3e29bc5d58b610a3a0d2408c8d3717aa34745b9c45907ca4a525b0c08500423fec56b4a6f8042021420a84ea94ab29bc178c623063229548f5826b1ca60bc2537c623081e47aa448c5632605105630f8a570803021401086c5080229bc06e85cf13da10541358b611316224417f831516e6181c5f9922120d12dce04283a316e522461c8862711212d8604291ff13d90d8601086c500260d82593cbdd0c0a2f6a537c40106e210040428bdd0c0a2f6c4f5cd4914aa0b046ec489199f20bc405381c089d72b5c89c8be4880310042758a610a3e298a275c08509d627b44fb89eb0c0e35544488bf293d72fb444889f493172624303898a89d71b1c01086c506c2004c27589eb163e2b347628bbc89d73b34125937d1e1e0f942d191db09d60d1433e49f79652181c59349ed80422b5c3038ada927b2f843038bdc91230cac74f44019ff6100220acbbb0c0e2efa200c08500424a3c56b4085810a50ac75c43598c8e0352042c08500421b1406e8359080209bc20a44019e9602141ac80210d8a24f406e4359810a0d644fb8359010a008456986af0d9a14740a08d3716c10d667a98021010a1b1406e8f4b2666158c366851d1dea1b14042802101ba4d0c4f68359112210045278db114dd27b64f6913c9ea7008404288910d8a03749a1835915b2274c56d8abf12c22b2c183809d059e0abc55a4f4b80423d2c5694415800e41ec99d4359810a008436280dd06b23d7438680851ea61abc01086c501ba1b3428e84151deb158c0684415912202142b184010a6229bc9f692088803021401086c501ba100420a85ab1de93d767a98f4b9eba092c7a54f5d810a008436280dd0b564cec804841508021bc45338ef59dea4c0a7a9c0850042224456c8adb15a6464c90448919d724dfc13780851d724d0c9bf824b22d60f9436280131ea622447a54f5380422b644e989611596) (ReplayFast.packedGroup 6 0x46e354808509b61b32027c08502361ae4098804f0c122a5a098c11b010a1ae401080850236013c3048859009e18244d481310a3a0084042811b009e18245818c051902423c08c8d3718c633fc22c8c4907ca136424181ab0a8904c6098804e823733f4458804f0c12181c042811b11c621a435786cd0a3a31fc2028cfe91c7046c042923d0f39046e02786070042046c582832b184647c44d5411b8f3a013c042942b10d20cac7fd851d1812252461288e31326239c5fc8a0d013a1de4847824b008a093408d933b07ca020c94a8d9108ae130c6608dd4929347c493743ed87da2ba21afc965207a259a12ac4eb1ff5013e04282551122102402782ad06be0212027c255112202141568021009d0d7e7fa8cfe84ab0ab454e8255055a20b212ac0850f3a0954201835e89b7147467f435f9556021212ac79d1292252c1568ffb0a3a0cac357908f02321de469b8255049e16ec33e895b0232040469b832b0d5e17541568c5d1802311422c84db19ba424c1af82fb1401252e1568021161125261568c82928f1894675485990b22c0a027c409009e2c2249ec2ad00424e0a491c9650a3e259a432cffb10ca087c57348b1a57629e2448c2ad00422c2443ccffd1ff5013e7fd832b0a3a013c1a3486980422ba44b481251a122bca432cee1024a3a141f28d0904964cec57b48599ff6147442c4863844e05fa42cd31310d10e261c4831521b120b66448605190504c630480210261207e95b8aea8fdf30b428f8c548f3b0ab42758cfc8f0b05fc082817c8e2b0d24866832b15751b1e5cd912b16211aae156808519fa020c2bdc57b0b9e18fe0108af10c122baa2e7c5cf0c122e0c8958a808b9f29ec8958b7e8af7147c281c0210a0618245c58af922562a32281ca87171244ac57a44eb9ffa1824929407d881614b403e44bf8a5a3a3a200c52d0a0214b451f8e4487db147c57943a7889e1144217841e855b043c18c82ac841f1b3433986af0d564dbc57190d11619043e1d38085079e083c1d38d25021d0d8690a8c64821f008408786a9010a0d8404186fd07da18ec2ed853126da2c1a107c3a700420214200941904da043c2758083000e019c23180af0a06083c6b4833b06721aa400386ff0ade1bf43168669218610b425f908d0895140e04181391c31118e31083f70f52378481c844a88030e9c04283cf021e1aa4409808300421bf41f686050c76176c2008b0e87db2c142bd8b94874f043c1d387bd01090e9e04283ed074e187c72c43a7810a043c27583ed06c208ac042850308c6020c08783ed06c2140c2bd83a7173115ee8958a98874f043c1d38a5a8a07043c0108b050c0a2c0a275d1172775118e834863b0bb610069b6853087db008408786a9010a001c37e83ed0c0a18ec2ed8c810c3e2264583936d080214c21f6cb0507cf308c47b8b5286c3043c042802101060d6619087e685a33bac0f881b79ab60d520d8c14710c5043e04281b119fa14740878021010604ec0db4211828e0e3c1ce835508160fe484141ff827614b40dbceb309c643920a1c57b2185019e0a1826d04ba019a0d8c10f036202140038cfd0a3a0844323843125f106c60db81b082870e3c61e835b0286420a033c38f00ce420c1aa41b79026043a0d9c3f7085e112a0d8c02105a21aa41d192b30df9043e0d88de503fe06cc0878cfd0a3a207c0db41ff821e00844b48951135a3b144ba41b7804225f44a5895f1d8a25ca087c1b703fe0d640d981b1010a00841d182ff021d07fe1ac81ff07460bfc35783e683ff00841d18cfd0d8e0e945818ae901ce07fc55c8b0713b2219490186ff0dfa419c31f82af1cc633721acc1b30362021401082d1021e0b44191822a85a32b143578d8b0d99043e00380830fda0504296822b05420974136817b0cd2031c0648ff902be043c4d7422b81060504296817f02f607a4115423d8282248a114c059006506de042901110f106ce0d88387281644540f583210e16001c4838f1901a906c60108085036248f48b583e526fe092c2ea86550b6e182c3e78b31036e14c411481b3128e14c476289568367008404281b128ca48f48b583e526fe092c2ea86550b6e182c3e78b31036e14c411486af0c3e06cc11e81cf05fe0d841d189c6847b45ac1f2946514f22a6c5424229946625544e286a9252a4a6422c845708c61bf20dbc08503624dfc1259465004206dc3bc89652406259a0dbc08503624dfc125923d28ca187c3bc824b004206dc0e782ff23da275c4948ade836f00848f68ae88367091c0d8c22905a200840d8895912aa3fec28e86af047a46341ac41b1810a06cc11e82d1045206dc35786cd0a3a0d646f791bb0ac613ac0fe81191d2206c41fc84f903024e142ab83a514890d664e685311d8a292a0dbc0211466271404e8cfd0a3a28ec6f781b709d508a61688085047a08a4357832107cd08a6114802114750b46168823d06b20fb419580850a063fec1a481190a3a13ac4d445038d5e4abc4a58cfd0a3a46344a843ed85a2021411e822907421e121acc2d1047a0214010896b12da25241298db5069a0f9408c8f6512d10b46168823d06b20cac04283a71ff60d2428e811907da13ae69b87091bde46ec2b18f2f114a0614837868d0d2e27f21f6c085010644ac5c943a7a55e0cac35780851ff60d2428e8119068e16ec33e84cf235e)) (q (ReplayFast.packedGroup 6 0x8ac46880f70fea0a8403e8aab1886442447585ec8237013c83640d1809e1b2a042c24d0ada0f9a027c021041e181c027811b010a2bb49018af6810b02140c380d1023604c42998007068a04ac7688898830f008408d804f07da33f208dc0d1010a397c72c840702350346027820f0c1200840688af5103e087a068c0d1009e083c0108609161e02140038f9315ea046c9d094731d662b8457f84cf26d10346010820f0c122c0c027c0d1010a061c08d93570816001c7598ff90d2e1a3402793a1155e095410786070c1231fc14485f90c5a2a5c6408c0518c61de4802824b054a449a0c3c0d1010a0504746823d009e09541078609000e08444d48c811892301463184d92002061c5a8425581a2021401080070a4e158c7c9811b0276086c26d40d1855a3fec02784eb1ff61474068811b009e0ab404282550106410c2e742559ff61474068811b009e0ab4042851f2086020c281424d8716086442740d1809e0ab412a80d1009e09ec10740d1809e083c30386091856083c02786070c123fec28f8c52809f0934042804f28a61bc420480d0849b0934027942b1ff6285428d857b966a3b14612451ba40628546268ec5167d0f9e10c838b1c3205d40578d9b120e1b9c9bd404f810a093428d804f07ce10242b580d1a7b203421f3c20f0c0e09341f344078a5a05043788d28849b021428d811b0ace083c003853304360d1408c812b11321b942cd856f211e4824298420f855a00841078b090c0a15ec12686af041e0ab404284071d66133c54e832b190619f42dd83468c0b15ec126820f055a0214003821104a915ee042824d1cbe101e10782ad10f1093610780850042046c352824d080e224429681411516020c11590db02fe031c07b910902be0a84824833b0dbd101e12682ad041e20b2067d095005a033a126c007010a0b4c08d420f855a0084203820f15e2480c57c420f80420ab410780850236101c2bd8a4102763d941f2824c8af7083c08d8021055a101c0428af9004215ec9018af08af704ec5014407810a14cc010820f0236086c2b384070276136e8f18a7f03ee0bb2203c085055a083c08d88cb065641e41a2c083043614cc0bf4271868a30da107c0850a66008410781390436159c1c781d11b36436a107c51b09b6021429982ad0042001c7c980830262083c67f90491562101c47580c91ace0c9c3f3420f82620ab41388021041e480ca6887ee8a37021400382d384de0b4c1ab8353025a349a26dc0850a6600841afc22720d6020c16742d38d320ce419d905327350aa616f8d8484e331543028c588263046c042827102360aa4098827b810a14cc304802101060ab419785d505a618fc5bf86af04f636c4507427b84ce0a7c13d8b3685a71824042808300420b4c40f851f11ee2d02169c2d327b904c615480850a661aa4098811a865f089c83582cf850a07d40be4131810a020c1568131059e18fc61b832f068b28447628b38865f099c14f8b3904f709eca3e42cf8baa0ab4010851f15f223dc5a24131855a021401082cf02620b4e684903d02320f940bd844d029a146a167cffb15f10aa608d80850f3a09c62d5800704e24e6ca4983fb21050946136813d1111005639480148237046c15682a9010a013c552881104a2181c5448a7c8553021402782d30236204401082710a66020c9f483e505520cbc1a28a9b059e294a1a2c2cf14a10cbe51a8a9b146d0b4e08d804f010a094430482d314f6158c0108a3d02420b3c52c42d3a7d20f9454d8a8684a3046c02782510ac600841568a41010a048452e82cf874a412c0fe924284a3046c1568a81055a2a3428f893c824314cc090411b859e094430486070236013c0428563055a008436288111d2246c44d98b0d07ca100c84793031816133c26f8c6d0d464b9c80042cf809e021408d852704a21824408856313de3a442018021188610c493a82cf000e02142938563129a0ab4981868d1ff20a2432785f8859f2c3c57a8631241249842b78cf315fd094608d8085009e204415685270ac63a441f2802101060484126832b00420ab404288110d52158c98184cf0ef219f42dd86c6849b1aa458b8b110b4e36d438a8119068a429c452411b8236013c0428021049a181c128936f15da1b34847851d0232020c431912b17010946303804f010a4fa433683e52511093615686a90236093412891ff137e26ec19592b90d9909461268085009e0ab412842a9844e15ea128c32b0a66020c1a4811910c644ac5c1424d810a013c9f483e500420ab4578928912dd0486386913a82370d7c28e8121023650ac042923d04e202cc0278021049a0944491424d810a4fa41f29049010648f4a1585d525120934128c085209210c400387790496402437286f10b423cbc11280d4849b0ab4010885b10ba2bbc56f89d7013a4a546c884570cae197426182d3059e0cbc128824d055228046608dd30c9a375a1afc085009e00849f483e509b63fec1af44db8236008426d457b90c61e140a544db8baa2192090c11b2856021491e85b70baa013c15680210c161f3c9f483e50242265c901899e82430cbc9448af111e230dc4798bfd1422423c3bc92950242093422b871084e309c444341319ff618fa08dc11b009e0ab4042808300e615ec67e40738e1a089c039411b82360c242a3804f010a14cc04188630d55) (q (ReplayFast.packedGroup 6 0x20c4588251070e033c012824b04ce0b440e388e7103e20c447b8e46838f013c35486c91e42494c0e386790b850b46217811b089a207c9848830804b01d4128838719b6033c018810f01060b34012828f05320ebc1d682ce804b30441c3835b04a2336c067803105a20c5418688111bf622ec01242d1821e020ca4b8251070e336c067807518220b3419485e508ca0b4c45882d1009e241c47342d184ee192c1688f21038e51444968fe0838f494c3548a152786071c63383611832134c6ba42d184ee192c875893c859b10bc22741c7a4123e84643407584a20e1c66d80cf0062043c04189551ea2254413384d900ea5114168895908e901d6a4b810f0a6e336c169895104ce13641288387019e2554303851d049633f447380311ea200bc1db892d00ea0bfc3308c0b143a23fc7f582cc80eb009403a8d61038e24a21dbc10f04ce136466d8251070e033c0188f51292e10bc2d8887906aa1a3c7af83b71bce4d8c659819310ee12f4373894290f305bc71780250dce0a4450f83d310f1254666d8251070e033c01889551ea2043ca4b808306b63044a0c8951010638bc3738a1f12b30f644abc3d30895255608785370a3a33f44a744d984a2043c04184d892a336f43278f5f244d23ce47988328fef1fdc493494fa8a2253a2fbcc1f20fe2ffa1dbc6990d1e10bc2fb8de71d860a441db494f95f61bfa4a6c1e51dcd252ea6780d4929313d460d8999183e150c59d493da8a21e1e4968ff0867b097408786a512ba1e1c19e48f191e23052494d3650aa5243660b8c99193e243461d492387d630ea1d9c6e707665282483c8f7106123fe3018609137a24a451448f78c0618244de8b1518ee3b245b148f386c2180c5bc48118dca2042478cc39193a20e464b48e7945e32845b48ec51635238e5f6916717e523769dc8bb69127224c51048d596a232046c18a1a9127224c588482d905a2fca449cb5b192921961578976906326dc6388b5d1d922c4a40fc893163108ce14f8339051d083601b88d4821f08cc40f8233021e20c41068297283120c608788e3027208cc087838710620d6c1aa829706760864012880f02f10e7e97e839e8467043c46e870710c9061e11981870739237646e810f11c61c3443248e388ca14e20d8c8a50362105a46ec8b1021d233684b8248916304e4a6b48a58ad615b420b4865843204e4432410f88ca043a408c3bd11761a1c173478da442481a2edc78d0bb6177c7d2478d9e7617647a3432f81ca1d3a17ec61f286909fe02d841c821f0cbc1c3810f0f1a1c2c1c3829710220ef41db9059205d043e197827f065e0bf43858387069e359ca70940b120e084c0b78ca925963ecc0878be291130e1c190940b04261c2c483812d0fea336c83080d50866191c95442fd8e160e1c1aa868f20aa219410982270a720bf2432c38710ca0ee23c6c35b02da33ea17ed05911490be617c82fd1ef90cbe197878d103e22245fa481f870e17940da81710d1e0d52197c78d070e22c4197906b044e219408c881f11972f0c5fa481f8236207a458c78d17bd207e40f8c5e914b46fc0bd48998676057a167c2cf0771224e4e08b671d9231ea448c4f5187122261c3889106b62d2c0b8804f0d8a3ecc965906b11120e7a448c04f0d8a0e1c14b90d91f3d0ffe31283ff1a711e3608d83a10f1922260fc82ec90f316c42fd923507c521a6360837490cb0d541b3817490bb31842b88c7c90b71c3446643fda1a623fc055418789f60ff40c348598d320f8a427cad70c062b523c6c78d065e2f3c9a28bf6906b0abc509432f870e4364386809b0a6a243c14b832e8f1b2f8c2f28eab0c961e32419cc4f0ae231a23c6d21d0e0e0e1c0da868f18220d540b7817102ca0ef47838e1d1d7e18f407081dd1ce21e34105482d95b62ca476289f8903f416c61c481182da40da3f8c5630e1246ec2238f2f20dd029e09d80a68fdf368485990a28f9f447c72690cc863b0c740568df68f8b14e47a040179a1a103ca7a8275002d1e760418462836f32b40db441386760ce42e883ff082600ca178d42b05e109ce137808305a60a8c13980c3064d1cb6041943a8e5315340f990b883af1ba486440a78436159c1c881d7014e35ec420852b21ea406a0c3c18706a9034635680d0828b02747374133828a04cc67b431d8c460c7434382e8895750ac135862709560ba238ac2af20991b7e64a916719211b361e582988d8f09bc47646af8c3e15f2355c40f2969061e34d81868d47473c41a45e181d61782336c0d91a350076014801c89d703a427544e381d2138a326c0e10e5918fe2f68d0488cb0e1c232421184660842305c1f1215d181e2af8e3889b7032426d4605805e37aa2f6c5ad19bd0d9e1b38e4e8b9313842e4433f80be33020cdc33f03350fd601d83f48b9f0384a4e451f83c61f1200ec01d11b9146e0ef88328a07522c3f844eb89421312271c1df0411136e066909e89b304e40424465976a2a2a186cd6704ce0c54343830c8817020c299842f07ee1132203c2c112110fb6515846f01a6356c5a643e78bda112a156c05b083d09ee0698aa084e31a6c27184e120c20d5a12ac27115e108ae136805b06b5087e34d85c9030d083e2478cc4836308cc0d84135826a41841ad4187867204d44499082819f420c067413188ca4d8a03ec52d010605ec68f81e90d4a) (ReplayFast.packedGroup 6 0x99c08d8d6706720b3418e820106761a1c0898f5f0c5a0c32089c0cf205606da059ccb90d99009601280b31af20bf4059802500160e6435281131afa2282089c00b004a02cc08987bd0401044e0128113059a17c41b6c0830a660e9a1adcdb508990ca608d808707320d0c1a98f1f065216ec02082c904620db441289dd04ae1ad43b7867d09ae1be2059c2cd0166046c1ad89d504de0ffc1a980cf065225044478e9f104d0d6e012835b1af20eb21adc0251af2002c059811b004a0e6416682010a66102c82480cf0862024c0dbc095000e25043278f7a81670094089800b07320b3405981b704e62754137835b06a61a3c19c811b057e170c325892d1cfe3df479482c920ee28a22e1d33b20124c2c1e886e50de246a45368cb3064e20742cb449b9932459c64941f582360cfa0dbc025036e07d434083ac83eb06dc16680250226002c309820101060e9a0dbc025001614cc29a8200822714ac0894135864e1fb2098d2f509e5044e0a081f4804b002c0128255036e044c82a86210d121a9c6a2855f22f9044e01289d50936224c00581130c26192c1cc81310269126e012800b04aa06dc08986130f1a04d412588e31b6a424c1f28453108a403a166c26d1b9904c667088d48227044c012800b04aa06dc098864b07320b3412e826d031209dc8bc878d1fc10b36012800b022609540db813106b60d4c119c171046504c64ea86bd06661b943738e87059a09741369095031216c409888450f1248946598ec6826316c481c8130859b002c1ad8353027a05c434c82a326420c9c064936311d6126a12ac083267e14dc1bd836f050a24c455841b7804a27545ed802504aa415435e81b70496044c5ef8ba71dda3a845dd4255804a06dc67089d50226002c1cc82550c96096c325841707321e344718fd71f82169c7748ba684ab00944ea825517ce2b545928ec513e5095601283330dce1af4005811313aa06dc125826d04ba105c1cc8255000e425401782cd0b86139472545c38b6249d42359362859b45e48258ad284ab3efc7238bad176d06de01283530d1e1b541a9833906b605c4913835b02e2009428e83530d1e415400586a50d361a5474e811913aa044c1cc833305461b9c0d081b712520c9c659825504b72354449425584ee09545ef9179209d095612a88fb09e904d61a9868f0da9009609a825d04da009408d8189129d00961668113026a09bc136825b02360cfc041824b061a0e9c64585a50c7617140128c3880eb046c03a88e688cb24b48348b1484b704d4137811302360cfc166826d049614744a7830d089a18c46da8e470c76239c00391a504b6033a226d3eb1871096e217802b04ba09b47a8830d15f618b437f85fb1ebe15bc148835504b604642a98181089a19ec2788c28867f2d745898c9706621192166c135036709bc2f8418985a2181c0139094826b002c089839906b60d4c096813d0672170c3648083059a0a7c15f828f02360cfc16881b32092207c84a902b0316062409a433f86a60ce4041829f051e1a64787835b027a0e9a166c35b0b861b2419f800b02260e6408d88e7124a0b3219fd3210fd90b361a9832906da0ce415f808306b604f408c833f0fbe0b343fb90948fbf24b43258f291efa39fc1648edc867f3c9473d8e231ef213d4278804101b208c41e284d7067d1b2608d8add11922caa2f8c00b0401170e1a9832906b60464089851d02360db482d8b4728ee285a232cb5d1d3e288a1b6c36d142511361c08b58826b001c7bd411380160e640a089ff06aa097434d868f0676046c23283b7026a172422692b502261366a2882771dde3a9473e81ab134249ac4d344658a5e14043739044889b17242ae8e4b08d6472a1dbc8d11c810bf613782fc876b046c1d7c64b06bd0e7e2a984750de249fc2f843878b8623cc37f904b0d661ac457b436f83421f9a1b6cc391d3e2cea11bc6d9046d0d7e4968f90867b1c1448741f5a0a20d520d0c0c7064d01ce97a84f080170e1c0878083001614cc42d822720d605f40fa8073000e252c3ef407388ca002c087853300e64b5408d8389070e53848358083044e05f40fa839f04de18ac0d0836f10c60d3c08c8785076a0cf448f88f91266237c2ad92f525c90686005810f0a660d7a03acafb1ab23232012c3eb1829002e0878083070e00945a59059066e44fc096800b0db2046c0d08075000e09441908cfb25a20a840b7836d067909464968241988e1bf203ac025239e21f412883871696097482c812d00160b440d0810f227e046c23286d904960cdc93e808300ea0902168c6070abe175c019424185a224320d0c337021e0a2c9e383b714ca4b3203ac32119f60ebc968400b870e009482c812d021e44fc19b91cf169621f41ae84650106068413b811b28a2002c22692c7064233ec968888918de0a840b7816106da01d4120444d804a043c89f811b04a20e1c2268007019e4f1c4968c4710751136012913f0236514413b83b70c9624b47db43b7821e44fc19b838720b21194360828b278e39ac1bc87f702ca3eca1d7c2a102de0db47d980758fee0cf2012c025292e01d42f283ad823624b4186cafb0df90b460e38a1d16ba324c6578c96838f391c2e38c0f1ae60fac618402584a20e1c66d80cf021e020c03a88b1004a181c1698465074d0096a4b810f00ea17942328cdb05a6)))) (q (q (ReplayFast.packedGroup 6 0x46c1cc835e8127002c014802b004a159c6928139043607446cd817501060802015c705066500a6012800b005200ac033845b0dce046c0a392db000e025404983991ef625020a3c025001600ac03380190052116c08d856d0dce522420c892713aa122c1998146805700ac0c3826706321fac8aa829a830f00ac12d81951546061a0cac3fb0d5d061e012800b073200a412d802b00620afc0d8811b27760cfc0c383e507a60f441fb8ff3032a508c0e385a50b8217142ec8fc31eea39d430a82c9145906561cc8fe31f9208ac2ee86fc830f009400580290056096c08d8211067e0e6401882bf03624eec1df801f032a188423186690f520a5c14a83d9030e0b3478681c7284506561cc833f015e0a4ca118195038e16941b783eb0b823dcc2e28e7304960ca21b7cae514163b1460a42939f8241dc8d2425b80160094015848b00260802115cb63038f28a464e8ec51629065661c863b1869033e8778c9c805700a4005802b019e06541fb878d07390656014802b004a00c40e385ed019e002c1d681950456096c449422b801600a401580250062071c2f683991156033c1d68195023624b41b781b707b610b4149824b04563dec6b98c8686df17b41b78277076a3f7c7de85bf0b720e1a1dac83322ce0d820cac5ed07323f8c1da846909ca334c1b7940f032a10b42c243b591e609dc7f0436f88d21394669831d06dd0eb63c6800b073b0e647c8436fa7820d5219dcc39106a2cea12dc6310dbd085e1f1921b2445071e1338406819f00a401281b1005200ac5b68025001608042d8856d244a0ccc0db83d1107d00ae018800b0732033c0158217038e099c14983b4838f00c406783d107ba4e6c005802907320afc12d800b0732033c1ee83d1273600c40158217004a00a40db842d07b6071c1d6822b8456110c1b78585281e23cc7e58fd31fc238947de86570f490a4e1498352838f002c08d839d036e0e647df8fcd1fc624b419d86d50d1e30f412581c68677110c9138fd5049611e460742938d1e489c22186d4842f00ac06783dd07a24e6c012839d001600a40a3c3990f1a3f0446e81128057033c1ee83d127360094014800b085e080421983dd003e00ac19986bd0dce17e4a7c81392832085c9bd82931a79033e0128147075a08ac06781470a6e0eb20a3c0cf004a00a40d840cf804a3494012800b073235f406783d50d4a229420b8147024618ac37b925d0e1d033e06780251ad20c7634d8858819f0f4c8e480ce859b3f042df8f28830f3f8c7e38f270eea3d32067c02907c2061c91289d5004a0f4c1ce800b08a60e643c680cf0226424c5d68fc084671b648944187804a0f4c1f08029030e06c41d6422b889a1b520d8cf5f1ad1061e1ce939b0a7206c2014c025030e06dc014856d08b6019c1e8839d04561884248422b8016046c1ed83d10732192c21787a90dca0ccc1154029804a061c0db800b073208cc033802901260064013845b0de21b9c2b08e0302360b3419989411232237c413907d111d08ce0128187036e12ec119831d20aa1af4329431d82360f6c205894e846744c40c3422b88160c720dbc09507b2019a0c3c00b073200940db856d046635f40c38621274a125c3d4808f00ce0fdc2f68200830f08cc0db80250676275432583330d7a184c37281870f5208ac26b82b30839135e01281b704660cec32586bd06661b943d4800b07320f541eb83f726c612f4a07833c87c73064380433b80160e641198d7d004a06dc2b6870f0bfe192c1f1848f1ad204e434d868f0d320ceca0e940f097a4d8a1f1c0251ad204e434d869926be0f8c0334233836e009491a823327621a2482a4233804a025403381b7246a002c692879d040106de01281b70466122e82a844d8d1e35a2205c561281e155c25e8b6a859b40ac3294233836e27541198025059a35a434d868f0d320ce419d925d0566105c1f1902b0c9d0d6e01d8cc6836f009469281b7209217c20dbc02529f2046c69294190496147420580830a5a07d422583e506b506c600581b1036d111e2e3849a8817349406e4233804a35a4347823320aa12dc8838e290c9508ce0128d25012a019c1e9800b036e009404a806707a60e7429c808312ad06de223820082272f948b38be8819f2eec8b38bbe804b00946b38699297e00946b3868f019e1b540128d6702260b3401282331ace0ce413380cf036e0624005868f05660e643098099067b45e47c64233804a099c0678d6706720b34119890f0dca0bbe16082ee8467009413381231ace033c166823304ce0ccc372868705dd06de29a833c82270ce4091826702e2489a067c0251ace1a54133800b07320b3435281b7022645a44508517019e046c205892d0c9611341fb93e8889b1e647f1440b804a099c0db8d670d2a044c8b482cd0a2e033c005840b04010ffe3cc892d0c963f92177d4f705d106de012800b036e1cb410041b7859a009408986291c06033c6b383390d321a5434d82670586002c1cc83430e1e21ac2f8808307ee046c1778f5f125a3ca47e08e27009206da1e5c11b06390e9e3cc8ea2863b14e496582771fb10bbe314864b05820bbc245864f08660f8a089c02504ce359c19c82c300160e64166834302360c741008083022624b43258f291c4e0bf601d81b780ee1c9c38c82571c6e08c47a783cb1ef9044e0058399004a) (q (ReplayFast.packedGroup 6 0xde41bb82910776378c019910b22f23db447140cf804a019c1af8b4a80cf09c408c820106da019c125826f05fa0dd41ab406784020d5c1ba800b0402009443e827102320db4098835703622d2c14983370c9624b40338083110a04b40d0803304e63e6419f8329019e09ec28e818484e704641ab83e507a24b8c1b74131804a080443e829305a600945a586f306da09c409882730d5d04c60128b4b0de608041b6887d052609c408c813107ca1744442899c826324b41b788cb02620b321b7c92d00e60b34448436d828209c21abcc47022e0d5a138c02520b21ba495e80251a1e09bc100827106de0db41bac7bd18b50db6125834b06d90dbe0128d0f040221f4149826f04da097412586d107ca0db609181b084e30094687826f04960804138830d861a126a138c201004a21f4687826f052609b412e824b20b21bd4368827108020f943cc844685fb0bf424d435f8dd24af21abcbcf268e2f621aac6f31cba17440488cf686a71a34347868b06a61bcc37a85d1143e4de484642fd85fa0c7219fc923182d0ca63d08c0b0c06248a18ec5c50cee16942798c34861b048c17ec7a123a2328460b8eed187504e609c8c96805708f426f855d005634d2166cc350b5217da164c8f91276237c499883912890a6e1f6910b14550a4e4a08805111e209c46f8e051231019e0338ba2850b195c30b40cf819e180c0398c34824717146da85a51939033e47885a7019e1e84091900b17fd033e91680ce84f74e3c50e4067973a019c5c2427380b60702133c14120b21ba42b48d990c42199488b92731d8d096e28e800b2596473c442808319fe260c55883f712621e1481541958646065212ac0ab01e20652124c2911181090e6f18f51043d08ae0ac919110a641c2108c33706f2456c108421fa28e415c2a9421780421b2a108c33706ea002c1cd41858dea1ba42d08597089212e40c241a1850e0a6c0d09097073620dc124420f81aa08544774201804a07d6010906c838f3d6c143942c836f4a0450f41b38c6a4e3a0d8cc97181a324c9a98c70832b445c33541239d1613d41f58c02822f2fd431d8bf081272fd45d8845917b1019e5cf883916f500ae0338e5a804b0094379802b0126020c091826f26fe045a091c0250dea024c0418123005606546918019214a0db43de4195812600ac012838d00160e3c12a86f30dd24a0c1864093805600943798093032a06c41378415003242940e041b1832a35e42f84197a02a0f247634195804a0654374802b20aa1a9c37992a0832b024c015800b004a0e6437a85f1082a175c1e54117a61e489a049c02b0126061c08b90a51f25061e297837a822f024c01286f3028200ac005838f0dd2045c0c3813506ad061e1cc821f02360eda08bc00b004a00ac0a0807d012617241c786e10d4a045c361818704e2087c1ab869d04ba16d20c3cfff11a205d208bc0250de6050404985c90056002c1cc838f0dc21ba4352811b076e09c410f835720c2199432385eb0542430c31e815710f6066408b40938056050403e80250dea0e341c786e90de6002c0c38e8104e23e4c280852f210e42ac1cc811b00ce024a0c3c1410016061c0ca85070186032c7ff8e6902ea04d614b866e80fb09bc787869906ad01d636182428057002c0128399071a0e3c1a1802b00ea020c03e81350eae14cc0cb817f02f632d408d864b125a389c7538ef1007203fc03b87272132049c0d587a71cfd065e012802b026a03143ab808300fa002c03a8399071a0e3c1a1835100b602ac08d864b125a389c7948e7f05fa0b2484b8f7c826b002c012838f071a01f40158255023624b40cb4123828214b40bf817b03d229fa03ec02b0106002c012838d00fa14cc062813506a205fc0bd82151ffe252a062c5330dea1ba4a62407d801600943748333005609cc03a83e5071a01f4125811b0246323203ec02b0016009437483330dc20e3c03e808300ea0e3409a87ed053e031c8068289050a14740628357113205d2062cf15018e0f941c786f5023204b406289430236252203ec00b028201f203ac02b001600941c6838f00ea1d5c12a407580564fa403a4197823641dc1154075804a0e3403a4113a21600ca015c113005600943748535201d051ea1882848057051c08980250de6002c0158197040106567e28356830f09c42824113804a1ba408983330ab21e346a741138366044a09ccb5d055e288a091cdb503e9044e01286f50de604e4743811306ae1a64209802502260d5c091864b0d1e002c08d83990dd215641d341238016048a089c00b0732061c0a0811b0c96044c4ea92cb0a7224b47ee4113830e00940a0811902720e3c08983e504fe181c10b84f309a613449238c41245a30fa089c025030e04e466b84530f1a2f7c8498112830f002c01281238dd20ccc37981228273009437480290272009437480290666192c1c689d500160e640a08417105a2f7c48881130f1a0b349df4139a7260d5a091d0090401024e72588e909b1019e99b8a0504f6472a014c11b17c5009601280290d46009401480932032019a049c00b023600a409187570732024c1d74123812600a401286a5030e2754382819509ca08dc0d8813902460d54315868f08d24114a07831d0b1e083a09cc139004906c60db843b281d06560c38029004a04e429a914e830f024c0a3c64b0016) (ReplayFast.packedGroup 6 0x662131c27504c600ca0ccc14300fa187c90280950332356c65a861f240a04b42378931052e05d20a1c2ff0c3e114c787937f0236441c95186650e160e8c9888ba080fb187c03e81430b990a4e93789b080fb187c9028697270a01f41cf41438286187c9028f128287187c90280950cca11bc37384b50aa6139c63a412d812a187c38484210cca12dc883914b0b9a443402e812d0ab61534149920c825b050c096425f874625fa096c12d04be3d420ccc19918e90ede07484cb04160c0c1d143b580ca0234253910280cf017403343af823651420cfc19f08950eb611c800b04f10e9e2028012873b18c49a087010a7a447a1cdcd51071b1a44a5f43778d420dda1c3c37927ca46721bcc49f08f21dc21b1cce9216e14542568363230d0dde312900286eb158449443739e7612b47a1436f84ee192c3c691791f6d0db61b7836d214104ce20481330b950dbe31385af04c617421b6c69723f63fe21b2c5670276103ca5640558156006c02a863e86bf2894a0b902286af102485042a3a2223d8495a82a286ab4ce42f68e4520410d4e2d585ed1a410cfe35f85590dca43a480486db0b561a7c14587731bfe0cde1e88c74865309e46729300863b27040928c38861b284c092895285fb1b9437983bc85df192c3c342d386e61c8410f42698106002c360828b04d21fd40cb8de9218a10c49c08ce508950b463738870859f449c27f42cd8a5e184a164c52f24cd0ad614592cc84d31b041459191278e09a40cb42a981a6194a14dc2e922aa0a62149c0f71f5109ee87d874e84e724043d44271a742029a137c26f129a3ab2137c1e103c63aea136d0cd1412447a133c74321690846293821084bb1c9c03b41b7836e51ea12dc253069a0d1c08c8679275e3d9212ac09d08b23a0a128c5a527a9092618a87ec8487094c04e8e50847b0c847f3413d844e1c340418533027901a6270806880330064463423780161eda035c05300d508ce0748806845718c47f64211997a1fc2107c2f719e908061c58232839f4dfc7f3828b053e03d419341cda11a338a0e3cca50399070606f8f68836f014c17741b189a20ad20d0c38b04320ef2099c697026652c20cbc0831139065631d8da4831315ac1b241858d42173434886f682b70a8c0e080510ba505061c88315095504f616781470dea166a09cc17f1db605ea098c709046d04b62ad8552819f07946e8407d8dce4a12039c61f039d00ae069846e804b0154154400b8056002c012833705164b3448b886880cf015ca3d402b80ce275401586a5004a0cdc35f807302822214159812d257a1b5436d86e702e2202c4c180ce80e704c4033c06702b604e4012887d040200ac03e8119027a0974136835117ae096c0c48072827b01f408c815b0272009443e8337040200ac5a58195030a096c096813d00e60b4414382110d162332039c07318510616012887d005604f40c24195804a056c015813910fa002c3638bd704b614e420a887f1bc63f6a03ec15b005604e4005802510fa4164687807d04ba09b41248185032a08ac16841958dea1ba43108665222e02ac76384b710f5061637a8621032a09543de819682b7009443e802b04ce04e610082508247430c33741138c7a19ba067c6e5108a1264089402b80ce00aa062d01f1561019e8e780248057048c0158897004900ae0918067004a080409c811900561bd42ae855b0f562d2c125825d05fa3214645831d1ae60f9400380831256112c37386f1085a3e02015c1390232080409180670db2009419b86a500560a6c062824b04ba09bc13682fd0f7a0612062c2010d4a019c36c8025066e04e4015829b0246002c5a582110de60a1c06280cf0d2e22140e381850f7a0b22067c6d9143e4a0434e40c58afa17341fd869702b500ae100802510fa04e408c812300ce1a343458a1f08a6056c1e980c52736092c01580cf0f7a0bf2062c06702721a3450f815b08d6114c7c58123004a21f41008b4b0056524406280cf819e322c9528c3913824a5c60a40c58dd214cc062820e82b7287c237938501a6356c2a941398246019c012833704021a9482c8d0f0dea092c12e826f04da08f418687bd0492056c2eb837902723d6a0adc02520b2343c100824b04de019c091823d061a09243de86f50d1a056c1b98cb50aa607dc494415b804a343c033826d04ba416437a800b0485048e01281230d7e275403383370d4a04c40ad825d04da026c0c286e7257906162eb8f51036e3d6a0adc067004a048c35f83370262002c5a582110dd21bd414390f3110a05941218376826304c40124139996a4a12098c35f20b1048e1008067004a00ac098834b024604e40968119040200ac012806702620d2c44286d9066e002c3528b4b0dea056c1438243030a0ddc65a92851eb61a7494d88f8830b0a1c37a834b082e0ffc3468a1f1f1600cc2358d0282b700945a586f50402019c01581310696105c1ff8139001608443468a1f1f1606141b98cb502c6056c2a98299096a430a0c2c6f5043d04e6100802500ce00ac098834b1a1e048e125812317d504c644286d9066e1a9413787ab1a6204b41aa835316c900ae0338025066e0504698802a819f325c64981392385019e01280670d7e0acc01280670d7e1b54067825d004a019c96182710136002c13b812d110a21f419b86bf212e192c352817102ca))) (q (ReplayFast.packedGroup 6 0x338479543b3955237e21d6ceab18450df63258fb883ab24e40ea43779ea2509c0194359a47a004a1a9ccf9217643821a5c5ed18ea18fa177d23d06a50bb617794bf0d16156413586ab1c5a002c08d82ec85df189c350838d0dee157c1bb94bf0d1639e408d855904d61aaca158e2d28a24b2c29c827705dd0d065a38c1b246e2a3a17cc4cf0aae510a176ce9314e22f0491b8b2a85cf02a41c8862704d63524a3d420384062d8a15cc45926810a261c8829480eb441412583a30f960bfc1528074840f496492b8d7a8407080c88287cb0496081c17f82a5058a28a414482e70722242403a809705d2304c64f8c9d0c4e324c15c91a50b4e30d4242865d0b81081e10383a3173d0ae61038b9f05120e4415ac56b052b0e940fe826c851326f410387cf173d0a1e6be86f6840f0a1c44a820708c904ce0998012850f28a41038b15193a3b145b14207850e1b9c5b18207239e2ab4196821907164ea40c08380850f322c103801984320e2c1de801924a1081e5b1800b040e2ab2139c64b1ee1090e85d92fc840f26f419691f1186a1254645420380162ab20e3c00b031b046c34081c7031a29c20e3c709204e071c2cb859923e6159c11392570fc1071e0c687090b2e156c3788cbf0c5a071c69d82030b99071e1bd87090b2e159c65f8599040e0c6446d818d204e105c0e342078e12205a101c5a317622f6483f8bf4838f4df45388beb176226344fd834b0485063665f87090b2e16642b3822505da046c81381fd06e20dec82484bb01aa201446f884b11f2200441341898a1638343cf871f0a4501ee2a68d0a80ef06ac01f80ff0112019425782f700f2455c3b08d19031e028429d847708d901d63118d6480e329ac3018a688093022c513403b81c245446804019803201d410c83211be23c0c04181991e0a195c10e8f06803301d410c80710076385425c80190122023c0659081294215842c1403b80e200ec10c8315063e0c84041807b052e0664024807703123e1a03bd16d11c901260418297052a01ec01d821907160c5418f8077097206240fc8437218a3b2c048837d00920ad20c4c4b904320e2c43783b90dca1b9c0c682b9019607cc1d981d1015e04ac31f87890f5101de7ce8fa30cae3e92038c07100ea069419083a1078e087403b842303120a5414b85db1e363d143ba8fb8831338742ec8e1a80ef4d843cf871d040d006601d821907160c5418f84b9218a07e40f981f7077205f400c86e50dce0ecc8e093fc80e301dc01d81a507423e9c7cd80e909723eb400390c503b207e40f981f7040621bc77180711d6901de03a803b07420694103876d0e761da487c83151c2e3e9c041807b052a03a425084c51f5a3cf423b85df194a109c0c48e67077e106203ac21900ea1d3c395871d07420694103821900763c0410c807700ea1d3c3938d19034a071c66c8273050e12f4862808f1c910a1e10c8f0684e7069410c807700ea1d3c3938d19038e33641398eff1c9212e404790c484e71d3c39290b704320f1c6ce8f04838f086478141558cae131a03bc219034a0e840ec81f900ea1d3c395871d04063bea03ac0e101ca3c0a01dc321246a025425a90c503e607e41d08321062a0864437838b243e0ee415c86e50db61b8c37388d3063e0ecc0578829038e07dc037817d03a204ac1ac807707be055401d828700e900ee1488095064200cc14783d90076112c3c68f1c82ab002c145828906820f9c06e407780de07dc0f981f903b20694005829f04f20eb4116853904e617540c9807701ca1d3c392872b21821c740aa90911ded01de75b807702aa3be476a80710fc5055617c815480ef1dec860871d0e4a1f8c03b803d1e11071e10c838b012a12d486281f303f20ee443783b3062a0c7c414800b0dca071c04182970ba63c5c5ed89f104a6299a1b5c11b1635071e1d081a50432025425a90c503b207e40f981f710de38846ee8ded00e2071a1acccf72659071e8488df280e31d9c85f8103031e14ec13b404982c62d7c0b181c68077092c10c8813071606941d0828b007601241b583c910de0ee437287070ba601c41ac8e1a80e301c40ec81df1f1a3e3c2c284b908961e621e4c36b0742069410c803b0092173c1d081a5043200ec14582871dbe05d489f81370256092c4098e1b000e00842df88a707921e621b5c3a1034a086401d828705160dac76f8175025604dc10c824b227e3c1400380210b7e229c1e5cbeb07934584642436b8432092c1c5886f07721b943838f050ba60d6601085bf190900ee77e8e13007645fc758836b1f090c367d6847b1cdd050618689ce816750ac349891d062a09ac0a080b2860b12c417b81df060a42b20ccc19902ee013c5fb42758d961ab4096419982ee41b45fb4177833205dc80741998e0a2f820bbc53517c104b609681770dfa04b45e4863b1795050e1ac85e502e633ea096c12d159e4ac40a1412d825a09d40cc8bcd178e43dc5e741998332050c31690691d8109d60058a6304ea1b041458bef2676092c8828b2084eb2b3c13a85ab0b9a046c5e783bb8d7a4e6213ac00b2522298a0a1c1430333046c5e74143979638045e68143049606649ca8ace83331af4933828b053e17e40b588668287002c5318779159e04b695e8705178901f630f920508e6187c9028e990642050c03e812d22a6187c90280951db2) (q (ReplayFast.packedGroup 6 0xac479d40ed88fe332c3e940818006082404040c38e7e1db4102408181de3bdc07680d71d5e45ec3b49085018101fe29d919c80ef01dc03f8df880ef030c77b80c700de08dc75781dd01821cac397871d0e76475c0408f3d00ee220c72a4077835a01da040cf3f093e020211cce431d9d08de001820986ce3cda07ad1251e7d030e07a8f39018603246e18f31018e191472a80f31bf23cfc104847708f6281479e420995521c9c68c80030ca2448416182c71e163cac11d82be81eb030c0648dc31e62031c3228e5501e637e4001868f0d363cfc06b8d4b1a9a11fc07a8ecf165e19440d582c305963a6c785810900b236bc11b83bf0b6e452207ac0c70192191472a8f3f08fe030c6e18f3101e637e432882c3058e32ac79540c19a0237e203cc1a50013002c0a540038452030406180c9000601e477b8dc31e6200246fc83bd0ca103060018f3f08ee11ec23f8f3d140a3ce203cc0091bf200dc0018f3f27e61c9c395872f1a321c7439d8da91d9e01e479c80c108ee11ec20540c19e7e035c06391750142131474d849f07cd01e60048df9006e4fcc397873b0e4e346479f8003018e11fc3e9837922ea0fb203bc3e11d3500260018f3f01ae031c07680f31caa3bdc0048f3908fe01dc0d281ad03523a6c76783e1117e3cf429d849f04ce467203bc0ed1caa3cfc0048f3908fe03d479880d70fa61ce439d8239099900260048f7f1e7500260768e55010e03cc77b80f51e6201dc7a080031e7e035c0608f39001211dc23d8f3d07a6526c03d853b1d9e06a40ed80791c16063c74d810307fd01e625080650ec61d84189873b00f21d9471e83030411002679f84a101e63bdc0768e5500ee3d0400184eb0f661ec487c8b311a3245d474d83df00121094200c50f07ff058c75743df81da395407983ff1ded03e645f8ece818303cc77b80ed1caa3cfc23f84eb0f6643e43c99485226e3d24757407780063cfc06b80f91e760f7c72a80c101ea03cc7988ef700ee3ce423f80431e8a197448287b1166234641ffc5f5080101de06080f31dee03d479883df1caa3cfc07c8f3b0006035c0648051088a0ffc23b847b1e7a0f4c03d84191d9e13ec0ed8e9b00ee10147a343ff81820f7c72a80f91e7603cc77b8f3f0942035c26287b11a3245d40b88e9a8183000c1ef80c901f23cec1ff80c11ded0ffe72a8df91e7e128428e80d7080e1cd43b487b307fe3ce42628da908ee11ec207cecf0817527c79e440181ae031c8ba80a11c620fb21ffcaa90e4e1c6c39290b7006e11fc715917520b6008a1efc0ed01de37e477b8d011e7e03e479d84a101ae1cbc39d84cb01e23cc415dc2391e7d03e607c82298452395207cc0c900063d148e08f391e7e035c23f80f91e6203d46fc840b02aa3d1c15d8a071e7a19242434155894a055215dcf391e7e11fc00180d71a9635342f483df0467208479e40f98006470479c8f3f08fe025c6a68d4b01923d1417f865d0576110c6fc80f90466163c80e87a5094a3cf47a38a070a9217a215dc43b11c206642f7866884673cfc06b8f45155219746d540039e86000c79d82291caa08cc77b80f303830aec0e08f3c857703cc6fc80371e7e128c88e8f3f019211dc23f93591e7108ce04380651e7e128c06b81df057608cc88184071bf203d411c8f308577100479f84a3081e37e407a8f3105e63cac1ff87b30f6243e45988d1908263cf41e3847b29060aec22e85151d9e14ec7048eae88273cfc202912121763c2a202c47708fe1012207c4011e7e128c06b84070f66131423b847b08fe3cf4202cf3907a63c4a200cf4708023cc407a8df901ee3bdc0328f3f080a18e4205876a880b3bdc0438f3f0a361c941d94401810e019479f82f70cb6178411987b31dee0fde84280f3076508e632e8f44845303c407682a080073cfc7a184a30006100479e83d90452395407680f11bf23cc417b83ff1e8e1ecc789908509120fda114cf431e7e128c11487350e72421439d83ff1e6203d41d942299e86000c2008f3d07b2030c2028df901ea03cc7988ef705ee0bcc7a38f2b1e2611dc81c912122ea157c7858e9b296608e411444059e7e128c2078f3101ee1012207c3ff08171ecc203d085155110162008f3d1e7e128c06b8d4b1a9a3bdc554872b0e5e1c7439d84c5099611dc2c08639140e3d1c2f4854f260e06a476744019e7e128c04087b30f6242145988d1908023cc407880f507663952200cf3f1e6e100472a84051e722aa47bf8df8880b46743e9853b0a7a06943058ece880303b40718df887ef457c79c40819e7e035c262847b1caa03c41fb8f3080073cfc7a184a30102395407680f101de3cc41fb8df91dee3cfc06b805f0f661ebc842851b000602f21ffc3f71e7d020679f8f430946035c064808701023abc03081e50e8a10d43d7873f098a11dc23f847b1e723cf42c0853b0aee1434158cccf1e81020679f8f430946035c06480c301023bdc07982b11bf23cc401b80bd0e5e1cec1fbc7fd1e8907066fc80371e7e128ca714081810e3cfc7a184a307ee146c02f80011bf203d479880811e7a07041dec2c305960ef2040c05f1bf2020421543f79e7e035c39287af098a11fc23d8f391e7a10ac22087d11bf10fb674d83e787c23cf21f1c16b1d5d0f860d281a91d9e041c7d543dba3a63b3a1e4c65122420b0c1dec2c71e16) (ReplayFast.packedGroup 6 0x41c076819d02df07c479b40ed834a06fc0768e54817f03a4391873f0f6a1db426280bf22f504de79f806f1e86128c0248f4102c23abc286813703ca3b3c0f3853b0aee05b43e38df9210a457a09bc06f1e8601247a08f3f02c23abc779902d0e56457c03fc16d1bf101be0378ef702da01240bb8f3e80df0f94024801d00de3abc0b1845080df007403780831bf101be0a6804903fa0166037817c80933cfc00e851d02de05c40b28ef71bf23abc0248f3b087e3ce47a2915f0e4a1d0c09b8f4300fe01647674137a2be1cbc39d872b0e3a03a4251917b0ee202fe0d2819a80ff12e48a981f31e7a01fc2bf4059a2be1c9c38d872519d2001c01e8f3b03ba017c0748d4b1a9a02240818da30da61aec05f851b0e8a129424f8f471e7a31cc1ec821d0e2208b40198059026e3c2c0cd9198843b0f1428c40bfa2be1cbc39d872b0e3a077405f83b6809305bc77b81651d5e07740b88df900be3cfc07484a10c9a14542898f43043a016c7a2800700923b3c044823b0e6a1d7c13f8f3104ce39540d494a319b2150213fc00110063d1c5128f3684cf05c46fc816f1dee0594757829f05fe077431e81a5074600ea11dc7911bf101267a28df900be454c0f98f3d0f22001c25080010f660ed406a84bd1e8e055402482f708ee11ec7958f311b92395210ec1710846112c00e41c19dae38aa0d7c0e906c61d948bd419b800211dc23f8099915a395200ec099003a05bc77b401d833606bc00e8f39000211dc4568e55036f11fc79f41af825a007479c81af078206da0d7c09902e237e400e8f39007a038405e87270e36147408c905b07e1066e04c81711bf2007479c81a51e7e06245978e54831306940df8ecf03b605c40748df90fb2457a04cc0f901324b2c7a040999e82007479c80991e7e04b40bb84011e76184c21d417784ee14ec6fc915f0e4a1d0c8ce8f3d096a02eca18858481333d0c3628f41003a3ce40c48f3b08563cf404c8df922f214ec6a98f3e8133058c757850d0259007604c80f91e82007479d83e5023204b428484f3176d02660cd847701f205bc77b81651d5e05c46fc80e10a72007479d8f3f0942193428a8f4302ee09fc1ea83d707a6026479e853b19a638c40f987430b0a1ebc25e84c71e8e18048d541779e7e05dc29c419b82e237e407c816f1dee05947578539003a3cec20b8f3f0c9a14547a18177827e05dc7a28657043a3d1a09fc61f25461c0c097c4bd06663e0200ec05b01f2352c6a68789003a035c9fb85ab282a1af496587c481af002c2a3401d81ae04ac07c805b0f120f4401983370039024602d87890122041c67b83d108321894097856d037e23d46a3412f80b61e241e884190c4a002c79640f9823213a407c8f41038204fc79d819b1d5e04bc6fc823b07a204ec0be898503fa091429087b90e3e33a43958da3155206ba122c50d0faa3d0a11dc12f1bf23cfc0e0813f1e763ce411bd15f0e5e1cec1bc8108825f03e40e0804d025e08dc79f8f4504760a5c798865d03320dec014423b9e8a3ce44598f0b114e16fc5ed42379e7e03e40e0813f1e763d144bc8f470cae06641bd804f17c5066e07c81c1027e3cec11b813b0856066a11bc7d7197a40d20cdcf3d1e8633cc5e89239056d04fe07c8f410382352c6a6812d0a16143c7a18eaf027e04bc09d81f7134a22cc13b8cbd0aba137c0cd87ef17ba161425e8f470c762f7a114caa90e561cbc38e873b0452142c2878f431d5e058477b8da909d63b3c23d807b1e7908a6554872b0e3e14820e0c0f9209203e40e08cfe8413124c11f9110838304ec07c8001080633342208e551bf22aa4395871f1e8213a407b40f98a5a070423b80f883833cfc27d8f3909d205c46fc803d22be1c9c38d802307e206de79d83c3021310ac79e40f989f63ce479f84e902123cec0b8842b1bf23cf401e915f08f20f0c07c410989f63ce479f84e900020f0409d8171115a37e472a803d22be11fc07cd1350e4d03de08d852481e7009414f40ef874237e40728d4b1a9a03bc1d58f3681df015c0008781091e3c2c7f982e105b63cc47dd8f2a81af001c7a240c781be030e22a80a0814b05a47574081894a128c7a38f331e8501e623f873280ef3d1c3d68f3c808311ec2624001800208a2001c05f03be128c87f8ed2800301dc7a180031dee3cfc25180d7010e020426287b10f5e1ed468c871d00f2138c0508001008200dc28d8f0b1bf20a5c7988301014901e60618e9b00063bdc03c80c7034a06a407c40819e7e11fc0408f3881873cfc03b8f4300063bdc25180d7007e06b40768f390102028e66580a0810301e479f80c908ee11ec8868f3c8007000c06480c70c8a03dc72a8f3101020b0c1638f2b048a0afa040c0810e6a031c06486451caa03cc6fc803700f23cfc06b8c9b0eb6028c79c8f3d08ee4432040c0c7019219141fb8e5480f314ec04080c31d9e03bc72a81a903563bdc74d80f301ee01e402c829880f3000c29d808101863b3c0778e5503563a6c0848077202601e2077c07700061a6c29d80c30aa6157c37a86f120263b3c04081a501de3bdc0d38e9b0212530430e834f067206da061c081034a000c0638cac8103030c77b80f30102395403b81c11e85030e0408e551e7e01dc7a184a30006035c0ef8f3706ce3abc0768f390412030c2bb420980ee3d0c06485150a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc39d81371e7d01260248f3e80d309940a5404980923cec0018f410086000425080690f661ebc84281911e7a067472a8aa91bf2058c0b68eaf1dee143c0ee80ec833b1224456406980923cec034819d000612840d78df901ca131423b844f261506be0248f3b00d206740b68ef709d611dc041930a833b010c0058e76826f039409b8299098906460018f41008643e484294830a1e10047578df902c22aa477b819d1ca901a60018043000206bc01783d300d23cf46668e5508f602040c88df8835f13a479d81911bf203940d780e500063d042508137098a395423b8228832313a479d80031e8212840028401025a148420187b90eaa3d1485b87b30ffa520c2148f311e7a176c3d68ea902da50220b8c4b51a16443c23b8e5501be1312024c0031e820f440248df90882058c06bceaf048a04b2024cf3f01ae395401b808108ee11ec02441518cae3d12040caa90e5e1cec395871d0e4e346406c8043098a128c24f8f431e7a474c04a83c91d9e3cc46d480811ded035e79f80d71bf2039413d813681af010c1e8805b006e023c00088ad000600146a58d4d088205b406b85992082251c27c944b2166428c06e403787a2016c0018f4100860014000802d004e03ec08281071d5e3b3c0f080371caa4cbc4568f3f01ea09140a887590e7604dc6fc816d0822166420e942b289504de0218f3f000222b4072806e81eb11046fc80e5032100de0828eaf020e3b3c01383d100063d0400080f5088237e47a28f3f155200dc39281a919d23bdc7798f4303da042625c80d481eb041475781071d9e078407d80031e8209140a890df205a1da43958da91dee05b41d94003800a04dc00180f502123ce402d84fb07a21e2498585650c4a36fa084cf3f01ea04dc0b88df90182127c0844003800a000402188ad0aca4cbc09b80030a4e13ec49a4003800a000402188ad0aca4cbc09b8003047e0626299842a8007000c029813707a210fc7c493f6800700140008043115a159499781711bf2352c6a6863d05b206241718f311e563d0c2ca8df51e7e000c77b413782e237e479d80f51e7e128407280c11e7213ec09b8477098a06be11d87b2831316242c682e2826f030479c80e500860004666930b1caa0f4c5548f3d0e5e11ec40c40f58a660012060c0430336457c87d8770808706940218e55038606fc77b8ecf03b6030479c8f3f01d208143b4908522be37e407a81711e8103d60218e5501ea030479c8f3f03863bdc0df8ecf03b6069407482050ed242148af8df90eda1cec87c8189026e3cec2008e2a826f04dc2c084c508f23cf20c4c0c11e723cfc0218e5503863bdc0df8ecf03b6069407482050ed242148af8df90ece42fc29d94a307fd04de24f804881eb030479f80431caa070c77b81bf1d9e076c00281a501d208143b6873b0396352c6a68477114203d469584c5094a04ae91a8f4681eb030479c8f3f008639540e181891ded03060218e5503863bdc0df8ecf03b6069479f80e9040a1da484280c11e7e03d479d84a1008639540e18ef7034a03a40b881af1e8103d60218e550386014c04780050ace0f4407a8df902e211042d085990dca512c09d812b11ea1e2207ac0431caa070c77b81bf1d9e076c0d280f480df11dc2448232808706940218f3900de37e409b8ef71e7e03e606c8aa901f21cac7a1871d115105de795866d1e6104de03780431e7206940dc8ecf026e37e479f80371e89024667486d306ba0e5c79b403783c200dc06c8041155211dc23d87250e5e3cf4189873b294614ec8868ea9093a3d1c32b84ca80df05dc79f800500863ce403781711e82025c2b381a503fa168437481d301223cec25081af87fe02ee0ee917b0a1e03b43b24091888204ec0484043800a010c037c0db00dd010e05d8eaf034a06dc021804102c637e205dc005008606940db80a10e6e1c748bd806f84363bda024d2751e79010655480d916590076082800b0c3900160378f391e7e007402081611d5e0014250849f1e763cf4220809501020a82002c0051e8601040248f41035e143c79d84b9017506be020827f1e7606bc0f0821c853311ec72a427f800a3d0c133c1ed000212e47a2800701a908766518ece835f01247a08f3f206203b439281af0ffe37e20d7c16d00830074041804081db42dc674842500220542020cf3f1dee03a40028f4300de3ce40248df901da067472a8aa901f205f439781f70e760f8479e849f008106760748001115a064623b84891e7a127c3ed40ed9bf23cfc77b80051e8601bc79c81a501f203b472a40f981d200dc55487270e56346438e80a119b236a423b840e81db06946fc8f3f037e3b3c0ed9124800b3cfc07681a5000a3abc0b18df9032203e477b4191800a04de0b08eae81f3077c892400581da069479f84a300923d040f2850d032237e407c8ce9026e054477b800511b1064607681a51e7e01bc79c801d08823cec0d7817782da3bda076cf3f094601247a080ed1dee0584757813701f201fa09bc50d03ca33a43e18ef30aee3b3c29d81e681f303940c840ed8092007407681fd21a903b60378f3901f2041406b40bf81d209ea037c0491e823cfc0378f43094604dc77b80bf1d5e058c6fc915f1c7e1cbc0d2873b03361dc205fc1df01d2128c28680bf0aee14ec0768ecf02063bcc3e08759034a1cec0cd84c481db) (q (ReplayFast.packedGroup 6 0x77479f80031d36018c79e847b1225004679f8f390fa61cd43a58b2f1bf211fc0018e9b007e025c03e8f41002213a403c812700d63cec22180050856124c5d3406b8fa61cd43c990f90e6211fc043806500d60f041b483f30df2093c8e8407980063a6c07e83e280231f4c39a874b01be00fc03c8011025101f63e987350e96037c27687bf002201e2034cf3f01be000c74d803f00d23d0403e8f3909da1f4c03c87350022218203ec6551e7e000c74d803f00fa3cf423d849f018d01f603e83d100d2195479f80031d3600fc0408f430946031c24084771bf2160402884412309020603e8f3f01023bdc07c8df9013311042154081800221d203dc09500063a6c01f8aa9008211dc2c0807b009b14ec0268ece80fb195479f80df00063a6c01f8f3b0942031c23b847b1e7a0f4c03e8ef7270a3cfc79d84a10caa3d0c24084cb1bf21ebc1b181671d5d01f625080031d3600fc063847b1e7a11dc06f8e3d0f6a1c741028da903be3b3c03d8f4280d7128403e406980d2195479f80df00063a6c01f806b1e76110c2158f3d08f6127c061407f82e63bda035c6551e7e000c74d803f094201ac79c807d88fe031a035cf3f094219540018e9b007e01ac79e847b018d01ae034844500a20f4c79f84a10caa000c74d803f018e11dc03e841a80d3195479f80df00063a6c01f8df9165e3ce455480410e5e11ec39d8f3d00c61e0c79d4063887e10aa02dc0031d3606b407c405980063a6c00081e528aa1d447d48d1922ea3bda026c0031d3606ac07f87250e4e0c4c68c818f00063a6c0d5800103c63d0c79b84b508e2371c0bb40499c1a1e6c3df40378a1614541f18f40800b3cfc000800507a200dc0288441083a10649fb842b269250ac3ea86250aca179c7438f471d8e3d149878d79009e3d0c1bb865710b900de00283d11e7e000c74d8df90072039401b903301a612747a2911b0079010e0a88480806f3cfc6fc80e500063a6c01c8001087e02f47a287250e561cbc0038ce90e3a1cec01b803d093a035201ec0070002132c32b82eb1e8d00de7a080031d36008c7a18599291a07a4757402380063a6c0fb81ed03e63abc77b8ecf034e45ea002cf3f00063a6c79c80050046076401b8df922be0394395871d007a128c7a1858f03e63bdc76781a7040900f67a28f3f1bf2457c397873b0ee21ff423b847f1e6203cc72a403783b23ce479f80031d36110c2158f3d011a127c23c81731dee05ac07489131d5e39540308fd1034a45ec85687670eda2cc439d8809099218cc32a81931e8d008e0028f391e7e008c2c78f43094600dc0b98df8806f457c004872f1e7a1cec3f987708047001479c8f3f1dee008c221842b07c63ce479f8f3d08f2127c04680e900063a6c000806103ba244c72a808f1fa206948bd90ad0ece1db4598873b01aa202426484bb0c663d1a011cdf90012062479e4009a2be43ec1bc400580063a6c79c80471e7e3d0427680051d5e03f40118ef70b32077425c88d7034e3b3c0f9800880473ce479f802304364fa40028eaf1e723cfc7a080031d3613b42158bb31e7a143423c8f43174a162c1044005800a059c79c8f3f004737e400ec451046d001679c8f3f1e82000c74d84ed008e166425c81f7000a159c2d086e903a200262c3853b0a9a446479e40058b323bdc79c8f4100063a6c276817f000a4fa44c0400583ee000c74d8001035a069c72a8ecf009602b465d91a10411000e00080050086000c01b8f39003a3cec0048eaf020a3cfc0cd802302c637e404080c11caa128c24f808f265e18747a18f3d02c20f641308146804732f40b0859903ee41ba004cf3f004637e4004801d1e7600dc79c8d4b1a9a03042528c731e8d008e0048083003a3cec002800302da166425c898e8013053400e8f3b006e000c02180051a96353400480231bf20134005814b0ac613fc346869b0b3212e404188e08047000c02c4009806e3ce40018043000a00046a58d4d00123d0c2c881ed0b163cfc0cd816d1bf202040608e55094a4cbc4568f4722d20b8c7888713059e01aa004c0091d9e000c7a08ef3205a1cac03f80371e72457c79f4009806e3ce40048f43004605b46fc8f3f09460302011c009000616640024009829a00dc0018043000a07cc8e9853f117e3cf46ae853b004605f40268008804700dc79c816d1e7e0e1c6fc401d806e000c7a08043000a0074274856309fe042c0118eaf0a1e51d43dc90b719d20d8ca418da31e860f6c79e4023803a00dc0018cbd09d23ce4021800102c248e477b8ecf02c637e401e80e1017a1c9c395871b0e3a008c6d484770131007602180491caa016c00e8eae80b7016c0008043009239549978629000a15940018f41006e3ce4211850f025a3cfc248844903823b3c0b6810723a6167a02dc001008622b472a80499e7e000c7a080371e72010c250819b01be03042628df90f66058c87c94851d5d00de0018f410086001400080491e4615942ad8e55006e3cec05d8f3d00c63aa479f8f430b320dcc7a380df0a16079c0b08ecf04de3abc703810301da20543d78637099500de00280490aca13f437a86f100b6010c1e88037083e151ca1a8f45000e01a205dc043000201247918e55000a156c0018f41094e04dc6fc81631d5e05b477b80db017606a4767816f117d04de2538043000201247918e551552) (ReplayFast.packedGroup 6 0x3ce40028769210a457c6fc804110363cea020c00f1e721da4842915f1bf243e47a1802f806e38aa00ec09500023cfc00e8f3b096603540f58f36803b00140528005005e003c79c801d1bf2457c3928ce90002461c43a8f42805f000c74d80fd014900760b98004801f00140018e9b001e39540318f3b1e7e004406f81ad03563bdc76781731bf238cc39281691d5e0d8c11a8f42801f0f4c002848900ae003c00e852d083d007600084891fe63524415802f003a00140318f4500ae000424480ad096a12dc7a18d770bb617ec1b0402f89124d6200ec0051e7e00740318f3b1bf2039411d87b309423d1402b8001091202b47f98d4b1a9a458c26586570255003e79f800109123fcc02b80ad07a6106468885b709d2000c74d801d1bf200e40d282c3012a039405e872721321c6409480fb001e098c12c8f0a803b015c244800507a6111420c852b0a5e00a2002c003009a395400e804b0092001479c8489088201f2002c005034a00bc76780411e86078c0018e9b01fe3d0427687bf0e8e1d34189873d031e15c429040058092013472a801d009601047a1802f1d9e3d040018e9b000202b42448f591e7213b403b85210a4a143436280051d5e0a4c0b381a71ded01de0018e9b01fe1eec3dc909919d21efca4681a71d5e059c77b4049809a395400e804b00823d0c7a080031d36000479d850b009202b423b84891e7e3ce4715878f226d01260208f431e823cec285837300063a6c0178ecf01fe013472a81a500923ce4244851f0a763d1475485db0bf63074625401d80823d0c229801d1e7d01060018e9b005e3b3c0008041034e01e2020c04d1caa01042448f39000201dc03cc8751ded0106020801f270901065028f39096a000c74d802f1d9e03fc0268e551e82000405681a50f7e1d1c18980771dee0f3429d818f017207841d8804080ef000c74d8f41005e3b3c07f81db11ae3cfa020ceaf02ce37e2017c0411e8601dc0d2802e80ef3cfc7a0804d1caa01047a184b50a9a443c79c80031d3601dc75780fd0f7e1d1c85b94850ff63cea03bc04d1caa01047a191a103763bdc2a684b5221e3ce479f8f4100ee11dc67680031d3613b402383bf07b20fc479d87930f6613aa03bc0411e8601ae2a6939c80833cfc0268e551e82000c74d806b00ee06ec77b81df01d208143b490df291a3abc0f780e903be08143b6873b0ed21d543b2809508a600043b5804101a901de035804d1caa114c79f801d1e82000c74d8cb909123ce47ac84ed01062602035c04d1caa114c79f801d1e82128c0018e9b034a32e423b84891e7213b403584c50f661d5407b406b9e7e3d040268e55034a114c00e8cb909123ce40018e9b008e11dc88884a3030202dc05a80e901d63bdc798816705ae18f47578f2b1e16143411880cf09ba151200ecdf901ca007202cc1a51b4d01360018e9b009a016c77b404d80063a6c0268ecf03560042026c45300b201347a18df91e8201dc79d80d91e7e00440d291a100d501de2298059009a3d0c6fc800300ee3b3c00881a5234205ea03bc3d900063a6c0d5807a80b301dc04c8f3909663d040018e9b1e7e004423f81ab1d9e059c75780590ff63d0a02cc50d00b101de79d8f4100063a6c79f801101be06940d58ecf02ce01ae75780031d3601ac7a1802f8a9a474c017902480d7143c07e84a103ca0d8c40a87af0f72132c920852280d3000c74d805b835a0042026cdf901b2007201fc4b907b2062a00ecf411e7a000c74d8df900723cfc25180bd09021c9439590b70e3e010401f8f391c1a007479d4041a16e3cf425984b71e763d1c28586571eee178c3658522807f3d0479f8df90946000c74d8039017a1cbc39d84c508ee1cac38f910d0a7600f42158f3b0236142c291403d9bf23d0479f80031d3600e405e872519d25234757803f0e5e1cec251844f007a3d1201fc0031d3607a40f782391ded004601f82a1007e01341618df9002201a479f805b1dee3cd479b403f807e01a479f8f45052e3cc432e8083033100fe0018e9b008203f475780ff1d9e07bc0348f3f00023c2c14f803f05860b2c79883270742020c7a280031d36059c77b819911fa195c23d8076807f3d1414f8f0b00063a6c02080fd1d5e003c0348f3f01be00fc04f87350ea61d5412b8259023e020c0b58f4103321824292404d8a9637e2020c01100063a6c01f804d00d60f4c03c8df900822aa423b8727213204a42748081053e017422784188103000c74d803f00d601e46fc87f3008101e6008806b013201e203ec3d3230a160203cc07908ee3cec008804d1e8201ac1e9807d0a164e147a1407d9e7e01ac00883d300f211dc7a2807d0cae3c4c7a3407d9e7e3cec250804d1e82037c26587b30eaa013c29140799e7e3cec25080df00063a6c01f80a280d7000c74d803f1e7e3cf423d80df01421ce439d8820809b3cfc06f80031d3600fc0358df9009a3cf43cb8cd8809b01ac6fc80111e7e037c001809700c63cec719872519d201e477b804d1e86461c052404d8006037c04b80631e7638cc397873b09420f4c04a858f02e2454c02640799e7e03e4008406b8a3a00441f28f3f01be000c74d8051088a05cc77b816b1d5e01ac79d80791e7a0f4c0ee803f12264d6c23b918080f3037c01f847b01421f7439a90df0eba144c277406b802205cc77b816b1d5e))) (q (ReplayFast.packedGroup 6 0xc23d8e5500ae11dc00e8ef71b6e3b3c0178df901ca002429e803c8023007477b82670021000e0178df900063a6c01c8f3f01ca02f4397873b000a08ca000c0031d3600bc6fc803904ba000c74d80091e8213b40178df9000a3cf41e180391e8a0fd4785801d1dee000438d909907e211dc23e8e55252606940dd80230f7d0026007802f1bf200440028f3d087e3cfc0048f38801f3cfc0028f3d006e3ce4017800e806f000c74d802f1bf200e400883d120664d2479f849d00863d1a017c011003a3bdc0178f41006e0f44220816701ad00de0178f411e7e001479e80031d363ce402383c308f213b41f887950e3e3d140278524805f007403f4011803a3bdc01781671bf2000c74d80390022001479e81831e75004679f8f3b005e007477b801102ce37e40028f3d094e007477b80051e7a000c74d803901ca002405e8f390e5e1cec262847708f636ec72a4011803a3bdc0178169006e37e40d2801d1dee3cec7a0850b1e8600fc10d8f3b0022395479f805700823ce201fcf3b1e82142c7a180371bf2007477b821b003a3bdc01781e9007e00bc08880031d3600e40d2801d1dee001479e8f3b078e019404680111caa023c0dd8ecf1e7e03fc0728041017a3ce439283d50df208b4019403f834a007477b827700220dd40dd8e54806f007477b8167005f3cec00e8ef71d5e00bc01b850f02e63d0201bceaf000a3cf479d948300063a6c3cf902d02a6368c1ae8ecf0e923cda017ceaf1e76001479e80031d3637e401c802f006e520a017cdf9005e3abc79d85150a1e3d0c7a0801d1dee163c0f680031d3600e40028f3d1e760f1c2538f3f01ca02f4392872f216e1d0c39d93611c62117c01f84c68083007477b81ed000a3cf4253915f01ca1c943978cc30e861cec404919d090e00fe317853b22263d1a017ceaf005e3cfa01bc79f0f4640b439788c528a900be23b80031d3603f40028f3d1e760f1c032801d1dee0234000847b08f2395479c80571b763fcc6db81a503923b3c0f0802f01ca03ac6fc8f3102e60b5c16f8f411e563c2c287903104621f32017c1e100063a6c07e8f3b003a3bdc0028f3d005e1d4486f90bf076a063c29e8f4303da191425e8f4705ee0bec79882d71e5500be0f080031d3603f40028f3d1e76129c032801d1dee51548c3850f1e863d040f681731bf200e405e80ef01221c9200ec001003a077c79f806901d2395401f8f39008211dc66681a5040a1da401b80691caa00fc79c8001008211dc02b80af005e0f4420d942b27ed0106017801d0ade07f4020806100be3abc6fc816b0b3222ba020c01d1e7e001479e882300d2395401f8f39005e007479f80e9000a3cf425481df00823abc024803712f23d1c17b82fb1e623cac02691950caa069426493cf040900de79d80051e7a0f1c84290f91e7e03a40018e9b1fde00dc8ae8df8809301a472a803f1e72015c047801d1e7e03a40ef856f000a3cf40018e9b00021da43d982050416405c0d281a7060602ac7918ecf1e620b5c16f810d2472073489385508083007479f80e903be0124798804b0caa01347a3804121be1da4406404180063a6c07e803f1e7200bc020801c809b01a472a803f1e72015c0008d4b1a9a0bec79b8f2b1b920b5c247848d1a0e0c9a025c0031d3603f401f8f39003a3cfc07480051e7a12a40ef84c90f661ed486f871d029e52348c3820b06ba3d0479d83a1199e499479b404980063a6c07e803f1e7200bc00e8f3f01d2001479e84a903be02341078f47057613243d990df0083461c4bc8f3a807f00bc0348e55003a3cfc0028f3d0952077c0018e9b078611e40048df90016011c1f280e9098a1ecc3da87930e3a0fc41028125034a3f44533402f803a3cfc07480051e7a12a40018e9b005e3cec01f8f39008e0f0c23c8009098a37e43d984430f2644bc7a0403f805e3cec0348e55003a3cfc0ef80031d3600042208df9007e03d4020402f80d2395400e8f3f01d2077c0028f3d00020f1c0258f3900923d042858fef0f3e43e438e802e8097001479e83c7003a3cfc07484a908f200242628df90f6600dc87c8fee809301a472a801d1e7e03a40ef8001088a08ec3b4802f8f6600bc1024041834a333201bc037003900fe01c93f3219e475a00ec01d1e6d00be0d2806f1999008e07f8ece803b3cfc0008f4300d239540478a251e8e007479d80051e7a0f1c7a286571b3a43e43d98e3c803b000404781f90211003e0048df8800b000c74d801d1dee001402d8e54800b008c79f801d1dee00bc7a184a3001e3cec0748477000a10ac2628443017e37e2017c00f1e76007477b800500063a6c21587fb08863b3c6fc8e430a7600fa007c00f0082025400080d503f23cda007c0231e7e003c79c84a1003a3bdc07484771e8613143d980bf21f200bc6fc404180463cfc250801d1dee03a423b80031d3612d42338f430082077c10284c5034a069c3d78ecf06c648e47574023803a3bdc0078f391e7e03a4011849d096612d425b8f3b1e8601047a381df040a069465c8df9198602fc31a876a8047012400e80050006008c6fc8cb9194a012c2c4806b1101012e0118df9194a32e4024801d0006454c44085610799008e79f800f1e72457c395871d0092007477b80e9012a000401180d48093007477b8f3f01d200047a181df008201641024041801e) (q (ReplayFast.packedGroup 6 0x245668ad90d8a21544288631009219c433a86b10c32185c1a383490c1a08c422b8045023e0052024c6310df615bc6b88ad2805f258456c802f159a47c433a8d58805f017c56c863100c62b2c0358ad1005e1acc096402f95b201242d4802e80d74d4c017cad7005e2b4a02fc009009e2b72004c00920da2b72004c06b0012258402f8abf0f9e2ad202fc96108ee017c4e982a3028901b642b94bf04d650ac31391a3072233dc56b8ad900ae4ba49b3400980122afc569856700da1c141cd406d93a64e3c3188ad880131954755800915ad01ae42b8acb069641b456e806b00c725840318acd20424d34355406b805a1894173856d13a62b643188ab5057e4e3c1578abf1ad60e2c6b14063824a47b48ed824b07ca52d202cc06d00ee01645b8810f0e1629a4039913f15aa0cac1a491a70642068202cc05900c62b5202cd04b00d6069435a806f13e622d445c805880d701dc5dc898723fe01aa03bc06d030e01ca037c06f00e7046c5f5406f80c62b54030806d80da2dc40378ad500e644fc5f5407380de07d456a406f80de2ee4825856f06ba3a5c5f5806d16e2043c534832b23e2261c6b88bda80df01b44238b7080db018c56a819911720e8c1d2830b0016459c0348a6880c7018c5ed406b801629a2034c32b20d2412c3bc903f0962077c17a406383ea026c5f5405f862a1a4c135877e809b14c402f8063009901962688d5680c74b0c51d805d00c34ac4445405d8a62017402fca9d00be4e5451d405f82362a7c44b8a6680bb017454c811b1c022a7a02ec531139a065401f405b8c3e04ca02cc3a30dfa0c141d24051a126197c23c85c0809b2a140688a9e80931bec2b7829d0c2d011e35a86fd008718c4298403f96aa00fc5ab8631007a41a455c403f9646046c5518b58807b00f45ac8897164500f60109331167d005e2b4801680731c0c73c40378496094c4768c70805f1af47ab401f803e156c017861f0e1216742d085790cde3e0401b937f22d63e2c14891c10d1a1dca01bc01f0e12187c2ad802f0b3a15e43be8122806344145b3401f807214ac01e861f003e1a2c2e5811b0a6a510c1f2851d006d007e01c801f007a187c2958031007e00bc2e5903b0016173429a8043236605d491c826b0546007c017811b0fd22642021c03d002500c601c8535007a004c01f802f0062011c91c8174806300e40b28691003e1a8434c852b007a010c5b285ab0872228c01f80310092013c70d8fad1f6a3e8c7cb8ebd095214544dc404980720464295803d0a6a1474a2184f11781011e01c852b003e187c01e80430b5e16b468985350a3a011c019828302360124025c00b14e101265e0898d23fe2b72023c0070d9e233a021d30d007214d401e8013048e00e429a801f00ba046c02b85ad007a14ac985803f005e187c0ba923902b60bfc3f4825e808351842e64039806200e201fc03d0062007c017861f0d421c2401f85cd26fa1a4434c868b00a22d942b1925a807f187c3848134807b00c4017859e806300bc30f8709007a492c03988bd097a194c9bf8291052e00c4065835f0a66051a01ec03d007e0dec009403f8e12187c018803d007e0102018c031019a161a020c709005e0aa40a485a0807f4f8400f82f10162187c3848247007a002c9ce802f22d610f408d803f006207e40fb8d7d00820e4c44f40419cc205e201ec03d0e12187c0978664807b1c242c4861f0cde0c64332824700161a845a1801303f20e4c1434031a7c2408a011c63b0a61007e017893f027e1c240118013074e0d6400f88ec804700c49bf861f0e120104011803d208e02aa020c031005e1c2449f861f26fe159424b84b51f0100c6017893f214a159430f87090082010c24b806d19920f4c67684b50efa399481182ff00620c94172839302360d4471a825e8087187c3848112808300bc49f861f0d421c240988113199100c616e838d108500be01885930e12187c337802f052e0af45a482d519ce0c84005839300621c242c790ec806300c430f87090072246c0478095000e429408d88df061a3eba001c35d1c3639bc7b78003000100e630f8038807f001c41388051282237c12a891880731c240e386648063187c38492a30a6a540448d81c6805f187c384802f0a6a34ea017c00b0e12515c0188215044a00bc0c6853302e605a42958038807b1c241764039831a147408d947f26fe187c3848421053e4df491392fb030a21dc1f283a905f200de2778bc080634dfc30f87090062377c48d40318e12515a017c5930b160632011c0f128c5007e21082970c3e452c9cf83dd033d00462b6839101520754484400f8062007c13c40098c6a0df2002c0051846003c00880091419001600786bd0ab241546138011141a50ac61080050dca1ba42308c24800b00140118b7c800b003c0088a0d000a0eb2011c00b14f2008c0178ae907461bf417f86750d620d1c611824b1fcd00be8348023801e0044506862d111619646134011801e00445be913f0af62ba200eceab028500460078db1184e1c0c0058a7900222ba435a877907461bf412982ff0c5a37f46104011984a003c9618b35055e0e841618c27060e002c53c910505564d9c1258c21039e308a007c11b185100263589167184e42c44454005912a459c61340038dae2aa2000c00100223d0a000c0011e72003c79f80051e7a) (ReplayFast.packedGroup 6 0x43c00986b1227e28c409684d11aea0cc452340658082043c024801300aa29842f2851d001206d434585cb00ca04b202ac0412656004a024c01300821794024853513e1012602480090026014402c8063015a06d2028c08704a1012600987070012418a020c01313c2010402c800b149e0944129808725863e52020c0130073003400ed16703310026005801d001214c47508a6a803b0eec0094009803a00245b786f10de6004c36e803900b24d440cc802f00c500e602486f10dba004c379803903324e9402089e904a61de445b4049802601040248d7913e10126009803903324b0c1298013069a04649578ad915a63bb42948acc807301043728049005e00e46d889d28093010400489e10dca004c95792bd157d010600486f30de21b9436e801322e606640208b75005e4af456c40418de6004c36e86f122e6066431486e50082012401792bd1595012637980130dba1bc48b981990c620124025c5a700a1012637980130dba1bc48b9801d0dca021c1998bdc8083002400e8b6e80734af4009401d9af2004a004c013001235e45ef40098072043c379801300823aac00e8199012a00243128059109e01c4043912c80131bcc01c801d00263aac0968095021e179431585b7001201242d48d79009a4cac38b8bb68093004c29a8bdc808300e437980410332007600e8012808319540098eab0f1a0df201cd13f0027046c009804a805f459c034401380260664024802f008201645fa809321cd00be0208059005e023c4fd402f805e26341c88561005e263401c8b77052a2caa024cb2b005e2634009803916ee06641038049074500be5958039005d0106020834300a901060098fcf033100e60878a710072263402089fb015e2f0404585b7024a423c0468adc815f12545f1408d821e02ba020c38917c500e65f180198e1a0062009c03913f6004c05c898d0082023205ccb2b17b2150c096408d96ee2cac0058a71007227ec03a87cf131900e60058a71165600e4845805880ab16dc0464013809601544fd801300b2023e12990fc8027004c01c808e80cf16a403340af86ba0232047c98d00aa27ec02c92c522822f0202ac04b00aa0e4400980dd17ea2cac311910504960c64a7d82e90406045c15293de80ab2634595832d23e22f043e788c316ed0106385831b034100e600f8be2804f31843018c56804b2d741298a4c801b04fc30f930f258638041478703201e009c7368aa3017a0c8430f8703004e15643468323003e003405c91e1037a498a006c0bd06424b0c30f8703004e01042ac8689052e0c8c01c86c5003e16dc32a8025001a02ea020c1eb072d0036350808f001a0152012c0bd052e187c961832100721b1400f85b70caa00941cc80ba804f02f419092c30732187c98787030ab21a2c0208187004e02bc63c8f8e815f187c00f800b261e02f496187030ab21a2c020914b1e1e0a5c0c3802715464234346832300721b142db8655015e02fc0ba814b281e02ea05fcd9b08ea02ee8bc80ba804f1c0c8078537004e02f438185590d163c3c14b914b0d1a40ec05f90c30182119c72b40c1803e0cf205fc15703f6041c0ba40bd8e06108205dce7d1c4a18447ef40678d6e06c2019c5ad1a92189c131803300ce174a05cc39f240a11d2004c0091461028e834904b09620cac1d183a50ef240fc07381df014502de08d8202816b046c5c28d79000902c6a6a937e815b1a2c70f4025804a03c47f985d28113007c0024069811201a2055c0892159029604493b68147022417a40a1811209f204fc0890e21000e2d586a10d82000c00380a1013e172c36e828b1bfe1dcc2178c74813f16ac94686c10142363415e83fb0006001c20690731b3e16ac350843f013e31d2050c003000e16ac35086c11e1e4cec804888707f61b7485192c9087e110404f9053051a44ca001c5ab251a365436085ab0d424d542f98dff085e046c91e92751f5a3ebc0508441053e1fd401282d50005028691e85ab0b964cec7cb86e518ea11e419988de813f0444490409b8b664d2a04cc00b220a2a5204bc04f0c1d02563838d6d0bca05cc89f8eab062a1f9a048d1f10cf647f2008c1190021022608d808881174b1402c4089812235e4044808b070600fa048c00b1092471c446408d80c629c2043c603033102061f281191ec501fe005806a80fb086c0eb88410276074408a8c1c80f7002c02640798c12080a03bc703044501ce1d1910505fe092ca4782e880d30e8c1d2830b00d101be204836c802f376c00b406d9bb60d52035c11b1565014e02983fc80c70024022805880932ddc18389fa808b012404d92bd0dca01142e9824b00af441401f4045808a026c16492bd0dca4c3c933851d227e1ba437383e500c640242e682c10f1a192c34b8f1d06fa3dc4003806b28f6015c67b836f02b2087c871406b833200fc48a82af058a0e8c5ba4063849644148da8b1e809300a4024802104e901260228b2b009226342b38b2b065a0d2403181190de6189c10d81d113f630cc5fa406383324414125900900bf459c1014049865a217c8668119025a431c2a18bd8808b4b0c009824702362cac4c6802f8f9e2dda004c0590012066400f8ad280130164017800915960b9c022400980b200bc02f847700122b640358ad10c0a01b4022c9d315b22ad400ac32d1d3d002602c805f005e)))) (q (q (ReplayFast.packedGroup 6 0x28b2021c04300d5017e6bb8016806f137c00b401b810608640ba8085049a006c01b405d8aa2005a02cd013002d01562b5852b00f901260a0833b286e0494432831c808f015402383cb1739011e4db804700b230bc092804880b3321402a8495173901565ae8055136e002c3e78aa680ab315c35986ff0aea15cc1e58b9d0d66069449783a507461bf407382f70155014e38682211ad90146a379104809f3ec48824049a19a2d72023c00b154d01165c38d790089004688290cd04960042022c11b171900260048130807700248b14039a796013201bc80f05a1009e1d182c506fd005e000802725aa00dc00b8b8e806f002c01b80391472009c95e8705009900e600580370072011c5494039804e0184013803700161f2402e4037806e00ec01c8037002e009c006802f18d100e66318017806e009c00b91711ae100de01b80271af22bf201bc001112e009e08d803918e201141258037004e31f4311801707220c6417482a50cd218b49d18c7a804f011401c8c71009e012401c8c71004e300c2de822b18f5013e022803918e2002c0278b91152a00bc580802d8002092c0cb802c809f0114000824b049200da024d0ef18f5011663d803918e2169c000800b152a009c6018017069a3bb42e28119183e0f94296901a8083094c69f403d87ca08440004039806e00e44f58c7c807300dca15805e806f28645a78c7b0016005454a4027802e009c63e8b4f006e31c4173835918f628640ca8202806f2d3c00b8039006e2e4201ccb4f00722c040138c7d002e31ec01e8ec5143100f618d8352807300240138c7d0c42005c2b6803907161c2c37b803d143202a418d90bc807b002400b856d0072009c63e838b18f61c2c31086f7169e0abc8458a950486357a01ccb4f1722005c01bc0371432081c01e403780722d3a013c017006e31c4173862518f628645a780272012092c04c40378016000454a8041143200dca27404180162a5400b80411212092ca274041854a4eac63d403d80162a52013ccaf0405005e08d8027134e00f400b87cf169d009e6bc8026807b002c013811b1af22a5200bc017004e046c6bc8b908077015405140278016013400b803f171e1f3c4d140178076009c3548217002d00ee89f8016804f31ac1c48027040628645a7819518f500e6005908b1529009e0138c7d14322d3c0058a950072422c638403981622d3a013ca190caa002c54a8017004e31c463d8cf1040632bc5a7402784a6513a00bc00b004e046c54a8b01002e31c4992802702362c0435a803918f618c41c4883a802f009c08d80171432002c54a8b01169e0cac74f8c7a802f02cc013811b134e002c54a803b0232049400b8c1e8077009c08d8b010016423c54a4039804e00e408d8c7c8073046c01d8039004e31c444a8027264d00ee013811b048e31f201cc00b004e046c54a40278bca14d4995800b009a268c57e91ff0009002600080830011007608d8c508013007400494ee803b009c6c9869f009e0072013cd93001235bc013865d1b0d009e2ea8ca7012e1d04013402d8c0601e2013c72f01c5008608d8c3a8013000400480071b25004e5b4863116cd0026376869f0d0a020c010802d002610c400484b3097200e2009c11b0076147404180210dc61a7c3758027096e1994970844b002624b41f284f7007a384465b8dc51b66335426a84d10419009e01d851d01060084350869f0082136c25e844b25c20f941018d931c2200f426880268083020c010802d0dda1a7c342855128a2363a01ec4ef1c2100ee0418021005a533454890490dda1a7c3428431096600e625d8551023651444968dca805b034c064853312960314a724021805a14cc84e8e0f0042020c37686e3064e0c5c10a9431038900b601082ff0d3e046c1d18b968043020c37786e30042431410983b9072a04f401d40218dda04846c9832101061a8434f802d04d2008401e82031b0217643258d96805b364c18f8315064200e4016803d8dda1a843428a07097215444798d8e805b329c6c3832f0e5e1cec39280e501a6364c6c0844b007a00b4153815f08ee33bc0aa83631b2e12f46c7403d8d421a9467292268073034c37686830cfe1a142ea84310bfa4b8414884bd10ee154401c8cb11b5a35046e0835b1b7100ee18f831507421bb437786e30d0a43140ec82130772213459e81f102ea154c01c8d2f1962345401d8335034a014c66840398d3e0eba00ec64b125a365a009c69f0c9624b46e7400989763fa2000c0131af2010400082c900250006020800b001200f402c8039115e01345e8800506ba0074009828b0c26000428e822f229a3a2c14083ef07d2047c04f8776807b007401e804100160114535403d808216dc005835d00260cfc031882e801300745ee8009002601ec309851d01220012004c01d0012004c34f803d0e0e3aac1008988807b0104009807b003a2f744c292bd0516184c2b086e905a600f40b4826c8083004c01c8eab16de2b4c00e80a300f500e65ee801d803a00e403b80128073004c01c805900a20124020801300aa274c961801c80ab1ac42d2918f20d2423c68b904b074a0e8c08086430c821444050405180b20124129805100264b0c3bc8d7915a50126020800b139201240cc80870365012600480130e0641dc316905d0ccd0106020810f00920154530806500b2) (q (ReplayFast.packedGroup 6 0x38c0ae402f81a2002c01740338c4e18c41c894bd0ba6168c01983e50e0204d405f402f8172433408c8001068a033a013c0270022031400a810901a200c431882af200a186430d8d890cf2114c2b780f90709009e6d880148023002c013802f00220022017c031004e0054017803b002e01042d380fe8083009c00a863110d900ee0188caf016d00be018800500c2090401380a9001601dc196801705de01e402384d10d664e9a013c0d1002a009c6d8808e804f00fc08780ee802b001403f8005019a023401380c3219a4414125801500cd009e046832d040e0dfc88294710145005e0028027002e018c0208051005e00ec1b5402f802e018c0138041005e047c042402f80c600bc028c11f013d01060028041019a04a4055404f8dfa18c40184041804e005c1c88109052900ee02780a2804f005c002808d01a200bc0454017800a002c0358129016100160058017009a00ec00b8041000a441419680270141010600b803e800b005c01f8005027e00ea002c005002f00ec0058017015e0104054808700ea0192020c017001602bc00f804700ae010200bc03b00ae002c00b8009003e045c2b78110802f00ec02880570caa02d488f8181002e049403d8072802f13cc91484cf0ce6040c9da8016816b007c0238655034a44141298073865a0e941d1911f06fe039c0ed82f3061e1e2c102405180ae0dc4047801f00e500ee067801f008e034400580b9016a015c91b90cd220a01f408c805104a6086c04f8d7b0076105c6bf40bf8ade017a044c01f019d01ce020804680af015c0a180ce80af002c05f8057010e02bc03a80a9010e02240964057817e015c000800b079e013202bc0bf00ae188c1c88d3300e60fac4f5804680e701cc04840578282050c02b414187ca092c9be804707d6094c06580a10bce18b40d18078817f05040a2814307ca02fa03dc07b024e0cb401340bf8016013405f80a1258a47b4023824b26f90516002814387ca4fa40004141801600240a0808700cb1f3c032413f80160024866800b0012188c09f4141801600243118137219a04fe09280ed00e504de1b8803e824f4414093834c805700dc082852d022613fc1fc802b026503a620480e880cf008406c8f2124ee40f402383e5267600c403380b6826b116414293748217189c34b810b02ba344a099c10d270a005a083c253014100ae08388e90056356a098c031014200fc67882af01d609ca097cdb50061048e0058122802b00c4097838f072201ac0518015011904be08c821b0ace07440c0808d22460dac88f91cf00d504b68458046822f01dc37f8675022e00c2094d3950061049e03d8125010d04260848129024e002c2b680c701220314882832d0dea1bc41bf83a300e60b1406541278dfe19cc093412b808a03646d880788253159c0728108824f401c0184123a79601aa090c00b0011047609d884100623d54267934f006d043e10d9089280a1ca441e40498086012403540f98302043a024d0cd0119010e113811d092a0064005838901f2048401880430092007c190804705fa34b2090c1230032049403d832d092a002c0904123801612540578019010e0cb4090c38901f2047e74f80308237018c83c405d820a017208bc0470b4e171474f8024822b018c1a34113806e04142804111874a01340fe859f0001024e03b80438086024a00bc553002d043e2aa8016821b155c00b410b89ce005a084c561002d04162ae80168207156c00b405b86ca09c2006c00d00b504069338bae81d314b427f4009820601ac44a80b9020218b431180e9002e013400483a305fe26d2081c0311ab21acc06a410183460352074d26b01a9024e01880b31d8a02c407a803101d200c407a8cf1012503a602193df016d02ee00f80fa815b12fc000409980e601ea049d3a3008d018e196832b011501461e780e88063014401880ad001614c404980630175024e01880ad0f9e024a040c253069a020469f40518132024c01880ad0746002c028853081ff0bbc0234063812601d403140498236012207ec11b29bd011e08d80468027046c00940258236009207dc11b16b103e608d814081ef046c1a040f5823650da079c11b23ed03c608d94ec81df046c59540ed82363a4a075c11b125903a608d87e081cb046c98f40e382361f92070c11b11bd037e08d882481bb046c48540db8236251206cc11b18c1035e08d8b4681ab046c54740d182362c72067c11b172d033608d8ba28197046c50540c7823629da062c11b16f5030e08d8c168183046c60340bf823626c205ec11b138502ee08d89c08173046c52f40b382362932058c11b148502be08d8a82815b046c5d040ab82362b22054c11b1425028e08d8a2e8143046c50e409f8236279a04cc11b1459025e08d8c8e812b046c585409382362d9a048c11b1665023e08d89de811b046c5b4408b82362af2043c11b1675021608d89dc80fb046c4bf407b823625da03cc11b142d01de08d89ce80e3046c4d04069823625c2032c11b133100c608d803107123232018c11b001614c45168065008e094c01840658236019403880691632412c2b7925080d3046c038801f1942459c034407182363232034ccf10405019608d800b0a62019418e90cd16cd019608d84951919018e08d8b67194236c41d28a2d03fa0e4403986f104d9018608d8a2f0c62) (ReplayFast.packedGroup 5 0x3440028003008a150c01b8011019d00560038009002a188c013800700121f3c0038137002b001c00a800b001200743e780d70d66004c37e401d80e202f400bc6b3009d00560028003008a01f40688543006e033c09080119d2a000a003c011002a00840028003002e011403e80c50d6649ac04e86ff019e15bc01e800708a6120a00bc0470006005c00e800b0a56020406a4017808e000c359926b0dfe041401b856f2796005a010c0050006027c03c83a50d6607f437f80a10ade462a008c015008e00c40088079268a028a008c005002236c46ac86b30089004600180c301b200d408280370245003e9358037007100160018495003a49ac0018029000a002c026852d0236044a002c0030062004400280dd06224eb2002c005001e33c413480008023025c007c0050016000c44a8021126e15a425f80110d8208f4145889b001e026c1944011804200140018937008e0044005804d04a60452010c001000a0c843fc80311026002c12380470022030402682530042022c4398068804300440188ec5007d004644a80a0800b004400288950142008412380048043004405b8031008e1c5407d401b80da000a002c0150009006635c8028800b00440758003016e1ac400090cb000a00aa00ac0ad0005004624a8002800f00dc02e400581ca1bea001c0050016000c32a809302420016003803f000a0e241a18005008600441a6800700061954047802519e203ac1204011800a04f40004007865a0d240038005008603f2003c00700220014029803e802353540008007000a0c541c5821901060bf414d4007800a006401f80030caa00c40039097014204c47628094800f00440008003008e474405b8005002a09a40038902802b018c71d801a8023001400c8107008d000e00a80110006092c0934011800a204c00840038002000c05b80110016001444a803101ea008c9ef4003801602cc0088005112a01dc00a824b0062000c02392c701e204ba001c0031d8a02c200ac011000a198c0004011812e002c0248005800a004400a8021017a01fc079928923ba0f9428e8cff0001009e0768098802f002c0884015802200c46ac86b300e2002c07b4011801600c401780270022042400a80c701220a240654015807600cc02380150c62005c776802d009500ee0178027021202bc0438289015100ce00a802f004e00440848033018e024407080cb073a447c0c08627021604cc902810c806718c4084803b00664d0437e82b90e02114c33a856f01f20e02019c007011e09ac019403b8c62197c33084c1098600041818631074a459c37e82b90e02077c05b86b30ade02942d5805f01be))) (q (ReplayFast.packedGroup 3 0x140048007011200c40048005013e033400180450d6602e49c380350ade016461980d08013001c0068003001200dc1ab8000801b000c0048037020a001c07480288013001c00480d70d6615c437d80bb002500260028007000649ac06e80d502561f3c0068070800f001400a8011000e003c1c88009019e0ad400140158006001c007856b0276086c2958f55014e140c0f791e2802300fc003800f0006016c08e8090801f011c004800f0022000401f825b00050046007812d0011003e003800300aa0282004c00f0016002403b400f8016001c0018055000e000c06a80470ad6003a003c00b000e0014004801500fa) (q (ReplayFast.packedGroup 2 0x160018aa3000a000c29b933f0566020c824868b08a22ac450383d10192034c3f38101064e52fc41e8309055a04e2003c08303fe2ac406480d30201001600192d50001000e0048003000e0014005806f0001002e0038009003e037400b80da8013001c00c8002800b002c00380050012003400d80c4801b) (ReplayFast.packedGroup 1 0x200240018001000e0012001d2670005002629b8002800f000c166852f000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38430 : (runProg 6 (evenMask 217) (s38430,get4 s38430 0) p38430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h87 h92 h93 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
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
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4108 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z772,Z5260,Z772,Z772⟩,⟨Z1746,(R Z5722 u107 107),Z1746,Z1746⟩,⟨Z2665,Z6815,Z2665,Z2665⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4396 u48 48) u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z941 u20 20),Z5379,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z5839 u48 48) u117 117),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2950 121),Z7021,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4600 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1184,Z5486,Z1184,Z1184⟩,⟨Z2185,Z6240,Z2185,Z2185⟩,⟨(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R Z7447 u28 28) u92 92),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z599,(R Z4992 u36 36),Z599,Z599⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z5612,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6542 u28 28) u92 92),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3519,(R (R Z7693 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4240 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,Z5300,Z800,Z800⟩,⟨Z1764,(R Z5768 u48 48),Z1764,Z1764⟩,⟨(R u126 Z2812 126),(R (R Z6851 u31 31) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z269,(R Z4456 u117 117),Z269,Z269⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5403,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),(R Z5869 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7127,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z457,(R Z4664 u48 48),Z457,Z457⟩,⟨(R u84 Z1226 84),(R (R (R Z5523 u36 36) u93 93) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6304,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3326,(R Z7532 u31 31),Z3326,Z3326⟩⟩,⟨⟨(R Z650 u93 93),(R Z5027 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1606,(R Z5648 u117 117),Z1606,Z1606⟩,⟨(R Z2506 u104 104),(R (R Z6584 u31 31) u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3649,(R (R Z7751 u28 28) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4298 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z5324,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R Z5791 u107 107),Z1848,Z1848⟩,⟨(R u63 Z2842 63),(R Z6923 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4498 u36 36) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5432,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2033,Z6052,Z2033,Z2033⟩,⟨(R u121 Z3059 121),(R Z7261 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4716 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1282 u93 93),(R (R Z5553 u93 93) u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6390,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3386,(R (R Z7593 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z684,(R Z5052 u117 117),Z684,Z684⟩,⟨(R u1 Z1663 1),(R Z5670 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6678 u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3732,(R Z7775 u31 31),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4336 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,(R Z5353 u36 36),Z895,Z895⟩,⟨Z1895,(R Z5814 u107 107),Z1895,Z1895⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6983 u31 31),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z339 7),Z4560,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,Z5458,Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z6148,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),(R (R (R Z7353 u28 28) u31 31) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4954 u36 36),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z5578 u93 93),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R u126 Z2384 126),(R Z6460 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R Z7634 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R Z5235 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R Z5690 u36 36) u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,Z6758,Z2625,Z2625⟩,⟨Z3906,(R Z7795 u31 31),Z3906,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4196,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z782 u48 48),Z5265,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1752,Z5738,Z1752,Z1752⟩,⟨Z2677,Z6822,Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4412 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),(R Z5385 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,(R Z5844 u48 48),Z1957,Z1957⟩,⟨(R u121 Z2954 121),(R (R Z7058 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4614 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R Z5491 u48 48),Z1198,Z1198⟩,⟨Z2191,(R (R Z6256 u28 28) u92 92),Z2191,Z2191⟩,⟨(R u126 Z3304 126),(R Z7463 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z615,(R Z4997 u36 36),Z615,Z615⟩,⟨(R u126 Z1541 126),(R Z5619 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2481,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2481,Z2481⟩,⟨Z3547,(R (R (R Z7735 u28 28) u31 31) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4256,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z804,Z5305,Z804,Z804⟩,⟨(R Z1790 u36 36),(R Z5772 u48 48),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2818 126),Z6863,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,(R Z4474 u36 36),Z293,Z293⟩,⟨Z1027,(R Z5408 u117 117),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R (R Z5992 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7148,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z462 u12 12),Z4676,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1235,(R (R Z5529 u36 36) u93 93),Z1235,Z1235⟩,⟨Z2280,Z6324,Z2280,Z2280⟩,⟨Z3353,(R Z7538 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z5036 u48 48),Z654,Z654⟩,⟨Z1634,(R Z5657 u36 36),Z1634,Z1634⟩,⟨(R u57 Z2518 57),Z6632,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R (R Z7755 u28 28) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4307,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,(R Z5330 u93 93),Z859,Z859⟩,⟨(R Z1866 u104 104),(R (R Z5796 u48 48) u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6936 u28 28) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4505 u36 36),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,Z5441,Z1082,Z1082⟩,⟨(R Z2054 u48 48),(R Z6068 u31 31),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7298 u31 31),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z486,Z4922,Z486,Z486⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5559 u48 48) u93 93),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2332,Z6408,Z2332,Z2332⟩,⟨Z3413,(R Z7597 u31 31),Z3413,Z3413⟩⟩,⟨⟨Z693,(R Z5196 u36 36),Z693,Z693⟩,⟨(R u1 Z1674 1),(R (R Z5675 u36 36) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,(R Z6704 u116 116),Z2596,Z2596⟩,⟨Z3754,(R Z7781 u31 31),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4344 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z5357 u36 36),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,(R Z5820 u48 48),Z1902,Z1902⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z6995 u28 28) u92 92),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4564 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1124,(R Z5466 u48 48),Z1124,Z1124⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨(R u126 Z3203 126),(R Z7363 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4959 u48 48),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1381,(R Z5584 u93 93),Z1381,Z1381⟩,⟨(R u126 Z2391 126),Z6484,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,(R (R Z7645 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R Z5247 u36 36),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,(R Z5695 u36 36),Z1720,Z1720⟩,⟨Z2651,Z6767,Z2651,Z2651⟩,⟨Z4060,Z7822,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4210,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z788,Z5274,Z788,Z788⟩,⟨Z1756,Z5744,Z1756,Z1756⟩,⟨(R (R Z2692 u20 20) u36 36),(R (R (R Z6839 u28 28) u31 31) u92 92),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4422 u36 36),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),(R Z5393 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1971 u104 104),(R Z5853 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2958 121),Z7070,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4632,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),Z5496,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2202,Z6272,Z2202,Z2202⟩,⟨Z3317,(R Z7503 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z625,Z5010,Z625,Z625⟩,⟨(R u126 Z1546 126),Z5630,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2490,(R (R Z6560 u28 28) u92 92),Z2490,Z2490⟩,⟨Z3633,(R (R (R Z7740 u28 28) u31 31) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4272,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z5315 u36 36),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R Z5779 u117 117),Z1797,Z1797⟩,⟨(R u63 Z2827 63),Z6889,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z297,(R (R Z4486 u36 36) u48 48),Z297,Z297⟩,⟨Z1038,(R Z5413 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z6018,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7249 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z472,Z4686,Z472,Z472⟩,⟨(R u57 Z1248 57),(R (R Z5538 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2285,Z6340,Z2285,Z2285⟩,⟨Z3372,(R (R Z7578 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5040 u48 48),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1642,(R Z5661 u36 36),Z1642,Z1642⟩,⟨(R u121 Z2547 121),(R Z6648 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R (R Z7763 u28 28) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4321 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z881,Z5342,Z881,Z881⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5800 u48 48) u107 107),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6951,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4516,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5446 u36 36),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2086 57),Z6090,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3118 u116 116),(R Z7323 u31 31),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4930 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1331,(R (R Z5566 u48 48) u93 93),Z1331,Z1331⟩,⟨Z2342,Z6420,Z2342,Z2342⟩,⟨Z3424,Z7612,Z3424,Z3424⟩⟩,⟨⟨Z701,Z5209,Z701,Z701⟩,⟨(R u65 Z1689 65),(R (R Z5680 u36 36) u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6714,Z2611,Z2611⟩,⟨Z3799,(R (R Z7787 u31 31) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4360,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z906 84),(R Z5361 u36 36),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u117 117),Z5826,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2939 57),(R (R Z7000 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4577,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1128,Z5470,Z1128,Z1128⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6196 u28 28) u92 92),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3207 126),(R Z7369 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4964,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1387,(R Z5592 u36 36),Z1387,Z1387⟩,⟨(R u63 Z2413 63),(R (R Z6496 u28 28) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3489,(R (R Z7651 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5251 u36 36) u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u36 36),(R Z5700 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2657,(R (R Z6783 u28 28) u92 92),Z2657,Z2657⟩,⟨(R Z4076 u36 36),Z7850,(R Z4076 u36 36),(R Z4076 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4224,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),Z5290,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1760,(R (R Z5754 u48 48) u107 107),Z1760,Z1760⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z6844 u28 28) u92 92),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z261,(R Z4436 u107 107),Z261,Z261⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5398 u48 48),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1975,Z5860,Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z7081,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨(R u84 Z1221 84),(R Z5504 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2210 u171 171),(R Z6288 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3321,(R (R Z7527 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z638,Z5019,Z638,Z638⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5638,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2502 u104 104),(R (R Z6568 u28 28) u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3642,(R (R Z7747 u28 28) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4286 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5319,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),(R Z5784 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2834 63),Z6900,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4491 u36 36),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1047,(R (R Z5424 u48 48) u93 93),Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z6036,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R (R Z7253 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z478 76),Z4702,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1270 121),(R Z5548 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2289 u107 107),(R (R Z6364 u28 28) u92 92),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3380,(R (R Z7589 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z679,(R Z5047 u117 117),Z679,Z679⟩,⟨(R Z1655 u92 92),(R Z5666 u36 36),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2563,Z6662,Z2563,Z2563⟩,⟨Z3725,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4328,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z5346,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1879,(R Z5808 u107 107),Z1879,Z1879⟩,⟨Z2885,Z6970,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z335 7),Z4536,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R (R Z5450 u36 36) u117 117),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6116,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7333 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4939,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1339,(R (R Z5570 u48 48) u93 93),Z1339,Z1339⟩,⟨Z2347,Z6440,Z2347,Z2347⟩,⟨Z3430,Z7622,Z3430,Z3430⟩⟩,⟨⟨Z705,(R Z5215 u48 48),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5685 u36 36),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6748,Z2619,Z2619⟩,⟨Z3823,(R Z7791 u31 31),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4380 u93 93),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z915,(R Z5375 u48 48),Z915,Z915⟩,⟨Z1925,(R Z5832 u117 117),Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R (R Z7004 u31 31) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4584,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1141 7),(R Z5478 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6212,Z2171,Z2171⟩,⟨(R u63 Z3228 63),(R Z7418 u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4984 u48 48),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1391 u92 92),(R Z5601 u48 48),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2429,Z6520,Z2429,Z2429⟩,⟨Z3501,(R Z7656 u31 31),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R Z5255 u36 36),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,(R Z5710 u48 48),Z1740,Z1740⟩,⟨(R Z2661 u116 116),(R (R Z6808 u28 28) u92 92),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4112,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),(R Z5261 u48 48),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1749,Z5730,Z1749,Z1749⟩,⟨Z2667,Z6817,Z2667,Z2667⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4400 u93 93),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z942 u20 20),Z5380,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5840 u48 48),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),(R Z7025 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4602 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,(R Z5488 u48 48),Z1191,Z1191⟩,⟨Z2186,Z6244,Z2186,Z2186⟩,⟨(R u126 Z3301 126),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z605,(R (R Z4993 u36 36) u107 107),Z605,Z605⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z5614,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2451 u127 127),(R (R Z6544 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3521,Z7717,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4244,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),Z5301,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1765,(R Z5769 u48 48),Z1765,Z1765⟩,⟨(R u126 Z2813 126),(R Z6852 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z270,Z4460,Z270,Z270⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5404 u117 117),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z5984,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7141 u31 31),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z458,(R Z4666 u48 48),Z458,Z458⟩,⟨(R u84 Z1227 84),(R (R (R Z5525 u36 36) u48 48) u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6308,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3328,(R Z7533 u31 31),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u93 93),(R Z5029 u48 48),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z5650,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2507,(R Z6592 u31 31),Z2507,Z2507⟩,⟨Z3651,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4300 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z5325,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1853,(R (R Z5792 u107 107) u117 117),Z1853,Z1853⟩,⟨(R u63 Z2843 63),Z6926,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4500 u36 36) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5433,Z1076,Z1076⟩,⟨Z2046,Z6056,Z2046,Z2046⟩,⟨(R (R Z3069 u107 107) u127 127),Z7287,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z483,Z4722,Z483,Z483⟩,⟨Z1288,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1288,Z1288⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6392,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3388,(R (R Z7594 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z689,Z5054,Z689,Z689⟩,⟨(R u1 Z1666 1),(R (R Z5672 u36 36) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6680 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3750,(R Z7776 u31 31),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4340,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R (R Z5354 u36 36) u107 107),Z897,Z897⟩,⟨Z1897,(R Z5817 u48 48),Z1897,Z1897⟩,⟨Z2913,Z6986,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z340 7),(R Z4561 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1119,Z5459,Z1119,Z1119⟩,⟨(R u121 Z2119 121),Z6160,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),(R (R Z7356 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4955,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5579 u93 93),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2386 126),Z6468,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,Z7637,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),Z5237,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R (R Z5691 u36 36) u48 48),Z1706,Z1706⟩,⟨Z2630,(R Z6759 u104 104),Z2630,Z2630⟩,⟨Z3914,(R (R Z7796 u31 31) u116 116),Z3914,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4200 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z783 u12 12) u48 48),Z5266,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1753,Z5740,Z1753,Z1753⟩,⟨(R (R Z2689 u20 20) u36 36),Z6823,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5386 u107 107) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1959,(R Z5845 u48 48),Z1959,Z1959⟩,⟨(R u121 Z2955 121),(R Z7059 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4616 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,(R Z5492 u48 48),Z1202,Z1202⟩,⟨Z2194,(R Z6260 u31 31),Z2194,Z2194⟩,⟨(R u126 Z3305 126),(R (R Z7491 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z618,(R Z4999 u36 36),Z618,Z618⟩,⟨(R u126 Z1542 126),(R Z5622 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2484,(R (R Z6554 u28 28) u92 92),Z2484,Z2484⟩,⟨Z3548,(R (R (R Z7737 u28 28) u31 31) u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4264,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z808,(R Z5307 u117 117),Z808,Z808⟩,⟨Z1791,Z5774,Z1791,Z1791⟩,⟨(R Z2821 u117 117),Z6866,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z294,(R Z4476 u36 36),Z294,Z294⟩,⟨Z1028,Z5409,Z1028,Z1028⟩,⟨(R u7 Z1993 7),(R Z5996 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7176,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4680 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),(R (R Z5530 u36 36) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2281 76),Z6328,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3355,(R (R Z7568 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z5037 u48 48),Z657,Z657⟩,⟨Z1635,(R Z5658 u36 36),Z1635,Z1635⟩,⟨(R u121 Z2535 121),(R Z6636 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R (R Z7756 u28 28) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4308,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R (R Z5333 u48 48) u93 93),Z864,Z864⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5797 u48 48) u107 107),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6937 u31 31),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4506 u36 36),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,(R Z5443 u36 36),Z1088,Z1088⟩,⟨(R (R Z2055 u36 36) u48 48),Z6076,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7301,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z491,Z4924,Z491,Z491⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5561 u93 93),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2334,(R (R Z6410 u28 28) u92 92),Z2334,Z2334⟩,⟨Z3415,(R Z7602 u31 31),Z3415,Z3415⟩⟩,⟨⟨Z695,Z5198,Z695,Z695⟩,⟨(R u1 Z1677 1),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2607 u116 116),Z6706,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,(R Z7784 u31 31),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4348,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),(R Z5358 u36 36),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1908,(R Z5821 u48 48),Z1908,Z1908⟩,⟨(R Z2928 u104 104),(R (R (R Z6996 u28 28) u92 92) u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z344 7),Z4568,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1125,Z5467,Z1125,Z1125⟩,⟨Z2140,Z6188,Z2140,Z2140⟩,⟨(R u126 Z3204 126),(R Z7364 u31 31),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4960,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1384,(R Z5588 u36 36),Z1384,Z1384⟩,⟨(R u126 Z2393 126),(R Z6488 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,(R (R Z7648 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R Z5248 u36 36),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R Z5696 u36 36),Z1729,Z1729⟩,⟨Z2652,(R (R Z6769 u28 28) u92 92),Z2652,Z2652⟩,⟨Z4064,(R Z7826 u104 104),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4212,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z790 76),Z5275,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1757,Z5745,Z1757,Z1757⟩,⟨Z2732,(R (R Z6840 u28 28) u92 92),Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4424 u36 36),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),Z5394,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1972 u104 104),Z5855,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2959 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4633 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1208 u20 20),Z5497,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2204,(R Z6276 u104 104),Z2204,Z2204⟩,⟨Z3318,Z7511,Z3318,Z3318⟩⟩,⟨⟨Z626,(R Z5014 u48 48),Z626,Z626⟩,⟨(R Z1547 u93 93),(R Z5632 u48 48),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2493,(R (R (R Z6562 u28 28) u92 92) u116 116),Z2493,Z2493⟩,⟨Z3635,(R (R Z7742 u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4276,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z5316,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,Z5780,Z1803,Z1803⟩,⟨Z2829,(R (R Z6891 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨Z298,(R (R Z4488 u36 36) u48 48),Z298,Z298⟩,⟨Z1041,Z5415,Z1041,Z1041⟩,⟨(R u71 Z2016 71),Z6020,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7250 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z473,Z4688,Z473,Z473⟩,⟨(R u57 Z1253 57),(R Z5540 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2286 76),Z6348,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3373,Z7581,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5042,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1652,(R (R Z5663 u36 36) u107 107),Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6650,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R (R (R Z7764 u28 28) u92 92) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4322 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R Z5343 u107 107),Z882,Z882⟩,⟨Z1871,(R Z5802 u107 107),Z1871,Z1871⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6953,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4520 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5447 u36 36) u48 48),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z6092,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7325,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z517 u12 12),Z4935,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1336 u92 92),(R (R Z5567 u48 48) u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2344,Z6424,Z2344,Z2344⟩,⟨Z3425,(R Z7613 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z702,(R Z5210 u36 36),Z702,Z702⟩,⟨(R u65 Z1692 65),(R Z5681 u36 36),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u116 116),Z6718,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3800,(R (R Z7788 u31 31) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4364,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z908,Z5363,Z908,Z908⟩,⟨(R Z1922 u117 117),(R Z5828 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2940 57),(R Z7001 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4579,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R (R Z5474 u48 48) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6200 u31 31),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3208 126),Z7382,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4966 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1388 u92 92),(R Z5593 u36 36),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2418 63),(R Z6500 u31 31),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3491,(R Z7652 u31 31),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),(R Z5252 u36 36),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u36 36),(R (R Z5702 u36 36) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2658,(R Z6784 u31 31),Z2658,Z2658⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4228 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),(R Z5292 u48 48),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1761,(R Z5759 u107 107),Z1761,Z1761⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z6846 u28 28) u92 92) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z264,Z4440,Z264,Z264⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z5399 u48 48) u117 117),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R Z1976 u104 104),(R Z5863 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2963 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z446,(R Z4652 u48 48),Z446,Z446⟩,⟨Z1223,Z5506,Z1223,Z1223⟩,⟨(R Z2213 u171 171),Z6292,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3322,(R (R (R Z7529 u28 28) u92 92) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5022 u48 48) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5640,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2503,(R Z6572 u31 31),Z2503,Z2503⟩,⟨Z3644,(R (R Z7748 u28 28) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4288 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z5320 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),Z5786,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2836 63),Z6901,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4492 u36 36),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R Z5428 u93 93),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6040,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),(R (R Z7254 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4704,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1271 121),(R Z5549 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z6368 u31 31),Z2295,Z2295⟩,⟨Z3382,(R (R Z7590 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z680,Z5048,Z680,Z680⟩,⟨(R Z1657 u92 92),(R Z5667 u36 36),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2564,Z6664,Z2564,Z2564⟩,⟨Z3726,(R Z7769 u31 31),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4329,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),Z5347,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1888,(R Z5809 u107 107),Z1888,Z1888⟩,⟨Z2888,(R (R Z6972 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z336 7),(R Z4540 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,(R Z5451 u36 36),Z1112,Z1112⟩,⟨(R u57 Z2100 57),Z6128,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3195 126),(R Z7334 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4940 u36 36),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1340 u92 92),(R Z5574 u93 93),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u126 Z2377 126),(R Z6444 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z7626 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z5216,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R Z5687 u36 36) u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6752,Z2620,Z2620⟩,⟨Z3854,(R (R Z7792 u31 31) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4384 u93 93),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z917,Z5376,Z917,Z917⟩,⟨Z1928,(R Z5833 u117 117),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z7005 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R (R Z4594 u48 48) u107 107),Z387,Z387⟩,⟨(R u7 Z1145 7),(R Z5479 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z6216 u104 104),Z2177,Z2177⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R Z7444 u28 28) u31 31) u92 92),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4985,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5606,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2431,Z6524,Z2431,Z2431⟩,⟨Z3503,(R (R Z7658 u31 31) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z754,(R Z5256 u36 36),Z754,Z754⟩,⟨Z1741,Z5711,Z1741,Z1741⟩,⟨(R Z2662 u116 116),(R Z6809 u31 31),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4096 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z780 u12 12) u48 48),Z5262,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1750,(R Z5732 u48 48),Z1750,Z1750⟩,⟨Z2668,(R (R Z6819 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z194,(R Z4404 u93 93),Z194,Z194⟩,⟨Z943,(R (R Z5383 u48 48) u107 107),Z943,Z943⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5841 u48 48),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2952 121),Z7031,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4608 u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,(R Z5489 u48 48),Z1196,Z1196⟩,⟨Z2187,Z6248,Z2187,Z2187⟩,⟨(R u126 Z3302 126),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z606,(R (R Z4995 u36 36) u48 48),Z606,Z606⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5615,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6548 u28 28) u92 92),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3524,(R (R (R Z7733 u28 28) u31 31) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4245,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z802 76),(R Z5303 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1787 u36 36),(R (R Z5770 u48 48) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2815 126),(R Z6853 u31 31),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z271,Z4464,Z271,Z271⟩,⟨Z1023,Z5405,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5988,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7142 u31 31),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z459,(R Z4667 u48 48),Z459,Z459⟩,⟨Z1228,(R (R Z5526 u36 36) u93 93),Z1228,Z1228⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R Z6312 u28 28) u92 92),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3351,(R Z7535 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z652,Z5031,Z652,Z652⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5653 u36 36),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),(R (R Z6596 u31 31) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R (R Z7753 u28 28) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4304,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z5327 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R Z5793 u107 107),Z1859,Z1859⟩,⟨Z2848,Z6931,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),(R Z4502 u36 36),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5436 u48 48),Z1077,Z1077⟩,⟨(R (R Z2052 u36 36) u48 48),Z6060,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z3071,Z7295,Z3071,Z3071⟩⟩,⟨⟨Z484,Z4724,Z484,Z484⟩,⟨Z1296,(R (R Z5556 u93 93) u107 107),Z1296,Z1296⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6400,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3390,(R (R (R Z7595 u28 28) u92 92) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z691,Z5193,Z691,Z691⟩,⟨(R u1 Z1668 1),(R (R (R Z5673 u36 36) u48 48) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6686 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3752,(R Z7779 u31 31),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4341 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R Z5355 u36 36),Z899,Z899⟩,⟨Z1898,(R Z5818 u48 48),Z1898,Z1898⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R (R Z6992 u28 28) u31 31) u92 92),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4562 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,Z5462,Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z6172,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),(R (R Z7358 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4956,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1378,(R (R Z5581 u93 93) u117 117),Z1378,Z1378⟩,⟨(R u126 Z2388 126),Z6472,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,Z7642,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R Z5240 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5693 u36 36),Z1712,Z1712⟩,⟨Z2631,Z6761,Z2631,Z2631⟩,⟨Z3966,(R Z7817 u116 116),Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4204,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z784 u12 12) u48 48),(R Z5270 u48 48),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1754,Z5741,Z1754,Z1754⟩,⟨(R (R Z2690 u20 20) u36 36),Z6826,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R Z5387 u107 107),Z958,Z958⟩,⟨Z1968,(R (R Z5848 u48 48) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z7062,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4624 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5494,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2196,Z6264,Z2196,Z2196⟩,⟨(R u126 Z3306 126),(R Z7492 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,(R Z5000 u36 36),Z620,Z620⟩,⟨(R u126 Z1544 126),(R Z5623 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2486,(R (R Z6556 u28 28) u92 92),Z2486,Z2486⟩,⟨Z3613,(R (R (R Z7738 u28 28) u31 31) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4266 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z5308 u117 117),Z811,Z811⟩,⟨Z1792,Z5776,Z1792,Z1792⟩,⟨Z2825,Z6868,Z2825,Z2825⟩⟩,⟨⟨Z295,(R Z4484 u36 36),Z295,Z295⟩,⟨Z1030,Z5410,Z1030,Z1030⟩,⟨(R u7 Z1995 7),Z6008,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R (R Z7178 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4684,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1242 57),(R (R Z5535 u48 48) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2283 76),(R Z6332 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3357,Z7571,Z3357,Z3357⟩⟩,⟨⟨Z663,(R (R Z5038 u48 48) u117 117),Z663,Z663⟩,⟨Z1640,(R (R Z5659 u36 36) u117 117),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z6642,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4316 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z869,(R Z5338 u93 93),Z869,Z869⟩,⟨(R Z1868 u116 116),(R (R (R Z5798 u48 48) u107 107) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6940,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4507 u36 36),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5444 u36 36),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2056 u36 36) u48 48),Z6080,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7314,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,(R Z4925 u36 36),Z493,Z493⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5562 u93 93) u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,(R (R Z6412 u28 28) u92 92),Z2336,Z2336⟩,⟨Z3420,(R (R Z7603 u31 31) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z699,(R Z5201 u48 48),Z699,Z699⟩,⟨(R u1 Z1678 1),(R (R Z5677 u36 36) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2608 u116 116),Z6708,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3757,(R (R Z7785 u31 31) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5359 u36 36) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,Z5823,Z1919,Z1919⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z6997 u28 28) u92 92),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4572,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1126,Z5468,Z1126,Z1126⟩,⟨Z2151,Z6192,Z2151,Z2151⟩,⟨(R u126 Z3205 126),(R Z7366 u31 31),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4962 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1385,(R (R Z5589 u36 36) u107 107),Z1385,Z1385⟩,⟨(R u126 Z2394 126),Z6492,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3475,(R (R Z7649 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5249 u36 36) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1731,(R (R Z5698 u36 36) u117 117),Z1731,Z1731⟩,⟨Z2655,(R Z6770 u31 31),Z2655,Z2655⟩,⟨(R Z4068 u93 93),Z7831,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R (R Z5278 u48 48) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1758,(R Z5748 u117 117),Z1758,Z1758⟩,⟨Z2735,(R (R Z6841 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4428,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1002 84),Z5395,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1973 u104 104),(R Z5857 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2960 121),(R Z7073 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4636 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),Z5501,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2207,Z6282,Z2207,Z2207⟩,⟨Z3319,(R Z7513 u31 31),Z3319,Z3319⟩⟩,⟨⟨Z629,Z5015,Z629,Z629⟩,⟨Z1585,(R Z5633 u48 48),Z1585,Z1585⟩,⟨Z2499,(R (R (R Z6564 u28 28) u92 92) u116 116),Z2499,Z2499⟩,⟨Z3637,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,(R Z4280 u107 107),Z35,Z35⟩,⟨(R u1 Z825 1),Z5317,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),Z5781,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 Z2830 63),(R Z6892 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4489 u36 36),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,(R (R Z5419 u36 36) u93 93),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z6024 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7251 u28 28) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z476,(R Z4696 u117 117),Z476,Z476⟩,⟨(R u57 Z1254 57),(R (R Z5544 u48 48) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2287 76),Z6352,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3375,Z7587,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5044,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1653 u92 92),(R Z5664 u36 36),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R Z2556 u117 117),Z6652,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3692,(R (R (R Z7766 u28 28) u92 92) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4323 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z884,Z5344,Z884,Z884⟩,⟨Z1876,(R Z5804 u107 107),Z1876,Z1876⟩,⟨Z2878,(R (R Z6961 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4524,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1103,(R Z5448 u36 36),Z1103,Z1103⟩,⟨(R u57 Z2091 57),Z6098,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7327 u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z519,Z4937,Z519,Z519⟩,⟨(R Z1337 u92 92),(R (R (R Z5568 u48 48) u93 93) u117 117),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨Z3427,Z7617,Z3427,Z3427⟩⟩,⟨⟨Z703,Z5211,Z703,Z703⟩,⟨(R u65 Z1694 65),(R Z5682 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R (R Z6721 u28 28) u92 92),Z2613,Z2613⟩,⟨Z3818,(R (R (R Z7789 u31 31) u104 104) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4372 u93 93),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z909,(R Z5364 u107 107),Z909,Z909⟩,⟨(R Z1923 u117 117),Z5829,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2941 57),(R Z7002 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4580,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5475 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6204,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3209 126),Z7392,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4972 u48 48) u93 93),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1389 u92 92),(R (R Z5594 u36 36) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2420 63),Z6512,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3498,(R Z7653 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R Z5253 u36 36),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1736 u36 36),(R (R Z5703 u36 36) u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2659,(R Z6788 u104 104),Z2659,Z2659⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4232,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,(R Z5296 u48 48),Z798,Z798⟩,⟨Z1762,(R Z5761 u48 48),Z1762,Z1762⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6847 u28 28) u92 92),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,Z4448,Z267,Z267⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5400 u48 48),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R Z5864 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z7107,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z447,(R Z4656 u48 48),Z447,Z447⟩,⟨Z1224,(R Z5519 u93 93),Z1224,Z1224⟩,⟨Z2242,Z6296,Z2242,Z2242⟩,⟨Z3323,(R (R Z7530 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z647,(R Z5024 u107 107),Z647,Z647⟩,⟨(R (R Z1604 u87 87) u127 127),Z5641,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2504 u104 104),(R Z6576 u31 31),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3645,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4292,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z5321,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),(R (R Z5789 u48 48) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2839 63),Z6920,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4494 u36 36),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5429 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6044,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4709 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),(R (R Z5551 u93 93) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6376,Z2310,Z2310⟩,⟨Z3384,(R (R Z7591 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z681,Z5049,Z681,Z681⟩,⟨(R Z1658 u92 92),(R (R Z5668 u36 36) u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2570,(R Z6668 u116 116),Z2570,Z2570⟩,⟨Z3727,(R Z7773 u31 31),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4331,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),Z5349,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R (R Z5811 u107 107) u117 117),Z1893,Z1893⟩,⟨Z2897,(R Z6973 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z337 7),Z4544,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1113,(R Z5452 u36 36),Z1113,Z1113⟩,⟨(R u57 Z2102 57),(R Z6136 u31 31),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),(R Z7344 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z531,(R Z4945 u48 48),Z531,Z531⟩,⟨Z1341,(R Z5575 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6452,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z7631,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),Z5220,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R Z5688 u36 36) u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2621,(R (R Z6754 u28 28) u92 92),Z2621,Z2621⟩,⟨Z3866,(R Z7793 u31 31),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4388 u93 93) u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z938 u20 20),Z5377,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z5835,Z1931,Z1931⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7006 u31 31),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4595 u48 48) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5481 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z6224,Z2180,Z2180⟩,⟨(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R Z7445 u28 28) u92 92),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4987 u117 117),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1464,(R Z5610 u48 48),Z1464,Z1464⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R (R Z6536 u28 28) u31 31) u92 92),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3505,(R Z7659 u31 31),Z3505,Z3505⟩⟩,⟨⟨Z758,Z5258,Z758,Z758⟩,⟨Z1743,Z5714,Z1743,Z1743⟩,⟨(R Z2663 u116 116),Z6811,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4192,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z781 u12 12) u48 48),Z5263,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1751,(R Z5736 u48 48),Z1751,Z1751⟩,⟨Z2671,(R Z6820 u31 31),Z2671,Z2671⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R Z5384 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1955,(R (R Z5843 u48 48) u117 117),Z1955,Z1955⟩,⟨(R u121 Z2953 121),Z7056,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4612 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R (R Z5490 u48 48) u117 117),Z1197,Z1197⟩,⟨Z2188,Z6252,Z2188,Z2188⟩,⟨(R u126 Z3303 126),(R (R Z7452 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z609,(R Z4996 u36 36),Z609,Z609⟩,⟨(R u126 Z1539 126),(R (R Z5618 u48 48) u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R (R Z6550 u28 28) u92 92) u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3545,(R (R (R Z7734 u28 28) u31 31) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),Z5304,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1788 u36 36),(R Z5771 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2816 126),(R Z6855 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,(R Z4472 u36 36),Z290,Z290⟩,⟨Z1025,Z5406,Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R (R Z5990 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z7144 u31 31),Z3018,Z3018⟩⟩,⟨⟨(R Z461 u12 12),(R Z4668 u48 48),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1232 u87 87),(R (R Z5527 u36 36) u93 93),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2279,(R Z6316 u31 31),Z2279,Z2279⟩,⟨Z3352,(R (R Z7537 u31 31) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z653,Z5034,Z653,Z653⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5656 u36 36) u48 48),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),(R Z6600 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4306,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R (R Z5328 u36 36) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5794 u107 107),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2857,Z6934,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z320 71),(R Z4504 u36 36),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5437,Z1079,Z1079⟩,⟨(R Z2053 u36 36),(R (R Z6064 u28 28) u92 92),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3079,(R (R Z7297 u28 28) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z485,Z4921,Z485,Z485⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5557 u93 93) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2323,Z6404,Z2323,Z2323⟩,⟨Z3412,(R (R Z7596 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z692,Z5195,Z692,Z692⟩,⟨(R u1 Z1672 1),(R (R Z5674 u36 36) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6688 u104 104),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3753,(R (R Z7780 u31 31) u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4342 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z5356 u36 36) u48 48),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R (R Z5819 u48 48) u117 117),Z1899,Z1899⟩,⟨(R Z2926 u116 116),(R (R Z6993 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4563 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1123,(R Z5464 u107 107),Z1123,Z1123⟩,⟨(R u121 Z2128 121),Z6176,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),(R (R Z7359 u28 28) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4957 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1379,(R (R Z5582 u93 93) u117 117),Z1379,Z1379⟩,⟨(R u126 Z2390 126),(R Z6476 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,(R (R (R Z7643 u28 28) u31 31) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),Z5245,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,(R (R Z5694 u36 36) u117 117),Z1718,Z1718⟩,⟨Z2632,Z6766,Z2632,Z2632⟩,⟨Z4056,(R Z7821 u116 116),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4208 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z785 76),Z5271,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1755,(R Z5743 u117 117),Z1755,Z1755⟩,⟨(R (R Z2691 u20 20) u36 36),Z6828,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z969 u87 87),(R Z5388 u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1969,(R Z5850 u48 48),Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z7067,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4628,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),(R Z5495 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2198,Z6268,Z2198,Z2198⟩,⟨(R Z3315 u127 127),(R (R Z7502 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨(R u126 Z1545 126),(R Z5625 u48 48),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2487,(R (R Z6558 u28 28) u92 92),Z2487,Z2487⟩,⟨Z3632,(R (R (R (R Z7739 u28 28) u31 31) u92 92) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4268 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5310,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z5777,Z1794,Z1794⟩,⟨Z2826,Z6878,Z2826,Z2826⟩⟩,⟨⟨Z296,(R (R Z4485 u36 36) u48 48),Z296,Z296⟩,⟨Z1032,(R Z5412 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z6012 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R (R Z7217 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4685,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1245 57),(R Z5537 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2284 76),Z6338,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3359,Z7577,Z3359,Z3359⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5039 u48 48),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1641,(R Z5660 u36 36),Z1641,Z1641⟩,⟨(R u121 Z2542 121),Z6644,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4320,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,(R Z5340 u36 36),Z873,Z873⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5799 u48 48) u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6950 u31 31),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4508 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5445 u36 36) u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2083,(R Z6084 u104 104),Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7322 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z514 u12 12),Z4927,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,(R Z5564 u93 93),Z1322,Z1322⟩,⟨Z2339,(R Z6416 u31 31),Z2339,Z2339⟩,⟨Z3422,(R Z7604 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z700,Z5206,Z700,Z700⟩,⟨(R Z1680 u161 161),(R (R Z5678 u36 36) u107 107),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R Z2610 u116 116),(R Z6710 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3794,(R Z7786 u31 31),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R Z4356 u117 117),Z141,Z141⟩,⟨(R u84 Z905 84),(R Z5360 u36 36),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u117 117),Z5825,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R (R Z6999 u28 28) u92 92) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4576 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1127,(R Z5469 u117 117),Z1127,Z1127⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6194 u28 28) u92 92),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3206 126),(R Z7367 u31 31),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4963,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1386,(R (R Z5591 u36 36) u48 48),Z1386,Z1386⟩,⟨Z2401,(R (R Z6494 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3488,(R (R (R Z7650 u28 28) u92 92) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z742 71),(R Z5250 u36 36),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R Z5699 u36 36),Z1732,Z1732⟩,⟨Z2656,Z6772,Z2656,Z2656⟩,⟨Z4072,(R Z7842 u116 116),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4220 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),(R Z5283 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1759,Z5750,Z1759,Z1759⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6842 u28 28) u92 92),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z247,Z4432,Z247,Z247⟩,⟨(R u84 Z1008 84),(R Z5397 u48 48),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1974 u104 104),(R Z5858 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2961 121),Z7076,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z4640,Z436,Z436⟩,⟨(R u84 Z1220 84),(R Z5503 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2209,Z6284,Z2209,Z2209⟩,⟨Z3320,(R (R (R Z7522 u28 28) u31 31) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z632,Z5018,Z632,Z632⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5636 u48 48),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2501 u104 104),(R (R Z6566 u28 28) u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3641,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4284,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z5318 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5783 u117 117),Z1814,Z1814⟩,⟨Z2832,Z6895,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z303 7),(R Z4490 u36 36),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1046,(R Z5421 u93 93),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6026,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4700,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1265 121),(R Z5545 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2288 76),Z6360,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3376,(R (R (R Z7588 u28 28) u31 31) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5045,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u92 92),(R (R Z5665 u36 36) u48 48),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2560,(R Z6656 u104 104),Z2560,Z2560⟩,⟨Z3696,(R (R Z7767 u28 28) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4324 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R Z5345 u48 48),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1877,(R Z5805 u107 107),Z1877,Z1877⟩,⟨Z2884,Z6964,Z2884,Z2884⟩⟩,⟨⟨Z334,(R Z4528 u48 48),Z334,Z334⟩,⟨Z1105,(R Z5449 u36 36),Z1105,Z1105⟩,⟨(R u57 Z2093 57),Z6112,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7331,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4938 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1338 u92 92),(R (R Z5569 u48 48) u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2346,(R Z6432 u104 104),Z2346,Z2346⟩,⟨Z3428,(R Z7621 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z704,Z5212,Z704,Z704⟩,⟨(R u65 Z1695 65),(R Z5684 u36 36),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2616,Z6730,Z2616,Z2616⟩,⟨Z3821,(R (R Z7790 u31 31) u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4376 u36 36) u93 93),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z910,Z5371,Z910,Z910⟩,⟨Z1924,Z5830,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7003 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4582,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5476 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z6208,Z2164,Z2164⟩,⟨(R u126 Z3210 126),(R (R Z7413 u28 28) u92 92),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4977 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1390 u92 92),(R Z5596 u36 36),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2423 u48 48),(R Z6516 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3500,(R Z7654 u31 31),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5254 u36 36) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,(R Z5705 u36 36),Z1739,Z1739⟩,⟨(R Z2660 u116 116),Z6806,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4236,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,Z5298,Z799,Z799⟩,⟨Z1763,Z5766,Z1763,Z1763⟩,⟨(R u126 Z2809 126),(R Z6850 u31 31),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z268,Z4452,Z268,Z268⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5401 u48 48),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z5866,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7122,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z450,(R (R Z4660 u48 48) u117 117),Z450,Z450⟩,⟨(R u84 Z1225 84),(R (R Z5522 u36 36) u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2245,Z6300,Z2245,Z2245⟩,⟨Z3325,(R Z7531 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R Z649 u93 93),(R Z5026 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5645,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2505 u104 104),(R Z6580 u31 31),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3647,(R (R Z7750 u28 28) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4296,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5323 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,(R Z5790 u107 107),Z1846,Z1846⟩,⟨(R u63 Z2840 63),(R (R Z6922 u28 28) u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4496 u36 36),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5431 u36 36),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),Z6048,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3048 121),(R (R Z7256 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4712 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,Z6380,Z2313,Z2313⟩,⟨Z3385,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z5051 u117 117),Z683,Z683⟩,⟨Z1659,(R Z5669 u36 36),Z1659,Z1659⟩,⟨Z2576,Z6672,Z2576,Z2576⟩,⟨Z3729,(R (R Z7774 u31 31) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4332,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z5350,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,(R (R Z5812 u107 107) u117 117),Z1894,Z1894⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6976,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z338 7),Z4548,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,Z5454,Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z6144,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z7352,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4953,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R Z5577 u93 93) u117 117),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R u126 Z2382 126),(R (R Z6456 u28 28) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R (R Z7633 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R Z5233 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5689 u36 36) u48 48) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6756,Z2623,Z2623⟩,⟨Z3868,(R (R Z7794 u31 31) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4392 u93 93),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z940 u20 20),(R Z5378 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,(R Z5838 u48 48),Z1937,Z1937⟩,⟨(R u121 Z2949 121),(R Z7008 u31 31),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4596 u48 48) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5482,Z1182,Z1182⟩,⟨Z2183,Z6236,Z2183,Z2183⟩,⟨(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R Z7446 u28 28) u92 92),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4989,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5611,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2449 u107 107),(R (R Z6540 u28 28) u92 92),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3517,Z7672,Z3517,Z3517⟩⟩,⟨⟨Z761,(R Z5259 u107 107),Z761,Z761⟩,⟨Z1744,Z5715,Z1744,Z1744⟩,⟨(R Z2664 u116 116),Z6812,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4104⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38430 ok38430)
