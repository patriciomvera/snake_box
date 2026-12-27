import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s35865 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060319243) (lf 101164465848332) (lf 90117)) (node (lf 56627600613411) (lf 125351037190168) (lf 8781587024572645507120) (lf 56627600613411)) (node (lf 119311039013061) (lf 105559156686912) (lf 119311039013061) (lf 119311039013061)) (node (lf 15839396016) (lf 1130514568150859812) (lf 15839396016) (lf 15839396016))) (node (node (lf 79791760605869320014209030) (lf 125353654517800) (lf 7969741119849947774998) (lf 79791760605869320014209030)) (node (lf 8707655931444491223180) (lf 85770363551772) (lf 972891875701358672) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 7114244172) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 138004682702958) (lf 1941693) (lf 1941693))) (node (node (lf 14027071633) (lf 125351037075467) (lf 936839992696242214) (lf 14027071633)) (node (lf 1107986675349635222) (lf 136347495645224) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16644776136) (lf 1117019159881777254) (lf 16644776136) (lf 16644776136)) (node (lf 3309863) (lf 5682272789415183171592) (lf 3309863) (lf 3309863))) (node (node (lf 156132597514252) (lf 116553870016536) (lf 90166933569572) (lf 156132597514252)) (node (lf 55531042054213) (lf 9150620983040286703660) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 1130517865612050452) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 7674728314962298044424) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138823) (lf 9328754712) (lf 7010456383720266088468) (lf 1138823)) (node (lf 26940786647049) (lf 85767947091996) (lf 1071965575314260038) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 1116998268757917760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 1130514568285077542) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 94567328743468) (lf 7453367393773962166294) (lf 1663115)) (node (lf 11879702695) (lf 5771837480) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522401300) (lf 1026937269984608340) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 134703328510020) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 9060434006) (lf 107762877792324) (lf 12013756563)) (node (lf 35738356244527) (lf 1026915279751823404) (lf 35738356244527) (lf 35738356244527)) (node (lf 8523603999) (lf 1103478674856214536) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 7674539163777948139528) (lf 3424565) (lf 3424565))) (node (node (lf 8117414157133615939732) (lf 1116987273641295896) (lf 101166210678822) (lf 8117414157133615939732)) (node (lf 8412670170696942895236) (lf 1035937872303685690) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273269289) (lf 1130517865746268182) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539297) (lf 972852293282758664) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 85771235573788) (lf 7969732111551181389844) (lf 1409392645)) (node (lf 783720904639398026) (lf 1116978477548388380) (lf 891817186803892286) (lf 783720904639398026)) (node (lf 12249124497688531386380) (lf 1117002666804346952) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147495) (lf 1130512369530224682) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 5771837451) (lf 972859989193064470) (lf 253963)) (node (lf 11215908654132681310224) (lf 105561572507688) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 47834326425623) (lf 1117009264277127252) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 1103512764146368586) (lf 3293453) (lf 3293453))) (node (node (lf 116558702747780) (lf 9060728922) (lf 7674593222366639472676) (lf 116558702747780)) (node (lf 106115691421857) (lf 900814489246040108) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 1130484879725854732) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 7305649318299359805448) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 1026926274868150296) (lf 1071947978162028582) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 116555346772026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609002) (lf 137999044821018) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342701) (lf 7969660049559096819724) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1105927) (lf 94560953106439) (lf 936830092662407188) (lf 1105927)) (node (lf 11068532857727317475340) (lf 85770363306012) (lf 7969930297422576746566) (lf 11068532857727317475340)) (node (lf 16040730831) (lf 1026930673317609544) (lf 16040730831) (lf 16040730831)) (node (lf 1121531563521802424) (lf 1130517867491098672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 927837190414745734) (lf 954868683447631936) (lf 101165405372442) (lf 927837190414745734)) (node (lf 20669939732) (lf 8456339496) (lf 20669939732) (lf 20669939732)) (node (lf 48934106505241) (lf 125351439925338) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490073) (lf 720652915320127496) (lf 3490073) (lf 3490073))) (node (node (lf 50029859676187) (lf 136347495776267) (lf 936849888569327652) (lf 50029859676187)) (node (lf 6644392003) (lf 8412670155297269645356) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820260004) (lf 137998105378828) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244363) (lf 7453250292487068925960) (lf 3244363) (lf 3244363))) (node (node (lf 8338730055520019054755) (lf 7114162200) (lf 93465468452906) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 126450951569466) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 134704134357072) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 909815095054909452) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 85771235328024) (lf 7969885229540465754124) (lf 155659)) (node (lf 10847144904496058220550) (lf 125351439925272) (lf 1071953475720249392) (lf 10847144904496058220550)) (node (lf 972891882211819716) (lf 1116998268757835840) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974899) (lf 134701181108260) (lf 974899) (lf 974899))) (node (node (lf 900799099506311300) (lf 9329000488) (lf 7453250300183650320406) (lf 900799099506311300)) (node (lf 1433647) (lf 900814488306286632) (lf 118754235891800) (lf 1433647)) (node (lf 5839151123) (lf 7114276940) (lf 5839151123) (lf 5839151123)) (node (lf 69826975227967) (lf 1130514569895690302) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1543675923) (lf 136347495530507) (lf 891809493980594224) (lf 1543675923)) (node (lf 16644571321) (lf 1117018059967332392) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844703002698) (lf 1130484879457419272) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244331) (lf 7231799291609604079624) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682651) (lf 7113867288) (lf 7010555472807673069606) (lf 121506840682651)) (node (lf 97926681115941660810297348) (lf 900825483422728250) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 1130488178931875862) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391835) (lf 7674737322161552801800) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 9328836632) (lf 738678309751390228) (lf 1204363)) (node (lf 10920688686960707141640) (lf 85770363011100) (lf 1071967774337515594) (lf 10920688686960707141640)) (node (lf 13826089098) (lf 105561572720704) (lf 13826089098) (lf 13826089098)) (node (lf 2056419) (lf 1130522264866586662) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 94565113888779) (lf 7969885235038023893014) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 7114014760) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 116556688965716) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 1103492972668338246) (lf 3514795) (lf 3514795))) (node (node (lf 1677893651) (lf 136347495612427) (lf 108862389420102) (lf 1677893651)) (node (lf 69823350956063) (lf 94566456180780) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658223678075989245982) (lf 1103486371437723656) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359035) (lf 792721504474628104) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 5771837464) (lf 7674737338654227218470) (lf 2080595991)) (node (lf 56630687899719) (lf 116553870311482) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500509225) (lf 1130534358420930582) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506533) (lf 5682263784414951669772) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630814725) (lf 954848892238331932) (lf 7969759133148945661972) (lf 4630814725)) (node (lf 1417261) (lf 864776896402423836) (lf 891820485338775620) (lf 1417261)) (node (lf 5436465227) (lf 9150539933640156676168) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 138000118562858) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 9328869434) (lf 738678310154043418) (lf 647199)) (node (lf 12953460911) (lf 1026930672914726952) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 136347495645270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 134704133898320) (lf 3244303) (lf 3244303))) (node (node (lf 10256524826167014998022) (lf 1117018061242564708) (lf 7010528450110397169700) (lf 10256524826167014998022)) (node (lf 106115557171361) (lf 900814490588217388) (lf 106115557171361) (lf 106115557171361)) (node (lf 1035953273856082082) (lf 1130493675819008012) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227973) (lf 8781388844198808289288) (lf 3227973) (lf 3227973))) (node (node (lf 6644097059) (lf 954873077803057176) (lf 891813892698193962) (lf 6644097059)) (node (lf 1646665) (lf 125351037157434) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 137999850668070) (lf 1941613) (lf 1941613)) (node (lf 3309935) (lf 7305586270103599759372) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 3892641799) (lf 891800697216483350) (lf 581639)) (node (lf 130304007577771) (lf 1026906483659030556) (lf 972886377472131142) (lf 130304007577771)) (node (lf 1071971074416656582) (lf 1035937873914544200) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1007723) (lf 134701986414640) (lf 1007723) (lf 1007723))) (node (node (lf 5435957261) (lf 1026926277485690944) (lf 7674737332057157451802) (lf 5435957261)) (node (lf 12416606359) (lf 1035944469373550632) (lf 12416606359) (lf 12416606359)) (node (lf 5973385241) (lf 1117019159478976602) (lf 5973385241) (lf 5973385241)) (node (lf 3277083) (lf 5534689829625983565832) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 136348771008632) (lf 855774096133701668) (lf 50031738740763)) (node (lf 15235326147) (lf 94564040491052) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 87970863341588) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7305703361494888349704) (lf 3457357) (lf 3457357))) (node (node (lf 3020234789) (lf 116554273030168) (lf 101166881767472) (lf 3020234789)) (node (lf 48933703852041) (lf 8456585274) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 16845635678) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391869) (lf 738667311011233804) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 9060171800) (lf 8781559983183671934988) (lf 548883)) (node (lf 15503581351) (lf 8456585240) (lf 936856486981271620) (lf 15503581351)) (node (lf 972891882211803272) (lf 8486457142587358347328) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 811091) (lf 1103478676869480486) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 9060728872) (lf 7453277321781414592534) (lf 1138699)) (node (lf 7449485359) (lf 1026915279751708712) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1117018059967332428) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529086) (lf 138001460740158) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5570256915) (lf 8456339467) (lf 111063023747146) (lf 5570256915)) (node (lf 11585104751532957909034) (lf 136347495776296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 134700912934920) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3391789) (lf 7969669054559328321544) (lf 3391789) (lf 3391789))) (node (node (lf 88521223348365) (lf 864785690750451736) (lf 792724800862027814) (lf 88521223348365)) (node (lf 125908377182403) (lf 105559156588602) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 1130496975025029142) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539291) (lf 8781541966586139164680) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 7113736199) (lf 101165808386068) (lf 1597587)) (node (lf 58827831877675) (lf 8412490002516081475612) (lf 1071971072872398928) (lf 58827831877675)) (node (lf 59928820162635) (lf 9150620994035402981440) (lf 59928820162635) (lf 59928820162635)) (node (lf 1859763) (lf 1130534359494672422) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 94566456066059) (lf 7674755344256643710998) (lf 95118293049477)) (node (lf 16040583343) (lf 105558217064488) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 116556688998484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 1103500669249847366) (lf 3227913) (lf 3227913))) (node (node (lf 5704491029) (lf 126452897726554) (lf 114359947477072) (lf 5704491029)) (node (lf 11732696719620923834398) (lf 864785692227010604) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 23623090256) (lf 1130517864806744072) (lf 23623090256) (lf 23623090256)) (node (lf 3244351) (lf 936836692550746120) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 7114014744) (lf 7674755353052736733222) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 126450682921018) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757367775272) (lf 1130496975293464602) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457383) (lf 6272559594774731063308) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221568645) (lf 1026906486276390940) (lf 101165002637332) (lf 13221568645)) (node (lf 59926403964965) (lf 8486403079600620503068) (lf 936856481612562500) (lf 59926403964965)) (node (lf 5302214727) (lf 1035937872303800392) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 138001058758704) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 9060565050) (lf 909815095994433562) (lf 1187975)) (node (lf 12953460881) (lf 109959619084328) (lf 12953460881) (lf 12953460881)) (node (lf 5973401685) (lf 1117018059967332438) (lf 5973401685) (lf 5973401685)) (node (lf 3195157) (lf 134704670769240) (lf 3195157) (lf 3195157))) (node (node (lf 13745439023113) (lf 126450951569419) (lf 7010555471708161441828) (lf 13745439023113)) (node (lf 869299194305118368) (lf 94563771973676) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731139018789) (lf 1130500272888872972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 7010510420318724866056) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 1035937872303685656) (lf 7453376411968333201450) (lf 11476967587)) (node (lf 48933703852103) (lf 125351037190202) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693645) (lf 16443179168) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 6272586616372495335436) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 105557411561483) (lf 6493992586751244533782) (lf 1630343)) (node (lf 130303739125901) (lf 1026906483659063324) (lf 1071965570348154950) (lf 130303739125901)) (node (lf 5436448785) (lf 116554004594764) (lf 5436448785) (lf 5436448785)) (node (lf 25502367852) (lf 138001998348358) (lf 25502367852) (lf 25502367852))) (node (node (lf 9731940489) (lf 105562176995392) (lf 747687708834709540) (lf 9731940489)) (node (lf 16577405095) (lf 6040502312) (lf 16577405095) (lf 16577405095)) (node (lf 5973286937) (lf 136347898544218) (lf 5973286937) (lf 5973286937)) (node (lf 3391773) (lf 6272559592575707807752) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957989897477251082) (lf 85767946993688) (lf 7674755351953225105444) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 1026915279752085548) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 1130494775867523092) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244369) (lf 891813890416492552) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565667) (lf 1117009263874179096) (lf 7674737344151785357360) (lf 125905692565667)) (node (lf 99135164195684672269221896) (lf 900825484362317888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131407076245678) (lf 1130494776941264932) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506557) (lf 7453250294686092181516) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 105562444922904) (lf 7674521155976508391444) (lf 1138821)) (node (lf 57727112241189) (lf 864776894657396764) (lf 936857586492899398) (lf 57727112241189)) (node (lf 58829979623499) (lf 105559156768832) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 1130507971215212582) (lf 2023669) (lf 2023669))) (node (node (lf 614411) (lf 94561892663307) (lf 792716004769005590) (lf 614411)) (node (lf 4228243495) (lf 94566456066088) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 136347495776332) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 1130512371275055172) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 1035944471588290644) (lf 891817190561988670) (lf 14161191059)) (node (lf 12953559213) (lf 94563100737580) (lf 12953559213) (lf 12953559213)) (node (lf 8523604059) (lf 1130493675550572552) (lf 8523604059) (lf 8523604059)) (node (lf 3244337) (lf 720660611901636616) (lf 3244337) (lf 3244337))) (node (node (lf 121506840682637) (lf 94563771711512) (lf 909828290939273254) (lf 121506840682637)) (node (lf 125908377182341) (lf 109956263641146) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 1130507970141470742) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 7969930263337716285448) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 136347495104523) (lf 936836693356052500) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 85767007715356) (lf 12348883038) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 1116998269160849472) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007269) (lf 1130507971483648042) (lf 2007269) (lf 2007269))) (node (node (lf 774704907479523466) (lf 9328754746) (lf 8781559988681230073878) (lf 774704907479523466)) (node (lf 35737416572945) (lf 1026926274868150312) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775721031) (lf 1026937271729553492) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 1103496271471706186) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 9329000538) (lf 10738270302) (lf 85771907383428)) (node (lf 1581121) (lf 864785693569187884) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 137997836943368) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 6272631650169745866760) (lf 3375425) (lf 3375425))) (node (node (lf 10805805200) (lf 105558217064472) (lf 972868785286086694) (lf 10805805200)) (node (lf 113812943986883) (lf 116554004594746) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076801099) (lf 1130511268944838682) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359083) (lf 7231790286609372577804) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 85771235967004) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 59926672416781) (lf 85767947386908) (lf 7969903275824812474438) (lf 59926672416781)) (node (lf 7449731143) (lf 1035937872303833160) (lf 7449731143) (lf 7449731143)) (node (lf 206716307046488) (lf 1103490772168654896) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695883) (lf 9060728890) (lf 828753601236353050) (lf 1695883)) (node (lf 417811) (lf 125351037075496) (lf 417811) (lf 417811)) (node (lf 5973401673) (lf 126452293746774) (lf 5973401673) (lf 5973401673)) (node (lf 3293463) (lf 138004682096734) (lf 3293463) (lf 3293463))) (node (node (lf 1261056275853262868) (lf 126452897923174) (lf 7969786163542802956324) (lf 1261056275853262868)) (node (lf 4765294659) (lf 94565114150956) (lf 4765294659) (lf 4765294659)) (node (lf 13134568224772871192612) (lf 1130512367516958732) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457353) (lf 747672311913824264) (lf 3457353) (lf 3457353))) (node (node (lf 12013854883) (lf 116553870311448) (lf 909820589526040618) (lf 12013854883)) (node (lf 48933166964745) (lf 8456454202) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 134703329050692) (lf 1941733) (lf 1941733)) (node (lf 3424633) (lf 8781343810401557757964) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134926082057) (lf 116557292929064) (lf 7969732112650693017622) (lf 40134926082057)) (node (lf 103915460010125) (lf 1026906484061798428) (lf 8781587038866296668234) (lf 103915460010125)) (node (lf 14027399313) (lf 116556688949324) (lf 14027399313) (lf 14027399313)) (node (lf 2007277) (lf 138003206307928) (lf 2007277) (lf 2007277))) (node (node (lf 10805715081) (lf 1035937872303685643) (lf 90170691747876) (lf 10805715081)) (node (lf 12819161239) (lf 136347495612456) (lf 12819161239) (lf 12819161239)) (node (lf 136354006204616) (lf 125352782151780) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162407) (lf 7453151213295266594824) (lf 3162407) (lf 3162407))) (node (node (lf 10403070090) (lf 94560953106456) (lf 936838888755429412) (lf 10403070090)) (node (lf 46734143692867) (lf 94566456442924) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798886) (lf 138001058529300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 101164197412872) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 126450683002904) (lf 7969903263730184568880) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 9150485886046581620800) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973843152) (lf 138001058660388) (lf 15973843152) (lf 15973843152)) (node (lf 3408255) (lf 7674638245168773726220) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 136348770959367) (lf 7453340366678639755276) (lf 155653)) (node (lf 56628003282983) (lf 7114276888) (lf 972874282844225584) (lf 56628003282983)) (node (lf 114912455598217) (lf 1026926274868248640) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007735) (lf 1130517866685792292) (lf 1007735) (lf 1007735))) (node (node (lf 110510650499205) (lf 126450682626059) (lf 747680007824130070) (lf 110510650499205)) (node (lf 8707709976289488486540) (lf 1116978477951549468) (lf 8781623070961850581072) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 136347495612492) (lf 5704933395) (lf 5704933395)) (node (lf 1810621) (lf 1103489673596534846) (lf 1810621) (lf 1810621))) (node (node (lf 14027202705) (lf 126450682920971) (lf 91270203293734) (lf 14027202705)) (node (lf 1107989974287171734) (lf 8456454184) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136354006204616) (lf 136347898544234) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326247) (lf 6272568599774962565128) (lf 3326247) (lf 3326247))) (node (node (lf 156132597465100) (lf 5771690008) (lf 1071946878650482724) (lf 156132597465100)) (node (lf 55531042086981) (lf 1116987273641803820) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 1103500665894404116) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424599) (lf 7969876220142187741192) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204359) (lf 116557292929048) (lf 7305604288900155785236) (lf 1204359)) (node (lf 57727649128485) (lf 1026906483658653724) (lf 936859785516154954) (lf 57727649128485)) (node (lf 99740291233317385855918090) (lf 1026926274868363328) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 1103496269055787046) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 94567328858156) (lf 7674728322658879438870) (lf 1155085)) (node (lf 12819243183) (lf 6040272936) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 1035944469373567060) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 138001863393348) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 9328869462) (lf 909835987118014534) (lf 14161240211)) (node (lf 35738356244511) (lf 1035922479140782124) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451415) (lf 1130500272620437512) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 693629116385280008) (lf 3473717) (lf 3473717))) (node (node (lf 8117414157133615939724) (lf 109955995090968) (lf 1071957877524906022) (lf 8117414157133615939724)) (node (lf 1026937276495052932) (lf 109958276907066) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738633) (lf 137998776385558) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 74773770780680) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483134469) (lf 900805696709787676) (lf 828753600833699860) (lf 2483134469)) (node (lf 95669055742090) (lf 85770363158556) (lf 7969930293024530235454) (lf 95669055742090)) (node (lf 12249124496039062568972) (lf 109959619117128) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147479) (lf 1130514568553513002) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 9328836666) (lf 972859989864153110) (lf 385035)) (node (lf 11215908654132547092496) (lf 109956263641128) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 65427317907527) (lf 125351037190230) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326221) (lf 1130534361910591562) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 8456454155) (lf 747687705076613156) (lf 1237015)) (node (lf 106115691389105) (lf 900814489514475564) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1130485979237498892) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 7674584199774221926408) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 105560230330392) (lf 1071947978162110502) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1117009263874179130) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133265261412394) (lf 137999044902938) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162479) (lf 666609716973174796) (lf 3162479) (lf 3162479)))) (node (node (node (lf 73735) (lf 94567060045864) (lf 936830093333495828) (lf 73735)) (node (lf 11068532859376786243596) (lf 954848888949997596) (lf 936857580453101638) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 9150611991234194735176) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 1103500667773452336) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 105558888153099) (lf 7674728324857902694426) (lf 1187857)) (node (lf 169328146415636) (lf 116554004594728) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426882073) (lf 1117018059967332442) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522841) (lf 7010393326728413020168) (lf 3522841) (lf 3522841))) (node (node (lf 50029725442067) (lf 136348770959466) (lf 972878685588357156) (lf 50029725442067)) (node (lf 13356277955) (lf 954857686116761644) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 1130534357749841932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260747) (lf 765686709752250376) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 136347495530520) (lf 891813893100847152) (lf 1351717)) (node (lf 48933166948361) (lf 1117019159478976570) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 138002669240400) (lf 61030076833871) (lf 61030076833871)) (node (lf 3187075) (lf 6493992581253686394892) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 9060024344) (lf 7969903243938975268876) (lf 286731)) (node (lf 10847144907794660253702) (lf 125352782102552) (lf 972881985465417790) (lf 10847144907794660253702)) (node (lf 936859236700815496) (lf 105561572606016) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007715) (lf 137999715991588) (lf 1007715) (lf 1007715))) (node (node (lf 109960357789828) (lf 136347495235591) (lf 7674611229068567592982) (lf 109960357789828)) (node (lf 3288719403) (lf 94563100622888) (lf 1071975465952804952) (lf 3288719403)) (node (lf 6107586627) (lf 136347495645260) (lf 6107586627) (lf 6107586627)) (node (lf 69826975096895) (lf 1130517868430622782) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1812111379) (lf 136348770959436) (lf 936845490254381104) (lf 1812111379)) (node (lf 34638576115739) (lf 125352782102568) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844703002650) (lf 1130485978969063432) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260715) (lf 7305586267904576503816) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 136347495235608) (lf 7674638259462424887334) (lf 86322065875085)) (node (lf 97926681115943860034904068) (lf 105558217064506) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846534) (lf 137999447932950) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440987) (lf 7969885227341442498568) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 9328869400) (lf 747685509006147604) (lf 1335435)) (node (lf 1400875) (lf 774704901707366428) (lf 972891881070067792) (lf 1400875)) (node (lf 13624688778) (lf 8486529200181396406336) (lf 13624688778) (lf 13624688778)) (node (lf 2056403) (lf 137999850127398) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 94567328989228) (lf 891795195900248086) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 136347495383080) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 1026937269984641108) (lf 121510599237781) (lf 121510599237781)) (node (lf 3383707) (lf 1130514570432561222) (lf 3383707) (lf 3383707))) (node (node (lf 1946361877) (lf 136348770959446) (lf 1071965573703647302) (lf 1946361877)) (node (lf 69823216705583) (lf 7379562415175108132908) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376071249) (lf 1130507969201946632) (lf 6376071249) (lf 6376071249)) (node (lf 3391803) (lf 855771899257929736) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 6040272920) (lf 891803991993270310) (lf 4228112411)) (node (lf 56630687883331) (lf 5771984954) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196222757368004680) (lf 137999447965722) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3539301) (lf 720657313635139596) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 85771235803164) (lf 7674638249566820237332) (lf 9463472261)) (node (lf 26941055131685) (lf 8412580074508629049372) (lf 7674755369545411149892) (lf 26941055131685)) (node (lf 5436465223) (lf 954873080621727816) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 134701583761450) (lf 16712130791) (lf 16712130791))) (node (node (lf 647215) (lf 125351036928007) (lf 747685509408800794) (lf 647215)) (node (lf 106114751766673) (lf 1035937872303685672) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 8456454230) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 138002668781648) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 125353386295396) (lf 7969759141945038684196) (lf 84023517438318590189256710)) (node (lf 106115557105825) (lf 9150485875051465343020) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 6272640657369000624136) (lf 3162439) (lf 3162439))) (node (node (lf 3422904355) (lf 109956934729752) (lf 936849888971980842) (lf 3422904355)) (node (lf 44535120453701) (lf 7114244154) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 138000119103530) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 7453160222693544607756) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122439) (lf 9060171816) (lf 936836693490270230) (lf 1122439)) (node (lf 103915460059301) (lf 85769021210652) (lf 972886378143219782) (lf 103915460059301)) (node (lf 1712209) (lf 1117002666804592712) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 138000521297968) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 1035933476740448320) (lf 7969930273233320935450) (lf 3288473609)) (node (lf 12819308711) (lf 116555346772008) (lf 12819308711) (lf 12819308711)) (node (lf 66526426865737) (lf 126452293746778) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293467) (lf 5682263782215928414216) (lf 3293467) (lf 3293467))) (node (node (lf 50031738707987) (lf 774704900767711256) (lf 7674728330355460833316) (lf 50031738707987)) (node (lf 13624729795) (lf 1035922479141011500) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 137999447916564) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 7674638242969750470664) (lf 3490125) (lf 3490125))) (node (node (lf 55528357437477) (lf 1026937269984591896) (lf 7674701315354766327856) (lf 55528357437477)) (node (lf 57729796874249) (lf 136347898544186) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538181550126) (lf 16442982504) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3416479) (lf 828753600296828940) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 3892510731) (lf 972854492306014220) (lf 548899)) (node (lf 1035923583015338118) (lf 136347898544152) (lf 972885284000301124) (lf 1035923583015338118)) (node (lf 1663051) (lf 954868681233039424) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1130500274633703462) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 8456044555) (lf 7674638250666331865110) (lf 106507)) (node (lf 3154468903) (lf 1035922479140667432) (lf 3154468903) (lf 3154468903)) (node (lf 116562394103954) (lf 125352782102604) (lf 116562394103954) (lf 116562394103954)) (node (lf 14093884496544902398014) (lf 134702925938750) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10134659219) (lf 9329164364) (lf 118759605141592) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 8456585256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832803997) (lf 87970058035208) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 675614717204676616) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638229) (lf 900814488306286616) (lf 855785095410728998) (lf 103914654638229)) (node (lf 125908377215173) (lf 105560230330426) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720617126) (lf 1103478675795738646) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277151) (lf 7674755336560062316552) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 7113736203) (lf 855771900063236116) (lf 1597603)) (node (lf 58827831894059) (lf 8486276978811053899804) (lf 118759604600920) (lf 58827831894059)) (node (lf 44535388921869) (lf 1035933475868033088) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 1103478677137915946) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 105557411708939) (lf 7969903249436533407766) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 954868679756480552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 8486529211176512684116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 138001997611078) (lf 3260681) (lf 3260681))) (node (node (lf 83418980732527781374738436) (lf 126450683035659) (lf 114359947558992) (lf 83418980732527781374738436)) (node (lf 11732696719070832476190) (lf 864785692495446060) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 193520355442768) (lf 1103500665089097736) (lf 193520355442768) (lf 193520355442768)) (node (lf 3277119) (lf 87970057797640) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 136347495383064) (lf 7969930279830390702118) (lf 6375858207)) (node (lf 98531217821732469624815622) (lf 7114162234) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757233557544) (lf 1130500273828397082) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3228009) (lf 6493920523659648335884) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 101165002719252) (lf 10000375941)) (node (lf 59926403964941) (lf 9150485866255372320796) (lf 972885278631592004) (lf 59926403964941)) (node (lf 6375989323) (lf 109958277021768) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264484952) (lf 1103486374122078256) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1433745) (lf 9329000506) (lf 936836693758705690) (lf 1433745)) (node (lf 864788446912544912) (lf 116553870311464) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603593) (lf 125352782102614) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 1130534362850115672) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 1117019160485757030) (lf 7305703376888051138596) (lf 48929945346069)) (node (lf 869299194305052832) (lf 94564040409132) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134568226422340206660) (lf 138001058463756) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3293511) (lf 7305658325498614562824) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 109958276907032) (lf 7674737340853250474026) (lf 12013838499)) (node (lf 57729796874311) (lf 126450683035706) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 16845832352) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 105562444922920) (lf 7305649325995941199894) (lf 1122313)) (node (lf 103915728511141) (lf 85769021243420) (lf 7969930299621600002122) (lf 103915728511141)) (node (lf 5436416017) (lf 116554273030220) (lf 5436416017) (lf 5436416017)) (node (lf 2056429) (lf 138002266783818) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 109960223178824) (lf 891802896910827556) (lf 10805715085)) (node (lf 16577405079) (lf 125351037157416) (lf 16577405079) (lf 16577405079)) (node (lf 8120901657) (lf 9150621013826612281444) (lf 8120901657) (lf 8120901657)) (node (lf 3440925) (lf 828743704423596040) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897410068490) (lf 1026906483658555416) (lf 7969903257133114802212) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 1035922479141044268) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 1130496974890811412) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 936849886690279432) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565637) (lf 116556688949272) (lf 7969885249331675054128) (lf 125905692565637)) (node (lf 99135754527523827993837576) (lf 8412616123096857378880) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040960177) (lf 1130496975964553252) (lf 16040960177) (lf 16040960177)) (node (lf 3539325) (lf 7969759128750899150860) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 109960223064088) (lf 7969669061156398088212) (lf 1204357)) (node (lf 26940786663433) (lf 900805692213231644) (lf 972886383511928902) (lf 26940786663433)) (node (lf 58829979639883) (lf 1026926274868330560) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 1103489671985922086) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 94567328596012) (lf 972878684648833046) (lf 1155211)) (node (lf 7449468967) (lf 109955995090984) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 8456585292) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 1130514570298343492) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 1035944469373550603) (lf 104464342827070) (lf 10403111059)) (node (lf 12953559197) (lf 954857684640153644) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 1130494775062216712) (lf 8523604055) (lf 8523604055)) (node (lf 3309873) (lf 6051225685288554807304) (lf 3309873) (lf 3309873))) (node (node (lf 121506572181645) (lf 94564040146968) (lf 936849888703545382) (lf 121506572181645)) (node (lf 1026937276696404162) (lf 954873077803057210) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273498665) (lf 1130512368188047382) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440993) (lf 936823495592640520) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 136348770959384) (lf 87970863104020) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 85767947239452) (lf 130854232637544) (lf 90068884532267570048622602)) (node (lf 59928820162629) (lf 109956934762568) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007253) (lf 1103489672254357546) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 116553870163979) (lf 7969930271034297679894) (lf 253969)) (node (lf 91880723694654925561987088) (lf 1035933474257109032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 1035944470984310868) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 1130517869235929162) (lf 3195149) (lf 3195149))) (node (node (lf 116558702747794) (lf 136347495645195) (lf 6494001601647080685604) (lf 116558702747794)) (node (lf 175926223028272) (lf 9150449846254446313516) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 1130534357481406472) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 6493992579054663139336) (lf 3408193) (lf 3408193))) (node (node (lf 12886220956) (lf 954868679756480536) (lf 972868785957175334) (lf 12886220956)) (node (lf 127007083520195) (lf 116554273030202) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 1130512368456482842) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 7305577262904345001996) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 1116978478823964700) (lf 891794096388620308) (lf 13221666949)) (node (lf 59926403915789) (lf 1026906483658948636) (lf 909835982688829510) (lf 59926403915789)) (node (lf 7449862223) (lf 1117002666804461640) (lf 7449862223) (lf 7449862223)) (node (lf 136905775325369) (lf 1130512369932877872) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433735) (lf 8456192011) (lf 7674638252865355120666) (lf 1433735)) (node (lf 1466531) (lf 126450682921000) (lf 1466531) (lf 1466531)) (node (lf 8120901719) (lf 136347495776342) (lf 8120901719) (lf 8120901719)) (node (lf 3326231) (lf 138004682096744) (lf 3326231) (lf 3326231))) (node (node (lf 1261056275853262856) (lf 126452293746699) (lf 792723700679311396) (lf 1261056275853262856)) (node (lf 5033730115) (lf 1116987273641558060) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 1130514566540247052) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 8781397851398063046664) (lf 3490121) (lf 3490121))) (node (node (lf 15235080355) (lf 5771984920) (lf 909820590197129258) (lf 15235080355)) (node (lf 57729259986953) (lf 1035953265466703930) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941677) (lf 138001998151750) (lf 1941677) (lf 1941677)) (node (lf 3449251) (lf 747685508469276684) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79790579942186610048679940) (lf 116557561364520) (lf 6494001593950499291158) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 1026906485403975708) (lf 972888576495386698) (lf 130303739076749)) (node (lf 114912791167120) (lf 6040502348) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007261) (lf 16845832286) (lf 2007261) (lf 2007261))) (node (node (lf 11879456905) (lf 109960223506504) (lf 792724804620124198) (lf 11879456905)) (node (lf 855785096216887446) (lf 8456421416) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564360392) (lf 1117018060370149476) (lf 14564360392) (lf 14564360392)) (node (lf 3211559) (lf 7674512142180183867400) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 105557411561496) (lf 936838889426518052) (lf 1286173)) (node (lf 55531042021443) (lf 1026915280154820652) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214755541699262988326) (lf 1130507970007253012) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 855758702970912776) (lf 3473749) (lf 3473749))) (node (node (lf 125355399856260) (lf 7114244120) (lf 8781560002974881234992) (lf 125355399856260)) (node (lf 119311039013063) (lf 900825487046672448) (lf 119311039013063) (lf 119311039013063)) (node (lf 15973843120) (lf 1130507971080994852) (lf 15973843120) (lf 15973843120)) (node (lf 3441023) (lf 7969786150348663422988) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 136348502523915) (lf 7453367388276404027404) (lf 286725)) (node (lf 10846892702916925472774) (lf 136347495645208) (lf 972874283515314224) (lf 10846892702916925472774)) (node (lf 119310502109321) (lf 1035933474257207360) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 1103500666968145956) (lf 974947) (lf 974947))) (node (node (lf 79174032212100) (lf 126453166161960) (lf 8781397859094644441110) (lf 79174032212100)) (node (lf 8707709974640019669132) (lf 94561892663336) (lf 114356189380688) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 8456421452) (lf 6107619411) (lf 6107619411)) (node (lf 1126034063100707004) (lf 1130511271360757822) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 7674638256168252833928) (lf 9329000524) (lf 91270203375654) (lf 7674638256168252833928)) (node (lf 1107989973884518550) (lf 1035953265466703912) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232909840411) (lf 1103458883646619656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 6493929528659879837704) (lf 3408169) (lf 3408169))) (node (node (lf 88521223397525) (lf 125351036780568) (lf 828755801064947750) (lf 88521223397525)) (node (lf 55531042021381) (lf 94566456573996) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941351) (lf 137998642167828) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 882780300064096264) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335431) (lf 116557561364504) (lf 7453178241490100633620) (lf 1335431)) (node (lf 57727112224777) (lf 85769020833820) (lf 972888582535184458) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 105560230543424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 1130517866820010022) (lf 2023635) (lf 2023635))) (node (node (lf 42333143965709) (lf 1026915282369413164) (lf 7453376400973216923670) (lf 42333143965709)) (node (lf 16040468655) (lf 125351036928040) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530389) (lf 116555346788436) (lf 119311307530389) (lf 119311307530389)) (node (lf 3350935) (lf 134703328591940) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 126450683002891) (lf 936857584882286662) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 94565114003500) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 134702523547656) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 738678308946083848) (lf 3506485) (lf 3506485))) (node (node (lf 8117414155484147122316) (lf 5100748824) (lf 855775195645329446) (lf 8117414155484147122316)) (node (lf 1026937276696404100) (lf 1117002666804314170) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500738601) (lf 134700241584150) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424613) (lf 1071931485487693832) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630618117) (lf 85767007469579) (lf 7674593213570546450452) (lf 4630618117)) (node (lf 94569476931722) (lf 864776895462899740) (lf 7453376426261984362564) (lf 94569476931722)) (node (lf 12249124497688531337228) (lf 8486457146985404858440) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523800679) (lf 1130517867088445482) (lf 8523800679) (lf 8523800679))) (node (node (lf 253959) (lf 9060433978) (lf 8781623039076013375510) (lf 253959)) (node (lf 106114751783085) (lf 954873077803057192) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 126450683035734) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 1103500669920936016) (lf 3162383) (lf 3162383))) (node (node (lf 47830433718291) (lf 9329164378) (lf 8781397866791225835556) (lf 47830433718291)) (node (lf 106115691389089) (lf 8412616112101741101100) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 1130488178260787212) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 738665111987978248) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 1116998268757737496) (lf 7674638261661448142890) (lf 2886000675)) (node (lf 1035941177416278150) (lf 116556688949306) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288167125515646877738) (lf 1130534358689366042) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3244399) (lf 666609717644263436) (lf 3244399) (lf 3244399)))) (node (node (node (lf 188423) (lf 94560953106443) (lf 972858889681436692) (lf 188423)) (node (lf 97318390292645) (lf 954848890023739420) (lf 936857581124190278) (lf 97318390292645)) (node (lf 16040714443) (lf 1026930674659786824) (lf 16040714443) (lf 16040714443)) (node (lf 2056315) (lf 134701986332720) (lf 2056315) (lf 2056315))) (node (node (lf 1140957193) (lf 105562445103168) (lf 882790196339834906) (lf 1140957193)) (node (lf 20669825044) (lf 116554273030184) (lf 20669825044) (lf 20669825044)) (node (lf 5973385289) (lf 125352782102618) (lf 5973385289) (lf 5973385289)) (node (lf 3195163) (lf 7305541231908302716936) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 8456585227) (lf 101166076461092) (lf 50031738724379)) (node (lf 13624713411) (lf 9150539918246993887276) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1103464382010146836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 828759097586614280) (lf 3342667) (lf 3342667))) (node (node (lf 2751766563) (lf 8456339480) (lf 909828291610361904) (lf 2751766563)) (node (lf 57729259970569) (lf 126452293746746) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324303) (lf 134704671227992) (lf 69826438324303) (lf 69826438324303)) (node (lf 3219847) (lf 7453223273088327909388) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 9328459800) (lf 909804096851623948) (lf 548875)) (node (lf 10847144907794593103878) (lf 126450951569432) (lf 104465953521726) (lf 10847144907794593103878)) (node (lf 972888033719779464) (lf 954868679890862144) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007699) (lf 1130534359360454692) (lf 1007699) (lf 1007699))) (node (node (lf 109960827576454) (lf 136348502523944) (lf 7969759134248457289750) (lf 109960827576454)) (node (lf 3288719399) (lf 94563771711528) (lf 130849266532446) (lf 3288719399)) (node (lf 6107586579) (lf 8456454220) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 1103500668712976446) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 8456339463) (lf 96767761514544) (lf 1812127763)) (node (lf 34638576050203) (lf 1117019159478976552) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844702937114) (lf 1103466580228128776) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3309867) (lf 7453160220494521352200) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230805) (lf 8456044568) (lf 7969786164642314584102) (lf 121506572230805)) (node (lf 117111478853827) (lf 954868679756480570) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 1130493676490096662) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473755) (lf 891787499318853640) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597579) (lf 126452897726488) (lf 765699907515662356) (lf 1597579)) (node (lf 58827026571307) (lf 774704902915325980) (lf 114361558089808) (lf 58827026571307)) (node (lf 113263322349706) (lf 1026926275271098432) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056371) (lf 134701315325990) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 891795196571336726) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 8456192040) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 116555346821204) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 1103496271203270726) (lf 3178761) (lf 3178761))) (node (node (lf 1677893637) (lf 9060728918) (lf 936859783905542218) (lf 1677893637)) (node (lf 69823216705567) (lf 864785691555921964) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520355442768) (lf 1130512367248523272) (lf 193520355442768) (lf 193520355442768)) (node (lf 3522875) (lf 882793497022201864) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 125351036928024) (lf 891803992664358950) (lf 6375596059)) (node (lf 56630687948871) (lf 6040420410) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 1130493676758532122) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408231) (lf 6051198665889813790732) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000343173) (lf 85767946993675) (lf 7969786154746709934100) (lf 10000343173)) (node (lf 26941055131661) (lf 9150449837458353291292) (lf 909834883848290372) (lf 26941055131661)) (node (lf 6376005711) (lf 109957203279944) (lf 6376005711) (lf 6376005711)) (node (lf 2040055) (lf 138000118644778) (lf 2040055) (lf 2040055))) (node (node (lf 81605370723245044590002182) (lf 125353654517818) (lf 765699907918315546) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 109958276907048) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215052822) (lf 1035953265466703958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293455) (lf 1130534362313244752) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 125352782102539) (lf 765702102915039268) (lf 10256777031044682629126)) (node (lf 106115288670369) (lf 900814491930394668) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930430971973) (lf 1130496974353940492) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211591) (lf 6494001586253917896712) (lf 3211591) (lf 3211591))) (node (node (lf 6644129827) (lf 109957203165208) (lf 972878685991010346) (lf 6644129827)) (node (lf 57729259987013) (lf 136347495612474) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 134701986873392) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 7969669056758351577100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3892641803) (lf 87970997321750) (lf 1237127)) (node (lf 95119232770189) (lf 1116978477548617756) (lf 108858631241798) (lf 95119232770189)) (node (lf 5436465229) (lf 109959619362888) (lf 5436465229) (lf 5436465229)) (node (lf 1007675) (lf 1130534360165761072) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 1116998268757737479) (lf 936833391868379162) (lf 5435957257)) (node (lf 12819308695) (lf 1117009263874179112) (lf 12819308695) (lf 12819308695)) (node (lf 66526426865689) (lf 136347495776346) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326235) (lf 720657313366704136) (lf 3326235) (lf 3326235))) (node (node (lf 85231410240267290920763402) (lf 900805692213133336) (lf 7969885242734605287460) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 1116987273641639980) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 1103472078591655956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 792708307516522504) (lf 3178833) (lf 3178833))) (node (node (lf 6778331173) (lf 1035944469373550616) (lf 855780693203468336) (lf 6778331173)) (node (lf 57730333745161) (lf 900825483691229248) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911055) (lf 16845635688) (lf 16040911055) (lf 16040911055)) (node (lf 3441021) (lf 7453232280287582666764) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328607256) (lf 5682272796012252938260) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 774704900767809564) (lf 107764488405060) (lf 26940786663461)) (node (lf 58829174317131) (lf 9150539929242110165056) (lf 58829174317131) (lf 58829174317131)) (node (lf 679987) (lf 134702523793446) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 9329164328) (lf 7969786155846221561878) (lf 221195)) (node (lf 4228243499) (lf 94565113888808) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1117019159478976588) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 138001460822078) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403094675) (lf 116557292945492) (lf 12349341790) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 136347898544168) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832795804) (lf 137999447818248) (lf 14832795804) (lf 14832795804)) (node (lf 3178801) (lf 675614717875765256) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682645) (lf 94563100622872) (lf 882806693175001126) (lf 121506840682645)) (node (lf 117111478853765) (lf 1116998268757737530) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 1130500273559961622) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 909801897828368392) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 9329000472) (lf 891800697082265620) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 774704904928591900) (lf 118759604682840) (lf 58827831861283)) (node (lf 59928551710789) (lf 1116998268758081600) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224480056518695862450) (lf 1130500274902138922) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 702640716170477700) (lf 105562444922938) (lf 909809594409762838) (lf 702640716170477700)) (node (lf 1450033) (lf 105558888153128) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1026937270387376212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 134703462809670) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 126453166162010) (lf 118757993988184) (lf 117108525670547)) (node (lf 12953575599) (lf 8412580083304722071596) (lf 12953575599) (lf 12953575599)) (node (lf 23623041104) (lf 1130522262853320712) (lf 23623041104) (lf 23623041104)) (node (lf 3309887) (lf 87970057879560) (lf 3309887) (lf 3309887))) (node (node (lf 106113677893777) (lf 8456192024) (lf 936839988938145830) (lf 106113677893777)) (node (lf 98531217821735768226848774) (lf 136347495530554) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030211084363) (lf 138001058578458) (lf 61030211084363) (lf 61030211084363)) (node (lf 3309929) (lf 828743704692031500) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074117765) (lf 1035913685531148316) (lf 7674728321559367811092) (lf 11074117765)) (node (lf 26941055082509) (lf 900805695837372444) (lf 107759119614020) (lf 26941055082509)) (node (lf 7449731147) (lf 1117002666804428872) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 1130507971886301232) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695889) (lf 136348502523962) (lf 87971265757210) (lf 1695889)) (node (lf 1466419) (lf 5771984936) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 126450951569494) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 16442523742) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 1117019159478976523) (lf 7453277329477995986980) (lf 48929945346057)) (node (lf 869298094524989600) (lf 1026915279751970860) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13134568226422340206628) (lf 1130507969470382092) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3342663) (lf 7674593206973476683784) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 1117002666804314136) (lf 7969885246033140170794) (lf 15235063971)) (node (lf 44535120453641) (lf 7114276922) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 134702926397502) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 7453178237092054122508) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541666164741) (lf 109960223064104) (lf 7453223278585886048278) (lf 22541666164741)) (node (lf 97318390243469) (lf 1116978477548650524) (lf 936859779476357194) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 116555346772044) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056413) (lf 138002669437008) (lf 2056413) (lf 2056413))) (node (node (lf 11879456909) (lf 109960491647048) (lf 909817295420342308) (lf 11879456909)) (node (lf 12819259559) (lf 126450683002920) (lf 12819259559) (lf 12819259559)) (node (lf 66526426767385) (lf 1035953267077333092) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 7010429355525432049672) (lf 3490077) (lf 3490077))) (node (node (lf 10470252682) (lf 85769020735512) (lf 909817290991157284) (lf 10470252682)) (node (lf 1613893) (lf 94565114265644) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1103478675661520916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 972878683709308936) (lf 3375445) (lf 3375445))) (node (node (lf 94569074278532) (lf 6040502296) (lf 891809490222497840) (lf 94569074278532)) (node (lf 114912455614661) (lf 8486403099391829803072) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040730801) (lf 1103478676735262756) (lf 16040730801) (lf 16040730801)) (node (lf 3359103) (lf 765688908775505932) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 109960491499544) (lf 675621314274443284) (lf 1335429)) (node (lf 57727649128487) (lf 85767007567900) (lf 108863999950918) (lf 57727649128487)) (node (lf 58829979607107) (lf 1035933474257289280) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 1130511269750145062) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 864785690750451723) (lf 101165136855062) (lf 1269899)) (node (lf 7449600047) (lf 5100748840) (lf 7449600047) (lf 7449600047)) (node (lf 12544182333624451366932) (lf 136347898544204) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3219847) (lf 1103496271069052996) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 891820489096872004) (lf 12013723795)) (node (lf 12684992669) (lf 94563771826220) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 1103475376321282056) (lf 6376054815) (lf 6376054815)) (node (lf 3375413) (lf 6272586614173472079880) (lf 3375413) (lf 3375413))) (node (node (lf 6936696433977169445004) (lf 1026915279751708696) (lf 972878685722574886) (lf 6936696433977169445004)) (node (lf 954873085387358340) (lf 109956934729786) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500755017) (lf 1130514567211335702) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 936823496263729160) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 9060728856) (lf 87970863185940) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1026906483658801180) (lf 7453376422963449479230) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 1026930672914759752) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 1130511270018580522) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 116557561364538) (lf 936831192845123606) (lf 385041)) (node (lf 11215841098488869093392) (lf 105560230330408) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 1117009263874359380) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 138002266046538) (lf 3244301) (lf 3244301))) (node (node (lf 116558232961156) (lf 136348770959450) (lf 828753601907441700) (lf 116558232961156)) (node (lf 21475369022) (lf 900814488574951468) (lf 21475369022) (lf 21475369022)) (node (lf 7181492323) (lf 1103463281961631756) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 828752500516749320) (lf 3440961) (lf 3440961))) (node (node (lf 12886220944) (lf 105558888153112) (lf 8781623047872106397734) (lf 12886220944)) (node (lf 127007486189767) (lf 1026937269984591930) (lf 127007486189767) (lf 127007486189767)) (node (lf 58830516477995) (lf 1130514567479771162) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441003) (lf 7453151215494289850380) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 85770967695388) (lf 891794097059708948) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 1035913683047907356) (lf 909835983359918150) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 109959619231816) (lf 14027448523) (lf 14027448523)) (node (lf 136905708437720) (lf 1103492971191943216) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695879) (lf 9329164346) (lf 891813891624452122) (lf 1695879)) (node (lf 1466515) (lf 7114162216) (lf 1466515) (lf 1466515)) (node (lf 5973401625) (lf 8456585302) (lf 5973401625) (lf 5973401625)) (node (lf 3408153) (lf 5460866824533992112136) (lf 3408153) (lf 3408153))) (node (node (lf 1261056275853246472) (lf 126453166358630) (lf 792723701350400036) (lf 1261056275853246472)) (node (lf 5033746499) (lf 94566456328236) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 1130517865075179532) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 7010528434717234380808) (lf 3162443) (lf 3162443))) (node (node (lf 12013887651) (lf 6040420376) (lf 7969930282029413957674) (lf 12013887651)) (node (lf 48933703852101) (lf 125351439925306) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 134703731703882) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 765699906978791436) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760533807327459983364) (lf 5771689991) (lf 828753600967917590) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 1035913684658733084) (lf 8781623067663315697738) (lf 6936768500368374268044)) (node (lf 1728595) (lf 125351037157452) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 16443179112) (lf 2007229) (lf 2007229))) (node (node (lf 14026940553) (lf 6040420363) (lf 101166211137574) (lf 14026940553)) (node (lf 1107989974287270054) (lf 126450683035688) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16644776148) (lf 1117019159479009382) (lf 16644776148) (lf 16644776148)) (node (lf 3227943) (lf 7969660047360073564168) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 109955994943512) (lf 8781587017975575740452) (lf 15944730714125)) (node (lf 46734412161093) (lf 9150611975841031946284) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 1130512368053829652) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 7305793433487435923464) (lf 3490133) (lf 3490133))) (node (node (lf 125355869642884) (lf 136347495612440) (lf 7969930285327948841008) (lf 125355869642884)) (node (lf 114912455614601) (lf 954868679756578880) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857723101360) (lf 1130512369127571492) (lf 130857723101360) (lf 130857723101360)) (node (lf 3506559) (lf 891813890684928012) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548869) (lf 9060728843) (lf 7453376395475658784780) (lf 548869)) (node (lf 88859811084653856798556166) (lf 8456454168) (lf 8781623053369664536624) (lf 88859811084653856798556166)) (node (lf 119311039013001) (lf 105560230428736) (lf 119311039013001) (lf 119311039013001)) (node (lf 974931) (lf 137999715909668) (lf 974931) (lf 974931))) (node (node (lf 900799099506311300) (lf 9060565032) (lf 7305676347593705472022) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 864785690750451752) (lf 1071971067906293840) (lf 8707709976289488437388)) (node (lf 5839151171) (lf 125351037190220) (lf 5839151171) (lf 5839151171)) (node (lf 69826975227999) (lf 1130512370872401982) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1204243) (lf 136347495530503) (lf 891806195445710890) (lf 1204243)) (node (lf 16711688377) (lf 125351439925288) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 1130480481410842632) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 828744803935240200) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 126450682626072) (lf 828759099599880230) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 1116987274044571692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 1130534358286712852) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 882780300735184904) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 9060401176) (lf 7674539170375017906196) (lf 1597575)) (node (lf 57727649128457) (lf 1116978477548240924) (lf 111063023288394) (lf 57727649128457)) (node (lf 113263322349706) (lf 1116998268757950528) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023603) (lf 1103500667102363686) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 1035922481624170540) (lf 7674737329858134196246) (lf 42334217805837)) (node (lf 11745452199) (lf 126450682773544) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1117009263874195540) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 1130534361507938372) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 136348502523990) (lf 108862389338182) (lf 1220629)) (node (lf 69823350956079) (lf 1116987273641410604) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451359) (lf 138001058430984) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 747685508200841224) (lf 3522869) (lf 3522869))) (node (node (lf 8117414157133615890572) (lf 116553870163992) (lf 7674728331454972461094) (lf 8117414157133615890572)) (node (lf 1630279) (lf 109959619084346) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 137998776467478) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457381) (lf 5534689831825006821388) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 85771235721244) (lf 747678908312502292) (lf 2483200005)) (node (lf 95668988559498) (lf 864776896133988380) (lf 7674737355146901635140) (lf 95668988559498)) (node (lf 1695823) (lf 954873079279550536) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 1130522265135022122) (lf 8523800663) (lf 8523800663))) (node (node (lf 385055) (lf 6040272907) (lf 1071939182069088278) (lf 385055)) (node (lf 11879702701) (lf 109956934729768) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 7114276950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 138002668699728) (lf 3211535) (lf 3211535))) (node (node (lf 47830836387863) (lf 1035953265466703883) (lf 6494019616045590200356) (lf 47830836387863)) (node (lf 106115691323553) (lf 8486403088396713525292) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 137999447851020) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 738665112659066888) (lf 3195205) (lf 3195205))) (node (node (lf 3422871587) (lf 109956263641112) (lf 7969786166841337839658) (lf 3422871587)) (node (lf 1035941177349128326) (lf 6040502330) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176132714901618730) (lf 137999716450340) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3285391) (lf 8781316788803793485836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 94567328481320) (lf 972858890352525332) (lf 319495)) (node (lf 97318390292621) (lf 9150539909450900865052) (lf 8781587036667273412678) (lf 97318390292621)) (node (lf 16040714439) (lf 9150620998433449492552) (lf 16040714439) (lf 16040714439)) (node (lf 1040507) (lf 138000521216048) (lf 1040507) (lf 1040507))) (node (node (lf 3288473613) (lf 105559156588555) (lf 7453376403172240179226) (lf 3288473613)) (node (lf 12416606375) (lf 1026937269984591912) (lf 12416606375) (lf 12416606375)) (node (lf 8120901717) (lf 126450951569498) (lf 8120901717) (lf 8120901717)) (node (lf 3244315) (lf 7453115184498247565320) (lf 3244315) (lf 3244315))) (node (node (lf 50029859659795) (lf 136348502573176) (lf 7674701308757696561188) (lf 50029859659795)) (node (lf 14161584323) (lf 954857687458938924) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 1130488178797658132) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391821) (lf 7010555456314998652936) (lf 3391821) (lf 3391821))) (node (node (lf 6778298403) (lf 116554004594712) (lf 972878686393663536) (lf 6778298403)) (node (lf 57730333810761) (lf 136347495776314) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438324271) (lf 16442982494) (lf 69826438324271) (lf 69826438324271)) (node (lf 3375485) (lf 7969732107153134878732) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 94567060045848) (lf 909804097522712588) (lf 286739)) (node (lf 15503515811) (lf 136347495776280) (lf 909834889216999492) (lf 15503515811)) (node (lf 972891882211819656) (lf 8412670166292385923136) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1007667) (lf 1130496976098770982) (lf 1007667) (lf 1007667))) (node (node (lf 109960827576452) (lf 136348770959400) (lf 7305703369191469744150) (lf 109960827576452)) (node (lf 4228259887) (lf 94564040146984) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 125351439925324) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 134702925856830) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422773267) (lf 9060728908) (lf 108864000491590) (lf 3422773267)) (node (lf 32439015923739) (lf 126452293746728) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388194831515674) (lf 1130488177992351752) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326251) (lf 7674521149379438624776) (lf 3326251) (lf 3326251))) (node (node (lf 121506572230797) (lf 94561892663320) (lf 792724800190939174) (lf 121506572230797)) (node (lf 125907571876035) (lf 105558888153146) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 1130494776001740822) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 891787499989942280) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 126453166161944) (lf 792721505279934484) (lf 1335443)) (node (lf 58826892337187) (lf 7822194192156302082076) (lf 114361558171728) (lf 58826892337187)) (node (lf 44535388921925) (lf 1026926276613275712) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 137999850209318) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 94567060717612) (lf 8781541974282720559126) (lf 95118293082253)) (node (lf 16040452263) (lf 900825483422728232) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 1117009263874228308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 1130517868967493702) (lf 3211529) (lf 3211529))) (node (node (lf 5704458261) (lf 8456421387) (lf 972888580924571722) (lf 5704458261)) (node (lf 11732417495893935505438) (lf 7822284272944942678060) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 23623090264) (lf 1130514566271811592) (lf 23623090264) (lf 23623090264)) (node (lf 3211583) (lf 891800696276959240) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 126450682773528) (lf 8781541983078813581350) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 125351037075514) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 1130494776270176282) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424615) (lf 6124985642184786214924) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074084997) (lf 85771235835932) (lf 972878684514615316) (lf 11074084997)) (node (lf 24741897609229) (lf 8412616103305648078876) (lf 936856480941473860) (lf 24741897609229)) (node (lf 7449747535) (lf 1026930672914841672) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 1130534359763107882) (lf 2023655) (lf 2023655))) (node (node (lf 1187979) (lf 126453166161978) (lf 891800697484918810) (lf 1187979)) (node (lf 11879686289) (lf 1117002666804314152) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 125351439925334) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 134704670687320) (lf 3326223) (lf 3326223))) (node (node (lf 10134634630) (lf 125353654730852) (lf 828759099465662500) (lf 10134634630)) (node (lf 869299194305118384) (lf 954857684640301100) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930430971941) (lf 1103478675124649996) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227975) (lf 828753600028393480) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 1026930672914726936) (lf 101166479114282) (lf 11208532131)) (node (lf 40136939708425) (lf 8456421434) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 138000521756720) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 720660612170072076) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 9328607272) (lf 87970997403670) (lf 1368199)) (node (lf 130303739125925) (lf 85770363387932) (lf 1071965570348073030) (lf 130303739125925)) (node (lf 5436448841) (lf 1117002667207360584) (lf 5436448841) (lf 5436448841)) (node (lf 1007725) (lf 138001461477438) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 1116998270033264704) (lf 84669375430682) (lf 5436219409)) (node (lf 12416508055) (lf 116556688949288) (lf 12416508055) (lf 12416508055)) (node (lf 8120901705) (lf 8456585306) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 6124985639985762959368) (lf 3375389) (lf 3375389))) (node (node (lf 85232590831888008332066826) (lf 85767007469592) (lf 891802892481642532) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 94566456410156) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 1130493676355878932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 792708308187611144) (lf 3211601) (lf 3211601))) (node (node (lf 6778363941) (lf 116555346771992) (lf 7453376415266868084784) (lf 6778363941)) (node (lf 99135754527527676485877828) (lf 7822320312737077985344) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911023) (lf 138004682506350) (lf 16040911023) (lf 16040911023)) (node (lf 3473789) (lf 7674593209172499939340) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 105562176487448) (lf 828744804740546580) (lf 1106053)) (node (lf 22542605918217) (lf 85765799608348) (lf 909835988728627270) (lf 22542605918217)) (node (lf 50032947060803) (lf 954868682575216704) (lf 50032947060803) (lf 50032947060803)) (node (lf 13651140118577370775602) (lf 138001058676774) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 352267) (lf 94561892663303) (lf 792716004097916950) (lf 352267)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 126452293746764) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 1130534361105285182) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 116557561380948) (lf 12349341800) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 900814488306401324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6376087639) (lf 1103472077786349576) (lf 6376087639) (lf 6376087639)) (node (lf 3211569) (lf 8781325793804024987656) (lf 3211569) (lf 3211569))) (node (node (lf 103914654638221) (lf 954857684640038936) (lf 891813892429758502) (lf 103914654638221)) (node (lf 125907571875973) (lf 105561572507706) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 138001058545686) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 909801898499457032) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 136348502523928) (lf 909815095591780372) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 9150359765465805717532) (lf 1071975470918910040) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 105561572851776) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 138001058709546) (lf 2040053) (lf 2040053))) (node (node (lf 774698310208405636) (lf 109960491499578) (lf 909809595080851478) (lf 774698310208405636)) (node (lf 35737416605737) (lf 105559156588584) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 9150611997831264501844) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 1130534361642156102) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 7114276875) (lf 1071975469308297304) (lf 117108525670533)) (node (lf 12886466734) (lf 8486367059599694495788) (lf 12886466734) (lf 12886466734)) (node (lf 1859683) (lf 137997836861448) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 6125057697579801018376) (lf 3350935) (lf 3350935))) (node (node (lf 105563922071696) (lf 900825483422728216) (lf 8781587019075087368230) (lf 105563922071696)) (node (lf 98531217821735768159698950) (lf 8456339514) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930564976683) (lf 1130507970409906202) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342697) (lf 7010429357724455305228) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221601413) (lf 85769020735499) (lf 7969876226739257507860) (lf 13221601413)) (node (lf 59926672416805) (lf 85767678951452) (lf 7674755370644922777670) (lf 59926672416805)) (node (lf 6375989319) (lf 109959619199048) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 1103489672657010736) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433739) (lf 136348770959418) (lf 6493992588950267789338) (lf 1433739)) (node (lf 483379) (lf 6040420392) (lf 483379) (lf 483379)) (node (lf 48934106603545) (lf 1117019159478976598) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 16845176926) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 1117019160754192486) (lf 7674638258362913259556) (lf 48929945329673)) (node (lf 1597507) (lf 1035922479140929580) (lf 1597507) (lf 1597507)) (node (lf 13134550210374361710628) (lf 1103490769752735756) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424585) (lf 747672311242735624) (lf 3424585) (lf 3424585))) (node (node (lf 11476983971) (lf 109959619084312) (lf 7969903260431649685546) (lf 11476983971)) (node (lf 57730333745223) (lf 136347495645242) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429720636300764741676) (lf 138001461280830) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3408249) (lf 693631314737446924) (lf 3408249) (lf 3408249)))) (node (node (node (lf 22541666230281) (lf 9060319272) (lf 7674584207470803320854) (lf 22541666230281)) (node (lf 130304007577741) (lf 85770363420700) (lf 936859780147445834) (lf 130304007577741)) (node (lf 14027448521) (lf 1117009263874179148) (lf 14027448521) (lf 14027448521)) (node (lf 2056381) (lf 134704671424600) (lf 2056381) (lf 2056381))) (node (node (lf 14026940557) (lf 1026930675263766600) (lf 90170691665956) (lf 14026940557)) (node (lf 12013854871) (lf 7114244136) (lf 12013854871) (lf 12013854871)) (node (lf 136903762026697) (lf 1117018059967381604) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522845) (lf 7305577260705321746440) (lf 3522845) (lf 3522845))) (node (node (lf 85772310036618) (lf 1116978477548142616) (lf 7969930278730879074340) (lf 85772310036618)) (node (lf 42336097181763) (lf 1116987273641672748) (lf 42336097181763) (lf 42336097181763)) (node (lf 108203214782563847118798918) (lf 1130500273425743892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 101164197330952) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 125351037157400) (lf 8781541988576371720240) (lf 125355869642914)) (node (lf 119310502125765) (lf 900825485704495168) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906513073) (lf 1130500274499485732) (lf 15906513073) (lf 15906513073)) (node (lf 3383707) (lf 7453277316283856453644) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 9060319256) (lf 720660612706942996) (lf 1597573)) (node (lf 57727112241161) (lf 85767678656540) (lf 108864000032838) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 105560230510656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 1130512369261789222) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 900814492534374444) (lf 101165136936982) (lf 1400971)) (node (lf 11879702699) (lf 116553870164008) (lf 11879702699) (lf 11879702699)) (node (lf 1531270608053633044) (lf 116554273046612) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 1103500669115629636) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 116556688949259) (lf 107762877710404) (lf 14161207443)) (node (lf 1564735) (lf 94564040261676) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 1130496974085505032) (lf 8523604047) (lf 8523604047)) (node (lf 3391797) (lf 7231817306008113594376) (lf 3391797) (lf 3391797))) (node (node (lf 8117288054694580748428) (lf 94565113888792) (lf 101166210596902) (lf 8117288054694580748428)) (node (lf 1026930679425286276) (lf 1026930672914726970) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500754985) (lf 1103496267982045206) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 972852292611670024) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 85771235426332) (lf 7674584206371291693076) (lf 4630585349)) (node (lf 783720904639398026) (lf 85769020981276) (lf 7674737351848366751806) (lf 783720904639398026)) (node (lf 12249124497688531386436) (lf 109958276939848) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523817079) (lf 1103490771766001706) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 9060401210) (lf 8781587010278994346006) (lf 647185)) (node (lf 11215908654132681342992) (lf 1116998268757737512) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 116556689129556) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260685) (lf 138002266128458) (lf 3260685) (lf 3260685))) (node (node (lf 954848892909928580) (lf 8456454151) (lf 7010510435711887654948) (lf 954848892909928580)) (node (lf 21475369008) (lf 7822320301741961707564) (lf 21475369008) (lf 21475369008)) (node (lf 15504023779) (lf 666609718919331852) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 7010501413119470108680) (lf 3506497) (lf 3506497))) (node (node (lf 1335331) (lf 105559156588568) (lf 91266445197350) (lf 1335331)) (node (lf 927851487757353094) (lf 1035944469373550650) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261609034) (lf 1130517866014703642) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457387) (lf 7674512144379207122956) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7231862348606289805445) (lf 85770362912779) (lf 7969930269934786052116) (lf 7231862348606289805445)) (node (lf 11068532859376786292772) (lf 1116978477548535836) (lf 8781560015069509140550) (lf 11068532859376786292772)) (node (lf 14027448519) (lf 8486529204579442917448) (lf 14027448519) (lf 14027448519)) (node (lf 136905708437688) (lf 1130514568956166192) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695919) (lf 900825487650652224) (lf 972878684917268506) (lf 1695919)) (node (lf 20669939748) (lf 136347495530536) (lf 20669939748) (lf 20669939748)) (node (lf 66526426882121) (lf 136347898544214) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424537) (lf 5534653800828964536328) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 136348502524010) (lf 891813892295540772) (lf 1269787)) (node (lf 5570650179) (lf 954857684774584364) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260036) (lf 137998105296908) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195211) (lf 7305676339897124077576) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 125351037075480) (lf 972870984309342250) (lf 15235113123)) (node (lf 57729796874309) (lf 125352782102586) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 138002266587210) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 891800696545394700) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605864921497911300) (lf 9328869416) (lf 7674593214670058078230) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 1116978477548781596) (lf 111057654497354) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 126450683002956) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 16845832296) (lf 1941725) (lf 1941725))) (node (node (lf 11879587985) (lf 9328869452) (lf 891803996422455334) (lf 11879587985)) (node (lf 1107989974287270038) (lf 7114276904) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136354006204616) (lf 126452293779558) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260711) (lf 666607518621007880) (lf 3260711) (lf 3260711))) (node (node (lf 156132597514260) (lf 5100601368) (lf 972867686445547556) (lf 156132597514260)) (node (lf 55530505183301) (lf 1026915281496997932) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 1130514567077117972) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539285) (lf 7453367386077380771848) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 8456421400) (lf 936845486496284720) (lf 1368103)) (node (lf 119310502125705) (lf 105558888251456) (lf 119310502125705) (lf 119310502125705)) (node (lf 15973613744) (lf 1103492970386636836) (lf 15973613744) (lf 15973613744)) (node (lf 3539327) (lf 972878683977744396) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p35865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac6985393839e01540fa5389855a026c9c0806f018219dc339827f066e0ce417582f916860d54070937927124e4c71b8d971ca236d414b81a9012a111c04d8065269203ac9c88d26a72739449c98df8a687026c0c89342a727092c71b538b8fc61b4a9c4c2eb2716012c9c45391809602da9a2d3450d594e3e262814c8dd31f1c374538d8a0a37a29c5c2ad00de0bac5a18085271337e49c3ce510442349a5a1c67701e62d0a9c2c231155a17845535383952a2a642f08a92a703075c123537f86724dd29bed2e105754dbe06686c905971a8437e934e818303049b78e6c81830b2c06086770ce60ad413f82a91bde4d64740537b851a4dde033937190c60332988c09b01691b4636886f885974dc406082751cda4ddc69d80eb00c637bc1368e4f05160b2c9888337036e0ab40c88e311b0e086c9a7803b0df21a64356807b1d0205441768da8a6f3061c9af53779bde4dc402a92c0a6eb0aec9708204a6e71f8c37c537181824d9c9b7d3611bdd4db63f286e4a6cf19dc3398283050e027c15493688597030433b8673019e034c19b82cb26ce0a0c9b5c28726d30744123536781e637ba3a5c7e30e954d9637293638fca1b1a9b0c2a3068e0cda060c0c11d01218e43186cca6bf02740ba535d8c5a1884036806f0601030606093591bdd4d6e34c86ad00f54d661a28336a6af03c404240c181a6035c0fe8e4f01820a8c736824b1c1a09346b1805501660ab471882ed1b5201540fa802f266e4d5c0c88dee8dff1b5c3e386fea6af371408681a900ce19dc33a8d8703424b0469d81510076086c0759353829201ec5b8c6d30da31f8c35643e78fca1b42060cb711d020d0c73680c107ce07dc706821505d638c25b8c33701820f9c15682a31c6239b410a81f71c1907f604f81fc90c7081411ac6a30e01030654a8a8510ce07f47278233046a0f9c5b885cb0a7621844318865151e2a64060831f26220cdc06982ad054638c473682050dfa1a843649353019a039c0758d631a764d560258084a6a7199499d841b0d2a16fc9a6c7f90f771fac3dd53119d020d146f7469d8e02033435186cc83fb0aa412140c1818237140d4931083ef07dc00e81fc818337bc06080bb07ce2dc404e817502f206140bd8187003600bc6c38d63008202a435d869d0e2e4d340fc81ed1c194d462028b6aa69b37bc06380bb269a0cdc19c8347057639b29a5c09d2695031606380c5269f0714102534d81ae4d3476c5311a62236a29a6c1b1035a36a46e2934b823605e29a4c2bb268f033438a93458fc61b129a1c05301654cee22b845326673adc9728ec29da72a64547852315192dae035808a969312b409e4b4386aa0cda32ec6730c52186c02780510ac9100e94e865287cf0f9c33986290c3615842af84030bf210042138b4316923b0c20c8b3c880719cc2fc805d08063b6c314862107b63adc95b93330b190f9e33986290c42186c7698b6b267615842af865d1db601745a583e707da3b34201c4031a754d06038836307854cfe00f803303e94cf602884028d571fd435587e78fce19c299dc6730c52188430d855f0cba0e3c5c18b77115a2d6c21584191d852dae9888b6aa67303e40425337813a05e25b5d3331da618a43108da91db616345b584bb1db12dae5b5859f15194cd626f8b6ea53f18fc94f533385d63a02988c2ed1d012dc65b88b7f0a323b620edd3110e5107660ec81db0c694cc631b84f70cb94cbe0b2817ea65b18fc98a5307a60e1ca2995c2e126531f5c993c7eb0e3d1a9e3ec86a70e7a0cea992c6990eda11d2991c64d0c6e0c1c32f532188d617f298bc6710a624c5c3f446618c9a18dc18386608d531e74354873f06794c7e9658034a63b1aac39c531b8a5a4c663bb93178fd61e6298ac6670d251c86390833d0d4e1cf2989c7f526231fdc38e530f85c24b3633892cd0e414c3623585f88ef31f6c3bc47878f0e1fdc37746e18d521b82985c7f70f0d4c263c393078fee1f52982c68106a54c0e07f82d2a60318dc32e47818fee1e0297fc6f325fb1f6c39052fb85a20b240704549805e00c42a452f983be0aac12052f786361a1211fc2a9047d4bd61538240a5e714b4978c7d90fb61e6a977c6390abe19fc25752ed88fe1262975c01b00620e72135c1d104d608fa974c06b25cf03ec04252e58142118c1b5842ca5b74b6c7cc83d31f154b6e96d8f9d07ae3e22971c2bd25c31be43f18714a5bf0c6434252dd81aa06e296dc3e707a23e3a96cc071077d4b5e03580f9010d4b563a892d38f8e1b5a968c0d901ba00d2967c6710f4a4b363ed87eca597074c0ea8634a59301c423183bea58f01c432e864b078d4b1608c8492a03b419480e84bd20b5198e3258662a58703e40dc52c181f24afe0358084a57b03e40358405010d4aee03580fb01114ae669785051a6d109e0508365084d4ade22f807107ea0d8c1e0440380d603f42018086884f117421352b58ce20cec3f487eb0e754ace2798656a56319ac20c85cd0a1219c43c392af8fee1f9a956c2ab04854aae32a855525531f5c3d1c7eb0f454a9e33585d5254b097c951c6710e261f343f745118cd6149428884550d1d4a8633584190a1d4a7e32a8691253b1f5494dc7f70fe94a6632184e30cad4a5e247849100694a5632b92938c120b7a948c66b0a2e1214284528f89b211bc1f7c3a907dd) (ReplayFast.packedGroup 6 0xb8409382df03c6289433b86750c3619cc3158d8926f2350c4c4812f15d612c43c2834d1b2a0a1c12a8a948f0b133c5548aff1626199455e83250f0a2bdaa2dd36126cd4ace6cb8b1315520b5c332871d0fee1ca41898325157a1c9c3a187e1060e2c444c4863f256528966d5934b1b1628949dc8d6a944b262433b86750c3618ac093812f025605445758a251a2a12d40d38051110e26249ab81511a29365e6cb9459a69636d23c2c647090a148c26486930f0a1e7c3fe47778fd61dda546c7eb0e562a32a2bc2d705c12a3655486651519515631686210609514e1a18db4a63b0cec98e8728a8a308f41658708a89f191c28d8692a89b0b5c16f544b9d12115474b5449813a0914a23c02f266d51161f2803f00fd510e115834d26f235246a8824f1bed510628c8dc0831702740c553d1813a00e401d8d551af6062e08a818b02ed4d0e0799342a70705446b593791a812a3616b831290c31fdc3fa932c818b0ad4314862110c203045a180c5270521966d885bb1b79031615a88611686031470b821d1cfd218606282b5151a218470b8215043637e4693804f10c94ae695c8d0e90c307f4310862d05620314546830126964e5c9db8677056a0cdc1aa833926ba2a645428a8f10ce2184a2085f101c215a407181b527a2285429281651b815106223846508c2149c9a480ef1d8e3aec2828dbe8a4f05a42938dc0951b0ac419b80c526ba07f417c8a8d0be2084c2238461005e4cdc9cb939d05f20cdc19c8d9700ca38dc73a828b01de4e92546c677056a0d5454682b5271217b407c80e100322192546ca8f15322a342918e7aa877118407053b785160a34707538f80ca392472093b703624e3aa1bc35d0029505622b84532829507e1108df0818b0ad4062941b05624d641758dc8a773045499b537d839e07d2971cd6b1b5605f46a340c5818a50dc1589359056a507c432c06b0ce6021407e8600818b0314a1b82b126b207f4a02886500364cdc9cb92e290cb07f44329337272e50dc1589359280a0314971cdcb28764b8a9bdd3b90be14b8e158828d00ce07149bd84470be215a497193ca90cb00c4014802f286e0ac49ac9405018a0a340ff806703fa0cdc19c81f528462a3c54a88652692111c20d85f1085a15a49f28e42818b50dc1589359051a07f433b86750176372c19b82ed06724ffc04e933702ea00bc011801b022a069c0fa935728464df4062543f885a50f622e85fca81f0b5ca07543b8436087469c53ffa7fe362aa1cc59525ca4f92a1bc2b527f950860a4810d0212359a6a4d4211a923532a1ac673264150ce72192e51c8150c6033829126dd50be04f82a9048e06fc9bd542d838a15d4106542b8fa61bf2a14cd911ae6347ca13c1510291509607580e71a0d4e0e2c69382a847085410d8d18a84309541268df2a83f19dc33a801b0096013c026933726ce351c0d18dc71ad636ac0be8255042a2852358c7d30d61507669792e51a594fee033821b27f5506e5a18dc926b20d14a0cc0d30379505e22a8459282b38849728e1ea8270194066939f029950462628e2aa81f0b7c0ed8312a81b1fdc394540b820206f2a04c0eb01ce4e549cc8d06a80f0284214540581d63452a01c2df26521952a00c09b016d4ffe0d48daaa75f1c1c9d782bca7fb19cc2fd4d498496352296bc04d25ad4fee01d807aa7f318b4310935906014fde71085751d554fd63f286baa68f4d1c15e53f39b5e36f42ba92e51b754abe30b8671255e1f3a9f8c6ab0d254fbe355932ca7db03dc02a80b2810f026404380671c924fae0d686a18d420332043c06d01c603bc07580e71c8a347c0438d4c8d431b2435086fd04154fa63f28706810f012c1fe8086a7cf019c9e553e59c4234bc9e580eb25c54f8e36287e30d714f8602b80b6a7bf026c02580b2a79319dc33a804b009a06929ccc45d27911a9622a84591d551a8e3aa80cd0d4a1b3a34cc6f90e021a6435186ad0ea64e629eec6a127b71b2406653d9819a1b1436486990d421ab43a79399a73201fa9ebc0cd07621b249eac7d30e9d4f469a5833706720b0438a86990d8a1be4066820b27a14f4e03380691c3d4f460b48daea79f06fc12353cd85da39ea9e5c1c5040d4f2604d8428a78f0d7426283b6a78b00bc12353c38552091a9e0d3791b9d4efe22a8459277b397c9728e5a9aa74b947594b4396864d9c0fe82eb1aa638da9ddc6d502914ede083810d266e36c26a9c2eb1aa6374a9d9cdbb25ca36f26a9ce5101822d0c1759367055a0cdc17c93b31aa54ed603d800302914ece6cb824d052e025c03793b303520194073824d06720a5c04b93b5276e03849dcc44727494ede33981010bf94ed605088ab0b7639ca9d9c33900de36d499b935f003600bc0bd81b5010a07d46fc80e700864e1c9d8c0a905761aec9d7c7e50e2d39461758e50a75b013404253ab814211740704b4385d62d0a9d4d39301994e9e0378084a73f1b543e986c8a7271b2c9698148a7134ea46934b43855a2d0c9c481cf00aa026c9c0806f018219dc19b80e106720d5417c9379272609249cb8213273e3944223806f0c5218842c5845f077a02246cb8065274d4ea61138e7ea74f0a449ca93a5819a1b349d1c2bf27431a8c38d539f9b2e06a46da539da73637040d88d88a73706a40d68da2a733001c1d85397812a025c6d8539581de)) (q (ReplayFast.packedGroup 6 0x52562dd8ebc831700e401d8d4b031635c2a49c29d1c9d52462b48212a6a7018c9da87950e020814007800526a54ed603186b50db24ed299dc45b2675523e4548e4c9b8f372c4548dc6a91b087c74a548b88523a22a44c0cd0d8a1f8c38a82c0a90f0ce412482d2a6c7005406693630d351c3636682370f2a1c32a42cdf71c6a4da604f9368a9070a942f85481a9023712454c1d1115152061868e4ea7c706ac04a93e2a8cb01b4a2dc113029d1d263e98748a8870744141540f853e383aa02c06d029d1d5639b875484cf026c1338242a7c70cbc0b687350f2a1baa9c3d46127074ca4a265381a7c603329bec05504da4d960e881f4a63b1b1c0664d79861a03349b2816c9adf0d341844d6b9c6a0c3472a4a25813e51ca4bac831067d22a604f8265048922260b28a00906701649be47f582a235e23c4c6b10d791e1618682368e57121428b850a8e3f03fc38f472985460cda38fd337004600bc9a5809d0c5a18849b0871f0609079604b8236817b022c0f29447017a4d2c04e86770c5a1884339933726f2008ca2d830528e60a0c07f871f85421a7e0708213091717b431486210ce6122a0bac09d0cee19d415082d301ea05d4246d337022a069a0f2c48d03ca37e4045934b03ca12346c680bd013a05d40c28d6f02a2022ca248df3133e510c512448d81161234a2381f48d270adc19f448d813a006c0bc448b8b16117c2fc41e5811602743c281e303ca02f499b9379005e14440f48b8483cb079405e4251864a0cea0f2c78503d2022c04e81e326f24cdc01785110f0a089412894610faa1fdc3fa87d70fd61e24395863f007a018c3328b7511522c940f282d706260c5c196832b0472122c03b899e84a31e140f1808b269602740398665017a4cdc9bc802f091a07a42888b85164a2e0c12883071671144633b8673050e0a1414f8246891b18b431082ff26c24e1a128c32504a1122e38487070fa61f9434f86c7019a1444245848d0029094616b940f0626088498e40bd8d261ca4183806300e6022c9a5809d0f0a18b43108665266e041c08a8d67142226c44198a0f05ae22246b5871f02921b5c12887c7017a50143858dcf068651741828dc7054207940f493810472372a38fc1b1035e4cb418987f90da71fac395425180760b5c03186d30dae1f8c3e386ad0e1601f42d494610fae1fac3f4871f0e5619c416f8313062e09440f2832b04712226045934b1b151ca6349808b2696027433b867506aa4ee40ba945d034e028c39493831b151ca6316862101164d2c17f87850c360c7c3328a1113620b5c18987290fee1f54444865f141d2226a3082251bf11a4e04587851ace25d44e1869306760884512469393622844332873b0e821fac3a1872b0ffe0c4c30488890d25359e9a5809d1b1605446b5811502f1022e6d5808b1ace5194687946f80d6013499c5465a8de36cca328784a8ff0b5c995546f8116359ca3792e780d60134973546f9a1e51fca29947f0c5a1884a3782ff069a36aaa37d47f0116359c08987850cee19d4316862129020bf46d7834d042e36b402c81390346026c07a946ea9030bbc6da547f9b5651f607f81bca8f71dcc39b86c2a8f301c422f8363077d51de38687950d8151d601c803d1a8a50866d68a6581ea09d41694a0da6c236ca418c7d90e79022e4188db5061228340458d0e941b28344188785144a05446c482ef1b5e087c6e14a258cca28444d889c3064a503a506c8310f0a36d4184808b1a1e085c6d782eb05de36dc6c4815112eb28444d883251385022e09386750c3618ac0358a0d12ea12c425a84f700a2022a506c06b0cee19d40d293c926ad20c65068d0f1b6a049c3c28831025628946d681ed14ca36cc1118dc294cb01ac33b8675069a03ec0d080850cba29e2512ca0d1a1e36d45128a64906328346878665136220c46d794211b5a503c18f8a64a84301ac3c281ed042a28246d9865d25cd20c641989b1106a20c45088a0d1a1e36d4093878505de0bac6c48db7035e508419586d70f8e1c2c5328dad03ca07a411c8db128e7075c153824694cb19dc53292c125d20d4a506cdb5060e049c3c29473142226c44198a0f28ea1fac3eb94610b3e089c112821f141a36cc6d68daf041e0b3453281f4a8eb0b5c03187850cca1c7c39582df06260c5c0f281e9042e0cac19682391b5e1c2417787d31b121b54a10547382a236246d582ef069a36bc10d8db294cb049c33b86750c3618ac02e8055096a06944bac975025604bc532497593de04c44ba54719b461a346d4546f84ea02daa36c65528d719c43eb87eb0fd14d16066934500f951a600d804b034e05daa33c51719dd51961138dc2a8c74bc429754618c7e1952a2fd361266e4de4017801b26ce07d2a2ec09d02f205d433b8675005e006c08a81f504ea069a546c7eb0f1128961a28daa91132844501852313f5221e2ef85fa8f0b2aa43c28abd16260c9419e8a8d0e751e16512945d0f0a36dc1a28db48f0b51743c28a2515fe2c4c44388890cca05e40ba801b022a06d44c480850a32517c297815502a63422a2fc5190f321e743f5879f0f121ff428586070d2551763c2814315fe2c4c3168621063e0bfc1838989162218fc28c84f3288314bc97886568fb31f6c3ec52b38d9a03326a1cdb7269636623c2caff16261e149a594408f0b2aa416b92b31b2e) (q (ReplayFast.packedGroup 6 0x36422480ed0042025403181ab0e36392414a823b819a1b1436387e30fca1db43838475083210bc219823b1d46357c12493e08e37018ca3982471c56074414c95231c0d05ae38d816b01be035c28281ad012a10a474d553f81d603946a84e9b85560abc152828900c6390c72f8e2101d6071410d85ef1d7e522c75592b71d3600fc1f2807f0d5a1f8c37c8204a91703ac22b856f29b51c6e0b582b101be035c282948b02d60abc152828901be035c28281ad012a1c6c214953eaa4354840665543879e4f62a9fc0631d76397c71080ed089a53be0e2943784364dc238dc16b055614140d6943682d714140d6809500c605aca7784610be217d42b49491280e3a247218e5f1d7e0cdc075828b044e0ce416087190e361f4c3ca86fd0d9a4f2c0668e2108ae525c75554efa9de501c0b585051d1254d4a9cd3611bbd54d63398600aa5f4bec1a1935ca9df00840b5850508ce119475595390a3253baa71d3611cbd05ae282802102d611ac23085f10bea15a4a4894e3280e21ae23085f52922397caa08ebf044e54bc43580e0aa5f397c33b86732a85538e28281ad012a50cca8a95111c9a115c072828f29b5524604f8247004a54d20b5d52702d60a54a978505035a008404a80632a123aec08680ed089a033436386c90fca1f4c37287070e9e1bf40b6953f1d76113406c80dd01aa119c75583d52922538c11b552f8a0a008433b867300da54bc23085f52a6a501c7218e5f2a820384aa1c09b1ab60a0c126889aaa8304046ef55358cee19cc04f8243048e03840e89534aa5f00840b582952a4e14140d6809500c63aec076844d019a1b243e9874f0dfa54bca9fc5f10ad254c475594971c423afca9ec21f279554c6226806307aa145c1da552f812a141475d80ed035a018c22680cd0d921f4c3a786c70fca1c1c372806d01b203542338eab07aa524411b94e302da041c0a7549180c606fc00981c50762524471054e382f6092405c8d5b014e14645db416b8a0a06b404a816b2a6650dea97943282d73aec721844d013e51cc1239525037e0744a98402182d205aca71802101b60ac4a1b8e90804300847488de926b239ea010c30d286e39240128021048d54b601380e0a9c7549ca7185051d120ac46ef93591ce5538e282830d2a5a0094010802701b6037412394e2aa6f3b1c04a84492a6e3924149936eaa6f3b1c224809502be19dc33a942f1cce099c9b08d5f034610cc50e5437812a19dc339830d1c92027ca3982ab048654cc1238e2b1d7a06fc0e882991c0e085c01e94371d8e1184a9b543780c603b4224869d019a15a436385f10fca119c34d94371d6554eea038e88aa733a241768e72aa5b14140b480950cee19cc186952d29fe027ca3982ab0486091c0df81d12a663aaca98845f2a6f03842fa953581ee0a1aa99c09f0556091c0198465085954c60318eab1d763884700846701da113414c82170be215a434e552d861a14140b483a72a5a54be22b8505012a549ca92c0631c863aec04f9473055603b4a92552d88c254aca038e42aa5711843148621013e51cc15595298b2217c2a93c0a108ca10a2a92c24707aa38840e882991c02548e0668217007a548636486b100fd547e5ec851b178d5476a4b8e5b0bea3abaa8dced9098a36a2a8ccd5f27323b1aa8bcd6327323b32a64ce911d16355428294c8aa2b39246a68e450a0a4e647215513898a2f1aa88ce350bea3912a86cda92a1a3a5aa87cd9b1c823a1ca86c10d061a05ca20ac4151759542e5128e368d131a34a4a45078d9e03320e5c30d0cca16ec28394dd17d208ec11e84210d12072aa84cda30a0a3672a83d507052a0a5c74394971d2d541e5128e391c82525ca49550587920efaa81d43308aa393aa7ed49329f954067438e9125ca141474454ffa866141472454fd9c720a5c74b54fb81820a5c6e554e5885a53941b28e84a9f30bac6e95471a72e53e45ec8173021a51c2a7cd481061a3644724868d098a14a2a7bc68d066553d625684faa9e712b4281548782a2052a197c063019a1b2c3e387330d921f4c3a786c70fca1c1c1e78359076215a410981bf046e521c19754f19b4636146af810d02fa05b2a77cbd9179e14142628d9ca9db02f4a75c8651b8953a62dd8424a9cf1a342828a76a9270a54a4954e58d921f4c3a783570066018c1e794910761538e2168e42a9c30bac73d41cd8d621dc20e5c1cd0396537e2ea92aea9bb0a541868011002605cc20e823ca9b7089c1ed93d8a9b3501c75553d980c64f62a6bc0cd29ab1b2ca69c7c70e660ccaa68c24b1651533e9728ebca99b1314a0946a58d4a3adc2288ec2a9971b1406654c9a7323a22a63d499051e38e2a62d3971b62071434e53b388a6115c9d954c388a6115c74494c1a5ca3a1aa5fd4bf05360a7470c54bf9c620a6474b4d539aa63af2a58c6ad296152f62c683c4a96f16ec5ea823919de108c212830f0d0e52daa5dc68d061a0ccaa5cc5bb17a91a7634e8206a96f17541af8361255d37e671b88a91bf152d62dd8e38a5c34b8416054b3859a07f2a58c3c1079201fa3e8c7eb0fa2185aa57c31f060952b60e2830d049208daa55c21b2953087c73554a780b204e2a52c063042e00f403d54a3859a0d4aa50c30d065d527e3588718a93b393c4548e0ca84350846d9549b812e372aa4cc29505163952a4bc5870be1) (ReplayFast.packedGroup 6 0xa84aa7932125ca5534739c0a100c639caa69c0a12a294c8674582eb1ce939ce1ea851729612f960d68095061a2f94150954717ca0a8414a933b00c6033499086cb0d1a534a5f2d2e529ee039407695170d1a39cc31486210b162f92a7bc29529ee5544a9b5515a8a23a6a990c67326420284aa98ecca9ef4cec03180cd0d961f1c39994f72a9e4cec03180cd0d961f1c39986c90fa61d3c9728eb71d9a550c19946cd82c2552436654d58ad638ba366c1612a2a1b3407580e501da5324aa08e71aa9e4d846f146cda7ba0084a8a8e97052e058497280a1267606b404a8063019a1b243e986fd0d9a39c4a6a95392aa7117421454d5a67602540d68e97052e018c06686c90fa61d3ca6a85752a61535670c941ba836385a738ce971c3e52ec72d46cd80424cec04a81ad27ba545474b829700c6033436487d30dfa1d3c0b092e52a9e554c7388095035a0a5c03180cd0d9a5352738d2e52a863a1c19b83431ce1554ea9c8eae8d9b1b34aa6ce8726c2376aa6ace192a9a0cda366c6cd0f2a1f2414b94d4aa9f0284aa75539852e018ca168e24aa2b00840b093dd035a025418695392a29554622e9406aa731a34a9c5515aa2a03940769516aa2b0a5497280a12676018c06686c50d921b2c3f187d30f8e1ab43a787332aa254541b2842aaaa34b9475b80a126760cccaa18ecd2a9f1174081952daa5a10b2aa1c06307aa028429194b1875e51461ab842aa7bb0084a5893dd144a38e45a193611b954f7601094b11d2e0584050933b035a02549ee945101be0a24154829f085a540470c8e5506ca15d4075821b2a863a12a28d3dd28a20582aa6c3431c2d514605094509d2f030474b53dda96205849728021267606b404a80631c9e383c71c829b2a9a535c9ee954aaa9b0584aa4c0a12a91552e36a938f1b220bb471b54b182c20284a58954981be10a2aa3c0eb01da5506a9f93991cc154e628b8bceaa6f19cc2fe551580c638c475b8e6d1d4e086c01f83cf00fd52c60b0802129ae52c4512933b012a06b40319493019a1b343ca87c91c9e1a342f58e738ad201bc0508e730425535e05080e301d603940769515048e0094070845d1cc2099c6ae54b18042058405094b128a2535aa7fc0390159535e3468021267602540d6831f297e018c06686cd0f2a1f24a7f8e0f29ab15d42f554b18142393ca28c2471ce700cc21541618a0a008499d81ad012a3b0c0b08e731c86514474482ad0546538ca9b54518a0a39cc721816105120084761933b035a0254031830d0d1a51441508e5f01d6535aa28c0210a0a3b0c3468e731c860c340b08289267606b404a80631c420714a2880cd00c60ccc39887d3136a1bf403b8204a8a31a3418681ad29a939ce010933b012a06b40b0828900c6141414f8e5f01d6035ca398e211d860aa4744868d10c615b475f4863819a1b343ca87c90bd5058673980210a0a3b0c99d81ad012a018c0b08e43052e218ca9c8e8929c6033436486cb0fa61f1c37e873328a252c2a71c0eb29c6377aa9cce43061a1a3446e88d92a820382431c0210a0a3b0c0b08e43052e39cc99d81ad012a018c43180cd01d6377c72f93611d120c34346845f1d56122c75f856b17c9218e01085051d86058472182970d921f4c37e939b1d120cdc4318e2128a354e45a1539b8d961f1c39994511d85058601085051d864cec0d680952a8e05849cd554781d6039472f82671ab554de7108e5f2977086ca1854b1852e3884a288e8910c60cdaa28c297035a52ea9cdc063013e51cc1238e21004a00cc0df81d1053638040668217007a1b1434e87e30ad252c49fb4e73804205aa431c063269e086c73983431cbd05ae33985f882c3036401085051d864cec0d6809500c651cc1238e21037e074414d8e01019a085c4314021aa4e05ac010809500c63af40b0939b05120a9415782b10556399c7158e911c9203ac0e2821b035654dc759954708365142aa3c063019a1a7436285690fc64adc3568ea3288a3b5aa9bc4510d3a15bc76b539b82c211840b58ebd004202542fa8e6729223b5c1138e492a6e4e6c0368de9020221bc07055378516089c07585f10ad2018c0b38eb3292e38ac0e293cb0d3a1bf420d87d30e1208f20b3c0eb08a2536a0b0c16b1d7a02540318ec701da11240b08289054a0abc15882ab1cce38ac7488e49043606ac9b7416182d63af4763844901da018c0b381611c9254dc06381ab27363a446f4833726c20be419c8e671c564b8610d92e0aa6f17c42b4816b1d7a1124076809500c654f4748953704763acca4b8e2b1dae0a4c0e29545843e1a7211dc44900c60d7411d553d8be215a422480ed012a018c14a80cd0d8e1b243f287d30dca1c1c3a786fd29ba3a6c75994971c5654f476b4e9b80c608ee1ea83b082c305ac76380ed0042025403186770ce6027ca398243048e38ac124802503a2038470382cf042e399c143828d268e02bc0b08a1682cf05ac75e8ec701b203542338eb306ba0f5474d8e9102ce392411d93cda79a4e6a970d2e1269d08ee19b83d502d63af40768021012a018c11d828b1cce0d0c73d423b889208eaa9bcebd089203b404a80630e9e1f4c36480cd0516548e73393e1a6c237a20b3cec701da02540319473048e38ac0df81d11c0e085c01e807f0d5a1f8c34b801502ce058ca9b4e9b82d6119c75983d501aa)))) (q (q (ReplayFast.packedGroup 6 0x90ca9cc2cf01c154de01080950d8e1f94372816f1b9205eca6fc0ff0371523e00981ab012a018c14c80cd0d3a1b1c10f82170fca3afc70586e50e0e5374a474e998e36008404a80630cca036406f84471d323a4474381ad25ca119c74494bf1d2e033436286c70fc61f9435c86e50e0e1d7ca9280070022004c1af836102e654dc71c830f0b7633bc11c84230d0e537aa9bc26704863554124843301595496a74841f1c7210cc1338d54aa33018c003948d00fd545e3468ebcaa2b53dc346846f191953de75e8e49083e099c2198d5e9d331c6c03180211d3205ae235816aa95b1a342945471869a06da9fbc0211d66387c75b868d17b20c3472088a91bfa085c5814e998356111c06f80d9012a11942338eab1c3e0a6406686c50d8e1f8c3f286b90dca1c1c3af8e99083e001ca6e8e4104ce090c6ac824901593a6614c80d501b2025421784331d32356413380571c8252b405b471b8042025403186290c420e9c22583d50e363874a5f859527ee3a4470c8e97035a15d40668ceb0d921f4c3a7851b29ed4fde1d3871b1c3a52fc1ea844b004202540af80630356033436386c90d961f943e987c70dca1d3c3c994f72a2a03fc9fb80a1085a009c01880e1053e053ca3853f78d921f4c3a786c70fca1d7c31083a70c5216542258021012a545c74d951927ee15d420f94e90866548e70782671a95546636487d30e9e112c0108621074e18a42ca95171d3638c42b78edaaa2f0d741d58ebd1d861a346755515874e387436487d30e9e37bca03844b2a2a3a6c2ba8dc8aa2b0d746ef54f7874e0ebc1da835706ba50d49fb8ec28e370f5422583a70042025403186290c421c6c7488e19035a53dc74b94bf0b2a15d40668ceb0d921f4c3a7851b076953de2258021012a018c2328e8906ba53dc11d856f1d2953de3a6874f0fca1f4c3af86c9083e03342198293296335541338e388e370f5422583a708d6025403181ab29ee52fc23480cd29621c6c06e80d9029e3636018842a8e3702540d58063019a1b2c3e387930d8e1f9437280df01b200840af94712a361c6c4548247098a36340df8e071b1d52c636487d30e9e03641ea844b00c652c2a7bd4f701aa18b431081bd069a0bf2a80c0630d8e1b243f287d30dca1d3c0b083aea9ef06ac225809500c653dc06682991b9153de23280dd07aa112c01080630d8e1b243f287d30dca1d3c0b083af1d3653dc6d3cda70ade38ac2628d8e9b4f3b5c2628da6a9ef053c0d580df01b202540178107048e05cca6bc30d1b9505860d58021012a00441ae8173061a0582a64c0cd273e052aa55c6290c420a24a94549d86ae0d74a1a8ebaa7ff057c9ff82f91bad514607a93d89ce30a8c7385435814210b2a18d35d01c150b6148829b1c254f865d98bb727bb17845d853d980de0a8407053cd9aba099c72253219c9e099c6b14e1d8c52188470e4ea3855e525a739c0630ad252ac34e4e2980c617c42fa85692a8a3b2a70ec2a52a512d2604f86c70fca1a6c36287e30d5a02540318247003a00bc0df81d11be200f4110801500fe042c1ec83cf1ae238a45a48e1c9c0f018c2ba82170d392f9636487d30dfa393c04f94731c620c7ca5f8063293a085c0e0820491a323447558e41089254ac75748d1874e11442258e432a563aea15dc28f0532384a0b1c673055652443004161874e390ca959524804300840b0816325ca3acc15d8be50d9a3a449e685279db2149c14b8459012a018c0e293e10aea234434e46cd97ca02540d5830d0d992f9607280ed2a311b3605086cd286a554c76346cda5ca3b647598459052e018c06686c90fa61d3c37e86cd00de1b2c3e387330d8e1f9438382a12a9e3b1c5f28e9b0ad2084c0df823d0bc20cca5f2c0a128a11b3676c82971d66018ca168e2a857700840b08ed902c64b9475984590142025472494731c560a6c2ba86cd03963a440d582ba8d9b0584724816301d6535c14f8e6685770284a398e2b0d9a4b9475982bb27b2234610d8e668d9b4b9475983cf07aa3a8c2138ec685774b9475980a1053e1c6caa783d51d8d058e01081611db218a43108ebd02c6038c07580e501da37a47338d5f1d8e4d8404d8e9104ce39242dd830d11a20aec15080e108be3acc2c58ed70ad62f8215dced91c560aec2b68ed6857718a4310858d17c1099e14f826682c700840b08ed91d7a11540b18e91039639242dd82bb0a4f538471542bb8042058476c81cb1c9202540af93e11cce086c58994310a4e2aa20e5c063013e51cc15481fd1c56091c19b8249053606fc0e883391c0e085c10286f90fc61c5415d952282c700840b08ed908aa025403181ab053a033436387e50dca1c1c3af8163144a072c72441638042058476c8455012a06ac031829d019a1b1c3f287071c56058c72485bb061a071411e416382c238ac0108ed908aa02540d58063053a03340b18e670436027c14e8417819a1b243e986fd268e092412281bf0409058e04f86c70fca1a6c36287e30d72058404a8063053e099c12182471abe09240df803929fe02a420b816300290586010816127ba1b345f28e7301ca03b4a6482ad1ce22d0a739d3dd004205843668be51d2e0a5c050933b035a025403180cd0d921f4c3a793211686540473995531d154c86010933b012a06b49ee81610d9a2f9474b829700c6033436487d30e9e) (ReplayFast.packedGroup 6 0x52e475e46879d463aca187c09500c6149c00882a102c2541c06686c70fca1d7c51280210cca1a1c6cc8e391d2e3a1c972830f1d111a1e29380110542289403780211d463a1c720830d1bb623241df41618a4e00445128021012a018c0b0868729fa033436387e50ebe39bc71c8e97086254ea737c6c70fca1d7c366c011144a008404a8ed91c921b342188ebc8d0f00441508a251d220084724953d061a1a1c75e41618a4e00441508a2500de008404a806302c253f406686c70fca1d7c6cc8e391d2e10c474480a129c93666293801105422894037802102be366407f80e11192251434694809b33004451280211bde1a34a6b8bd882c3149c00882a100de00840b08dd701fe038404d80a11aaa3a2447fc43311fd058600882a10a4e17c42b48a2500de008404a80631b3203fc07080a1119225140b0832b01993666010809500c64f3c6e580cd061a0584343c8c90851149e0088d9926c253e2218c35d29d1108e00882eb2a150d862938e4886bf33bc28d8cc6861f16eca928bd519de108c1af8361061e1a1c21892ae9b3305ac0088a2500420254031866508ca119c71b8d991d0e39047598eab1c8f0c3414a8bd517b203342db85bd0d161b1c3f286e5291e05ca71bc1ab035a3a426ccc09500c6391c0668d991c6e0a547374e37802228946cc8e369c8f36640088a251cf611941ea8e371cde0084a80830d0a362f626ccc46501aa00441508a2500de008404a80631cea03342f6821305de073c7239471052a366474a940f1bf551c67268d911be6503e262822515e14f3e6eb82951b9539d600883d505de39d474dc34d037939d66eb8de91b161314a804e479d220a5472441618d921f4c3a786c70fca1b9411d8e9b02c23a226e9c5f51ce9072e0e58e488023004449ac2a3066e0d0c9b08dd28d1306b46f4457385264d3a008c021002215cc74581030d12111c2fa944b126a5302344c5731d2200442b98e8b02063864010809500c619940d686890bea52fc74b80cd0d8e1f94383875f126a3a1c03892e51d1238a4070829f1c720714a5b4e29813e52d449c49359d2e38643148621074e15d42ca8931126a339c5e980e1053e38e4163823116e51a2600885731d16386404a806308ba117c2308e891d0e52fc74b835d0aea033436487d30e9e0ec41ed8e948ae7004401086890ae5380e22394070d491a26223868926763b6422c8455299e5512344c4471c3a4b942fa8ec708a63aea2b9c1ab0022008404a8e031c5215cc7158e251c621a340818bd912822514070830d281d15ce0d5809500c600447018e29297e033436587c70f2600842b983a725ca4f3c723830d17aa1a245ec4e4780e2391c6fccec71c92040c6fc4e4780e202540d58e29004218a4310868d295a2514a3880e1053e391472383c92979391e010862118ba0fec723930109b633c2a38c10301fe378a9e7c1ab012a018c06686c70fca1d7c38386e500423b345f2933302060c340e294dd083e23240b88237014e05ec12480b91ac515cea5f80210c5218842ca95450ae615d44988bd319d60c3434695431c9115ce36387e50e0e1b940d58021012a199476c8be5061a07145ea8bd902e608dc5e9868b0222043c2e78573255d38a670e82a500e217d4aa08e251c8a0a640e28e289c0706ac0088021012a018c06c80df28e252fc06686c50fc61ae435693cf27ee117c7638e251d9a1a345ec830d1c8a4f344548247048600e4701801d005e0924a5280a9025605ec09c8d80a79f00843148621074e16549e78e2b1c621a34a6a8ceaa79f06ac04a8063019a1b243e986fd01be036401095170aea2f4c675830d0d1a39249e7820caa2f06ac04a8063019a1b1c3f286e50042199476c8ecd17ca11749cd830d2a2b2f54a82cbd902e616dca7bc5bd0d16523e088810f255d51c60d58011012a018c232846108ce3aec7128eaf06ba0a6406686c90fa61d3c74c83b107b63b2a74cc56f1d953a063f2875e9bf3027c14f80e08e370c34464401180420254031871b1d32371c0088e911c323a1c0d6807125ca3a246fc94bf1d2e033436286c70fc61f94356875f2a4a0d5ca8295189bf30a942f895410ad23a5471c83eb0526382a6e3c44d0892354a008ce990e360084a4794bf2a8a01c40088e2b1c621a345ec8945061a383c6e4829f077f03fc0704011a5ca02540d58063019a1b1c3f2875f004200441df8dc7061a2f6474081ab012a008436387e50dca0c340b9810700e2053ca864dc78d8e1f943af8021012a54545f243bf879201c41ab83be80234b9436387e50ebe1b940d58021012a00446e3830d17b205c40bd8df91d0353a4a8b4df99bde51c47404dc7a5ca01c436387e50ebe008404a8be529ee1a3462e852b2a8650cc723841f07ee10bc71e40118d8e1f9437286c50fc61ab40d58021012a018c003801100fe05cc0b78217061a05ec6fc8dc728e303fca3855459d663adc3468bd912820c347209543853e5502a47c0211c3a0a942f8807125ca15a4aa0948f2a8638ac707830d2a3d550e0d58021012a018c14c80cd0d8e1f943af8e0b07d63afc726841f08660c346b088c901ea0382705c063019a1b143f1876d08ea54dc10f82171d7e39fc70584331ac237b41a68a64aa6f018c06686c50fc61ab403f80050d39523e0d5809500c60044a478e0f2a6e0a540665541813e)) (q (ReplayFast.packedGroup 6 0x38d41559490810f004401084c302221a2c0608b430b7a021c46281cb80c601cc314862115462c0c57f85e1046216eca1c8afc810f0044088868b168616f406084c3061e008404a815f00c618a431086cd0396339c707821b16062bfc2f08afd0b2a0e9c043943283970444008868b168616f4060809500c612fc06681ad039512fe08880df066e0ce418784c30d9a117c008868b168616f436487d32a9616e425f8e1e8b73018c10d85b88d9b391415486cc8d1704442618011004201cc33b82b1066e54d4230868b00de0bac1aa938910fe0404070468b82220ac4261868b0516356419b8339012a018c7178e2b044e06b4a444d5989861a2c145811116930ac419b83391147018c970468b82220ac4261830f0022018c36684612a4e339c72688a3292e0be472083db0d15228e2618011061e044415886cd08c2339c72682270be215a4a938e43012a057c03186290c42383c2c893b7010f1a84043939c8d9b0cdc19c80631c8a027ca3981fd048e389412481bf04360a349ba41118d9a0c3c71b809500c6130c0088111144a531c06686c70fca1c1c37282af11462d2474584610be23a8c2b48e8729b63a525a4c2af00de00440108095061a23240b9800f046e0934a9a84612a4e17c4070886b0ad203dc6b08ea302ce3562451c2af144a391423085f11d4615a472094db1c99044608886cd80224ff225fc0df08ba2d241ae8e20822338dc2618011012a018c25f81112932033436287e30d5a1b344518e871c32086c0e28e73256e3a14a228e949147025403180cd0d8e1f9438386e50986008418688c902e605c4007817b046e0924126824b1ba6018ca7746cd861e38dc04a806300220444a4c80cd0d921f4c37e84c312723892088c30f1c6e12fc08880110d9a058c71c46cd91460c3c71b84bf0222130c008809500c60a3c06686c50fc61c540b18e0f04360b0419c940b1b9512fe36684bf002252642618021012a018c06686c70fca1b943838d991c320c34464817302e2003c0bd8237049209341258dd39a964fb46f84d998d921f4c37e80631273086c9a744bf89860c3c0108e25097e3a2a366c3a70986228c230952b295638e40d586cd07b63932451c4c3061e38947228e8b0532027c1558247035606fc45144c3861e00440108e61098624e47368b431c262f9472d93bd1ad7117c6738e350b7652a457f4ce7855252425f2cb431c2639b433b86290c4219cc1d385750b2a339c5e98afd042e2f9411585bb0462397c5b9939905052f9671a82a9290924e6261830f0022398404a806308c20ac473594910be238d42b489392a3a384c10f829327d6399a49cc2b108c217c43148621074e39442c844c380224ff40088e55035624e451284c292730c3c0088e6108c239540d58021012a018c33282bb019a1b1c3f286e512724ef40b18e351ad654547334939802239540d5830f1cc20e9ca9584c3898638d225fc21b097d231610d941a9147025403194368db71a342ba8cea8987025403180112932033436387e50dca08ac0108d6b118a05cc083810d09851b3604a8063019a1b243e986fd0d8a1f8c3568e0f043601fc00282048d170e9c7248e431b220d749c784c50db61d541d746879caa108c73645bda97e50b406045b981be03641238243037e09249ba45b5a76e0a4c70944c3829e365225fc30d15450c3e235810faa6a004601082b5002201bc51282a1021e111c0b084bf2a3a130c74b8455061e040c07089450bca24e2261d33b1ce912fe0b0844705420e9c228830f2a9e17d4352430fa80e3aea0b0c4470896113c22493331d465362087c011061e058400882a1144a01bc15a8021021e12fc9b084c32a3a03046e58de30206553c07089390a4f16ec6ef44c39bc6117c6ed44bf821e058400882a1144a01bc15a8021098654742da8eb3097e149a2dace8b1d2e040caa78e2901c1149e7278e391c8a1a34081894501c1130e088830b06c2130c2118d9889873a2c22f8e8688470c343468bd886c30444766845f1d6d0c2e722845f1c81044623084671d5d043e0b08011144a008408782eb1ba60304185811106c10c2e087801105420be40b08a25004202540318da11b22553c14b8d9d019a10c474086c68223025408684c5198e332c2f39412821f058400882a1144a008404a8063021e108ca7e80cd0d8e1f943af81111cde02540318011144a0a840b0810f084653f4066806f00420c2c25fc30d17b2232434680e102063b32211c2b500c617c42fa95110ad23a2ca4e8ecb052a0f6c9eb410f82c20044512809500c6043c19794fd019a3a4436387e50ebe0584366832f88c23b1a087c16100220a845128021012a018c21194fd019a1b1c3f2875f021e044671c8e8b1d2e553c2188e88821f025403180cd0d8e1f9438386e501aa058400882a100de0084332830b061a2f545ec832f02e61a343458ea7001e04440878ecd084e08dc9cd85cf0b7a4aba185c6cb0f8e1e4c0b0801105422894010866517ca391434694ad2a9e2f6467784c3097e390c18585b90b6a4aba211c0950cca11942308ebb1d16391c722416180220584187c1ab27fe4d8471b416182c20044a7081610846004415083370a4e0084a8f952f059a24e411888a282c3149c0088161061e1a1c7598e909c5338a47444eb3944a39d60108d999d66392476c92e5061a) (q (ReplayFast.packedGroup 6 0x1b3434381751b8e23120bac01100de3a8c9ec92fb1b7603fc1678174918b0a9419785f10ad217d457f801100c618b43108e1d00e255040e58305269636bc6e18299043e5312343c3a70d0e3872366c09d013602846a288ff1b791a1e008806f27b24bec07f82cf02ea36aa197c1610bea2bfc00880d9088e11940e586cd0d0e36fc1978ebb269605e404c8da1020e13146658bc70656504a366c0110396119c22380d90bea2bfc15280630d9a36ec04b8295269605e40668d9b020e04543648d7d0fa605449dd46878022072c232844701b217d457f82a5118a130c6de8ebd012e0a5434348c5918a289400881cb088e037406c85f515fe0a940318913269605e40178107022a084c2b4823b00421d4414a87c71c9236446b986d718b31314a4349138132231451283d50022072c22380d501b217d457f82a5056a018c6d88295021e033421784330d8a36e46a287e300ae02dc35682cd1b8651d4a10822500fd231600881cb08ca111c06c85f515fe0a944628e21098636f475e8299012e1a1a462c0110396111c06c82a5118a4d2c0bc802f048e244c14a8be58532383a489c35d01320f542fa8aff00c6008406686c90fa61d3c6d383ae918b00440e584470bea2bfc6d78299004210762b78dc282c317d457f82a5002219dc33a81611b6e3a2c04e935f02f2008c08a830f0022350c6db809d02f204546bd815127a202f4031844708ca119c7448e91083a3a1a0b0c5f515fe0a9400886770cea23140b0876d9b7e10a604e935f02f2008c08a830f97ca03820b0c5f515fe231400886770cea0c3c0b08ea31b7602749af817927b204545f24161854a17d457f88c50be215a40b082950456004405e80631c3a4b94214809d1b5e36f46e184490832087c45c8913065a5312214c5f515fe231470e92e500e20c3c15285f10ad2058414a80970022018c07081cb1b8e03fc06686c50fc61db42148e211d7e0fac70544298bea2bfc00880bd083211d41f58dec861f0a942fa8aff118a17c42b48161052a025c00880630896072c066830f0d921f4c3a795311b823af404e842895ff004407280ed1bc635749bc8dbe918b00440e5846708ca111c06c8161052a025c2fa8063019a1b243e986d515fe23146df832f269605e46d08107022a1314a438d8095ff00440318dbb269605e46cd8107022a509c6be48c58022018c1878dbd1d7a4d2c0bc8d9d020e045426294871afd1a1e9a581791b3a041ca6641618bea0a9400886770cea23143438a251c8a36c40b0809d26be05e408a8aff27b22f9607a80ff034d2bfe0088db12696364404e8179022a35cc0a8803b017a018c232846709863924366841d883a24d61ea84c500fa0ebc498c74b0d5921ae0088db71c72105604e84148d0f231415280110d0e38742f88071074e4b942b49541286639147078e4d0132112414c83eb0396382a343c8c5054a004406c846508ce1a1c36684c303960a6443548c581ca03b49e6486b8132111c0088063019a1b243e9874f061e36fc1978e9926964f1c6d046cd802236ec20a8e408d0f00446d784151c1d130e0088dbd1c8610569e28178861f004405e8419021d072e0d781b31b464d2c6e0410f81320f540318087819a4c94362402180c60264351823a8023008400880e301d603b4043810f2a7e373c730809b2732538c08880c116862f947098d6b1cb50446158846126b250c2087c935010f00440758021021e072c04386871ccd021e0e58021002203ac07280ed021e044404382a12a9e0c3c74b8e890b762bfc01080110396043c1878e9701da021c15080eb01ca0444aa78e890b7601dc501430f8042004407580e501da043c08880870542553c0e5830d17aa0c3c2119494861f043c76c80212a3d021e0e58021002203ac07280ed021e04440438d551d2e38649cc8e890b76523457f40878042021c0e5c021002203ac08781cb2a7e39547368e350136399ca39868d1c262c0c00880eb2951072e010801101ca043c99094b103962894724868d140e01dc58141cb80220394a9180ed021e4c8401080e303960c3caa280711bf21a344a280e1053e2c0c10f8e4c861f18a431083a70aea16544988ceb0d1a37e20e5c021002203ac07280ed021e0444314862108be16549fb857519d6072c34683db1dad072e23b8c58822339847458ecd279a108c763410f821e11842fa801101d600840768111010e3952087c01101da039407580211cc23a2c9e68087861a2a8c008802100ee26aa008c0210022021c22380cb082a043c0608b430d9a0c3c22c941719ce540c10d81ca821f1054043844700220084039867705620cdc19c84c3021e549c435806f05d60d5408080e10d164e2443f486b81961a2c45194151c551a2e6a98e5e882b021c010868b082a4cec435830d17aa2f642f28ed890d7021c20a944b25ca380a20ac68b010e111c08788c51d460abca9384151d0e11447444415aa4e0084186886b082a2f52462c087118a530c74848c59ac20084345830d118a38ac10d8aa29ac3021c462941504361a2c1868021154535661268b1e918b004404388c5277a354e2298e66918b021c00884571ccd1a2e043868b26763b6422c84551aa50c3e043830f1d9a115470192e51d751b369df8e6c8d17021c00884c3897e130ca1984531c91130e22b8e48897f111c0b141119cc2) (ReplayFast.packedGroup 6 0x2f4366949300c602640c5826d0199062e00880bd144a0cbc03180730d921f4c36a818b0b7650a20c5c6c50fc61ab40318d870076054403d82271db5058e00881cb02c200840b194bf082e02740bc81150eda4d2c0c588c52779062e01094bf02c2105c187818b04db114c22a8ed8831751241248099013a05e408a810726be05ec3b6934b00c6033436286c90fc61f4c35c86ad0daa1b5c345818b1b1e35c405481511a9601ec136941e8d17026434546d780c63654a138d76861f1b5c1874417802237141858db31b7a36bc04c84550396086c075809f00c6105a352c2490579058e0108161002202f40b18a2506164d2c3b6846929260c2c04e8179022a041c9a583a70d4a004405e80630e02026406686c90fa61b5419788650b76546ca438d8690cb018c6b98c591c910cbe1978da88e03018c7218d9d1afe3af404b8151098a5322366ce5f1c6a16ec73641638042058434381628d17092410d8063268d058e1d386210c5216540088dc51b5e15d40088db30436370405bc68d161d00860b08011004202dc0b1806f2a6a0abc7518dbb013a4d7c0bc80e1022a1b320b1c86502c505ae5438a85064a2a620b1c1610042058c04e934b26be1db40bc8023022a23fc15582bb00c605ac7098e0f0316363c6b88e2b012e0544a0a80cd1c5e1b14113935a82d7058401080b702c602749a5935f0eda05e4011811511fe0aac01882bb02d6086c3458935078e1c046ce886b1afd24d66cd886b1af91c060e2809700c615a473993cb08a61c046d18d850f2a05449da416b82c2397c72d809902d60f1a47fc67301c21804366c6770cea1b32345cd7310d636420b5ce350d1607147394163857600446de8daf0022058c6d880991b66086c0758063039637049d9936e816f00840b086770cea05ac04e935f02f2008c08a80b72a6a0abc07086cd820203dc0d340b7804205ac9a5886502c21db404e8179022a0aec05b82ab0d9a397c462ce211b3a35fc10d886b82a24d4a432c01103951db607593c12a7d1b361ae845101320aec04e8179022a041c9a58063019a1b1436386c90fc61f943e986ad0d361b5437e810f0d9a363c6b89411290d1b3604e8179022a041c03181c5002a00ec49c8d76821f02740bc8115269638d46b98d91021e383a0b5c02102c200446d98dbd051e02640b582af0be215a46e181cb02cd05ae0b080111b6600446d78099051e072c6e0948b1b8502de1d386290c4254a2010c1610022018c06c80df088e11842338aff039600849a58179005e041c08a8247085202dc7558d9b1afa02640a893a8816f058406f80d9004205e40178247085204549a580110396118406e80b7042615a40b54429a932531c71a416b8d9a3b2c7228ebb1cc2025c0b3410f82a24fea05bc1610d0e008600881cb08c22bfc233844701aa037c06c80631b6636f46df8dbb051e02640878021085e10cc2b48db91a8a015c05b824926f636ac19c81bc82c3004405e806302c205ac6db8d431d2e02740bc93d1006204546bd81510852025c14b85bb1d124b942168e87088e117457f8e8b1d220f540d89344885305ac435829f1c7105ae0b0816b085228941508361280e0c2a214c16b002210a43b680a125ca10b46dd803102f11db6214816102d618b431089130ed91b5e04e8179022a041c9a58011017a018c04c84550b7635cc6c8815102921b5c3e386cb019a03946e593791a990c3e00881cb013a05e408a81072696018c7278ed9118a025c99d86d70f8e1b2c18780cc8edb00446dd830b00e2550a214c62102c218a41d38595297e05ac0088063039610a420980a1085a00c41ab8365266e36e46e28dc127e60f3c22c868d0762256c3a787d30d9203340728aff27323512214c62102c205ac316842912261db2187c0e5061d1db63108629074e16540088dbf1b8a36bc6e0830b02061a342ba809f053e2564070442982c200440e594bf0c5a188448980ed074e1a940088dc51b5e36f42ba802086c319dc33a842886170044a76416b802202f406f816b0eda28944328361061616ec6738eab08be3aea432c0df01ba0584512886501b205e401782130c5218841d3858a90cb004405e8dbf1b8a553c432476d802205ac0e580df01b2058405e94bf11fe0d8449a934b02f200bc0838115048e0c2c2dd876d19cf4b94aa78eae8edb1db457f845f1d5524d66df845f1b7523fe31081610c520e9c2ca816b01be004447f954f1d9a36fc7128ec70aea4d2c3468da1098a336247fc01103960584a5f862d0c4223fc489d34b060923fe22380df01b2004405e8dc51b5e36f443280991152099c1238dad1a8a06fc0728e068edb111c00880bd00c61db404b80cd0d921f4c36a88c50b763674a138d7e918b018c6d494271b0d1db622380df01b2018c03984c3013203349cf94288d9b0f54076844701be03640318021098636746bf8097007605449a2416b82c205aa343d34b28a911a60d78da91b3a0cbe2dd8d90861f37bc9bc8d6282eb00446e28daf0aea0e9c31086290b2a0a74076846b088e018c0e584691b821a344ad80cd0d921f4c3a794d282c3004433b8675054a17d457f81611b6e3a2c04e935f02f2008c08a830f0022350c6db809d02f204546bd815127a2018c223846508ce3a247488e8706ba24d20b0c5f5054a004433b8675065e1db419781610022))))) (q (q (q (ReplayFast.packedGroup 6 0x91c008816301aa02ec1168d0e8177003c0b1846701aa027c14f8247002202ec1168d2a82c7027c14f8247004a550205dc095017617d4007809f053e090c124824704ce22a411593d31c3a234406a822d0022058c697422d804a062e00e808482c7004468d8d311a32341c14c8043086603a40a7d3810159003e00780bb9c6e072c6db400f8c5a1884182800f0176043ea75808a8177003c08780bb029e003c0878ddf1bd214146eb84231bdd02ee0088d2b1a5e34ec18685bb25722f52007c10f00da0044152816301fe003c070814f1a1e004495c871b1a55003e0b18011001e053c687400f82c6004405d800f029e34da05dc011029e34ba007c163021e02ec9cb800f0fca1bec0c5814f80da053c00d93388317119c9e980111a3634b40e2820d0ade34e2007c50508ce111c2fa806d0ebe05d40078e8b1d0e0d7420f8433017a3552007c7070dca1414332830d001e2f645ea81730b9e53da0bac7070dca141400886651a3634ac0e2830d2a0a08f20b1cdab021e375c6ef81619bd20c34282951e8223004468a410f9b96004468f806d26724f24961408f80a2023a063c0e10052053a05ec04b26ad02ee05d82950526386205dcbe51c7100862828e7a801f08dc00781c502e638842828e2a8023008400882ad05d60cdc5128677017602f41aa937926ce031c062945f1a91031e0088021017a0be40878d950362399a05ec0bb00424d840b140bb80420cbc008c02102220284008934b02f200c421680df02e9004608880a102c2043c05d80c7004200446d78db3017a36c41548337048e0ce401985b9085902f60b080111b6636bc10d811125ca36ec209810f019202ec0638021017a018c3148621031603042ca93f3270a2a4c9e593670d324e641ea8dbe8317043c05d80c716920082088c021022202740bc802f2786044404e8179003600bc0b08021002202f40c580c10d9a08b49bc9367018a07d46a4422d802202f42938dca831700849a582b102eb4fe40b1d34b021e362c0d88de88223058408780bb018e008400880631b5e36cc10d8111013e07f4154824704920cdc0df937e8223004408780bb018e00841858b491b61043e010810f02c604440ba9527168505d6010810f02c604441568a2526c205d4136836108ca53ea0bac10f0042058c197811082c7008407682cb1ce21db2088c10f014205840888179006210b406f844708ca16f40c54111821e058497280210022018c31486211b5e36ec6d9821b051a058c060859508b215d4a628883285d043e0108011017a043c512811115fe538c165876d26c217d46e585bb01810446010810f055a0bac19b8a250cee105c0ba809d26be08b45a18355036a0444a9a422d82ea008419b8011017a4d846b38dcb046608b4166898e82eb00840088db1051605d220bc021021e0ab4175833700de018c33b8417013a4d7c0bc93b9020e09b41aa81b501c2111c20e80cd012e0264261441d80420bac03186c90fa61b5420e87f50291107601082eb0022365a136c09d02f2041c01082ad05f22894031936106c2359c6e58447012e03341368d8a882f0084087832f85d600446da410f804218b4310810f05964d2c3b6830f8e520d0c18042cb81d600840088175941a36aa087c0210c5a18840878289066e05d404e934b02f24fe4180802f0686091c2da8dca82eb00841448337002236bc14694531b65043e0108175013a05e401793c3021e05840108011017a018c03982cb01821b3422c8455282e178c2f2943304362ab411893e48597043c2238175013a05e4011935f00424ee40b082b111fd043e0ba802103160aa408780970132390a087c011017a0584010817503160aa415886cd0182018c06686c50fc61ab408785bb297638820c5c09d02f2041c017934b0042018c9fc82471ace372c04b80cd0d921f4c36a81491b1505d60b080111b6636f46d7817508a637020bac21b002236f404c802100c60334a1786c9059636c20b0c021002218b431082a3066e0d0ca2c8300804300440108db7013a05e4018816108563a220b0c0110042350c6db809d02f204546bd8151020e05843b680bd013205d470c8a251c7210a42dd8e97061e062c031826d01990c3e22384511d463a1a0bac0110042350c0ba818b83623a420bac161004239540088d431b6e02740bc81151af605443b693fb0d5a1f8c362828d0132018c06684531d2100860b08011004205d40378a250852549c0e592e501420044339818b1b7605e4018943e83170284187818b1b1a05e20c5c01100c636cc6c493971b8a03ac22c80cd0d921f4c3a7818b286a0d5c1b28db9079e0ebc2628dc0861f062ca1a8031029d062e339943c82eb00440e581610576008497280a1082600440ba93bd1b76387c075934b02f2086c08a893482eb0584010862d0c42244c15d8163082600440318dc51b6636bc9f9845901d6086c0ba943506ca36e41e795370d32002c1034175802211740ba8dbe82c74b94008806308ca54cca1a803106ca4cdc6dc8db31b7636bc6d8803f079e03ac10d807f0d5a1f8c37c841d2795008600880bd0042058c512830b269611a40108163144a0c2c04e8179022a041c0b0876d2696524c031818b1b3a35fc7218151012e09b4066933b1d7909b60319392831700840b18a25061602740bc8115020e05843b6934b0022) (ReplayFast.packedGroup 6 0x19cc16580851bf609fc026804b279201441258d7b1aaa12fc7424175802211a4695416b8176003c037841b02d603e404293c9037505ae05d841b01f21444186800f144a099c21481ab272e01bc33b867306720d3c165808504fe013402593c902d60bbca5087350f2a1bac0ba8e5f1afe356c6a4817d145505d618681ab29e21414211950c82d7106c007806f017603e41338677069e021432e804b009a007404683c90ce62894165827f06721444186842903564e5c15780bd042605ac2b482ef29421cc439a87330fa61e543e3874f0dd61c2ca7885271c02070c0ba45278356537422985050762543a20dc511061a003c51280110836349c00880bd1a5a0bbc68592b92a2634da288c0bb001e2894133806f0022347c07c8e431c6a19dc33982cb010a09fc026804b279201446b98d4d1a9238f425fc17d086e28b2133c0bb001e099c2348a250837004420d8d3a84cf02ec007801104ce11a46974267801e02ec25f826708d303fc150806f08d2007400c869e898700cc1d14267861a02f42fa8267002234b4261835d017a004469685f51a6234e41e98069061a0a5407f82a1144a4e5c30d86290ce614441698a65049234642b081c30f0a1c243e9874f07624ae4551859b17a11446008834d1a4d130e00885f51a62341c21992b9175912fe2fa800f017628940088d1f1c8a12fc026804f00964f2432e80511ae637cc6a68e3d086605f4726855114b512fe0088a251a3e11a607f93a6885b073c0fd4417839e07e215dcde301d2351a15cc0fb26a9099e22884491d5d05ae03488691196225c0f58dfc82c70f4c9eb40bb9bae377c0078a25017502f62338ea2801f099c0b18dbd0132003c6db8daf057602f46d980111a1e19dc33982cb085a36b46d8827f042a092c0b540bd9b6e072c6d980671b824ecc0088d0f00d60ce41658dad042a12fc05e8d4484cf058c6d54237813e4ab20b1c00f02c63a2411b8e191d22141472a80111a560b2c6fd8215085a39546fd86770ce638e413f824b151d08de0b18dd683170aac2f8416384ce08dc007801102c634bc7618ebd0d1a10b40088d2f0596105a0b1c18b04ce003c15c8162885b03e4035809f059610b404242b98572107607981bc8573506415c441b8022347c95c84231a6d062e1338237001e0aec0d5809500220ce40c58d2f1c42397c75e806b0596019c99d8e01042a12fc05e8d5a882f380472f86770ce6390c13f830d29a1062e007833904ce08dc00881630836105c68d8e2b00d61414346893f017a062a20bc41b083a0ce4033818b082e004495c8d370d1a2c0c9be94228317115420e809f057606ac04a86770ce60ae406d80d308d20b2c143818b048912fe12a80e7269111a60088d37284a1a3406686cb0f8e1ccc198441b883a0ce415d81ab012a004469d8ed900d60b2c99d841b017a358a20dce0d01ce095420d441d813e004469180f905961074216c01d00961444122441d80224afc691441b9c62383403382152691099e6ef8267001e08dc20d83610221106e15c80db01a619dc33a81a3022237bc6f494e706174eb497142b9813e19dc339936b048508de3398677001e08dc04f82ab0486091c0e88287057203cc012801d057606ac04a84bf01c2118423393d306164d5c155809f048e074412182490022346c9ca9423268d0c2e00893571a450ae600782370ce619dc04f82ab0486091c0e88287004a00749ab8110846f003c15d81ab012a00440b18d2f1c42390c03381c5061a377c20b81759c86397c33b86730506356c12680e7163e08dc59487070fca1b1c06685251d79058e007816304ce1074216830b082e0c3400782bb035602540088d1b257234dc033845302ea1f9436386fb0e5e033420d8b9105724d3a20dc1ab06725282185c30d001e0aec0d580950cee19cc1418469061609340738b1f112e2c94282841b1c5603340e2870c88d3004495c8d591a0d10b61868101002219dc3398d231cce141446482cb04fe37dc58f824f2722354220ec0111a3e04040dc93c925810cbe36580cc84cf003c08883610cee19cc1418dcb061a373c9c68b1f049a351a0b1c00f02c6099c707830d065e105c7098e0f1c4a19dc33982831a9610cc1268b18865f3724133c00f02c6099c197841780964b021b0c04b00d64d5a197c6770ce60a0c197830d06160d847308ec7049a141458f430b8cee19cc1418d511abe14141858b1e86c310cc58c8bad049a1414733432f8cee19cc1418e351a9a3924722850508662d4c185cd490597013c9604267801e058c15d826701e2019c0d580951b960c340e2830b0d8e1f943728707046e09249ef82cb02f605c40b6810d2a110c2e6f18449019a03bc6e742cb81e201ac33b867527be516c0d042678cee003c33a81a30cee19cc1418dcb061a37a42828a3b175a2c7c0538d4682c70aec0d580950022346c6988d1f1a46019c0778449061a071406686c70fca1b943838237049209341258d071a32026c02a8111268603cc68480b3021605ec0b64161809e4ba205dc1611b95003e007801104ce34aa007c0bb001e027c14f8247004a19cc0b185f904db040c22f80e084cf003c04f829f045a091a119c4852561058e007809f053e091c01280bb02c603ec0c5422d81f608b20b1c6210c5216540088d1b1a7634b495c86db1a6d02ee007809f053e)) (q (ReplayFast.packedGroup 6 0x3824c7c5f70d0924e606f847a922703d402a891282db0c340d5816c926b0c742ed8284922709d4a0048ff86b20eba468c06d061d232ea02803125b12326386843e918b0a342b685e8914749f422d927a912f03e40de488385ae0c42435c43d015521a622f92d890cb4c9c39d833a8fef1bfc106427b88be11ea13cc27b04f21a120cdc0f703364c423fac36325b11fce019839e8fe31d0c28386ad0eaa01fc00383ae8b5f18dc34243b38d0218021c4c2070df61c0c36b87550dfa0e241d984d50b5d1fbe262814c8fdb00940fa47eb8ad205e23f4c05526211f9603f86d10ae51f8e35687dba6e608123e9c04f257d1f3e22f81788f9b1cd433842818562119c070427d85021a0413e47cba59e15623e4c0f328011ece14587b28f8f0d8c1cf47c381ee50023e0c6710e6a0cf23dfc19703321a121b4c36906ce18d23dcc05504f650023dbc44f08e91ed6145824b03861ece9d782388f631aac34747af809a4afa3d3c6d50f4b1ccc2964793851a0854073804304aa1e4a3cfc10108f51cae39586d48f3b12041be84988f2b1a6c97e944c86070f2428040b580a6064405a42fb85f6189c181479381264ec234ec0670d391a8603386a08f1f199c9f841678132059a3c2c28d29151e0e14688a28d3301a434c40c180ce03023bec0970f0910c604c84308ee7114c9e3476d8cce4fba3b5c667253d1da631b92c684db01c41364767812653fa3b2c01125711d7e02c81f480ff018c03f407b80c601ea03ec06300f9020603180808b8f19a42e345c38cd2170a2e2c6690b89170633485c08b7f19a42df450d8cd61432284c66b0a1105b604a816c840b019c10240ad812602b211cc097047105be04a816e82e702540b943b380d20eca1d8c069076102a604980a88843026421043af80d20eba1dbc069076d0ed603483b482e302540b8420980ce0822106c0670419081e03382068417019c105414d80ca05320a5c065029505260328148883f026420f40ab812602aa11ec0970479109604c84248d1f199c34743118cda0c42287c66b0a1d142e335850a862f19b418b43158cda0c52189c66d06251a4633386908d2b199c34a475d8fb61eba3adc7db0f051d5e3ed87568dbf1f6c36f47598fb61e92367c7eb0d9d1d3e3f587668e231fac38846f18fd61bc23a3c7d30f651d0e3f194ca8d2f1f8c34b47418fc61f0a39bc7e30eb91cd63a187408e5b1d0c39647278e861c9a37bc7430ded1b8e3a186e28e671e7c3ce47318f3e1e3a397c79f0ef91cae3cf876a8e3f1e7c3ad46f58f3e1bd238dc7cd0f7d1c4e3e687b08e1b1f343b4470b8f9a1d62384c7cd0f4d185e3fb86168e0f1fdc3dc45d78e6e175a380c7370f951bf639b87b68df31cdc3b946eb8f2a1f22372c7950f691b6e3e38792802b1f9400a46d78fca1d1a338c7f30ce11b563f886708d9f1fa433846cd8fde19c234dc7ed0ce1185e3e786168baf1f042eb40158d36005234bc697002915ce03385728d9719ac39546c98cce513a363c64b26611b1604f92f88d77027c97a423f813e08fa331c6370cc509ae04f826a8ac318e42b0442b814210aa109c06f0425091e04f82468483027c1204243813e090a122c09f048912c631d84b0878301c41e0408d80d60232059c09b016502e604d80b88abf18e42af45678c72159a2b1c6390ac5159631c8564896f18ec25b44b38c7612ca257c63b095d12d631d84b4811301ac044465f8c6e197a0bbc09d02ed0f0e03883c2878b01c41e24021882600820e5c1ab03951a7e008941c8d17192c980468986d64b22343c04f2575199602892bc8cbb004469d461b802234da2f1c0111a6916f60088d308b73004469745b5802234b2293c0111a4514460088d1e897f004468d44698022342a214c0111a0d108e0088d0e8837004469543c7802234e2187c2b128750986130830b8e460aee3e68712857303ac9fd419f863209fa0cec19f0d060672133cfe102fa40da05ac09b01e602d20bcc071078d03363ca873481770a6403381ab294202ec9a740c1853206ac186934f066602ee37e87d30e610086007862d0c4200849a5830e8117146c5b44021801e0a8c19b94b3021e003c05d80cd01824d8404586770cea068c07d935d275a4b8c0108a72819b4d7415c40c1801e4d846d586770cea003c9b081a3021e03ec05d935d018237a4282830b109d030600793610d12043c07d80bb26ba0a8c04c80e1088e37246f48dcb1a8e019c14985050b7603042fa84670576378c6ed80cd08660d74367841f029f1cdc3b2410f801e4d8408840bb801e0a8c1a18336810b024c0738255008602a2007c085001e027400880bb02f2008c00d93391a5e34ac04c935f030a05ec9bc934b0022348c68594251a0e34241478065035e010408780a90d761f9436380cd08a634da087c01104920934a248d1e8177003c08893b9021e01ac33b867526ae02ea042c00f0e3e053c037800f022203ec087808482eb00c41d1416b8022349a0a7c687001d043e026809d0cee19d4a3440bb834e4d7a007c00f144a02ec6de810f017a36ec034845102d636ac6d98db71b6a004468780f9144a36c414a939700de0b2c0428dad006e012c028824b05de35146dc8d8901ce10dc0d7814e82d702ec00780111a1e11a46d540bb82d6003c05d81751caa004469580f9144a38e4744806f0cee) (q (ReplayFast.packedGroup 6 0x1c4037880f06761ce494d93150d2a19142ef85931059203e15b880f0bb617ec2ef86950f4b1e943fe4edb8ade3bba76cc6850a260e7276bc07100de0f6c10f91a89d9b087479d4ecb9e4e08747944ec7843e089c87d4ec380de01ac75fd1031e66087c89c4ebd8f4a1c9275dc06f00d640f4815821f1dd93ade0978e951d6737cca2b4eaf80de01ac7578eb32282087c7a14eb380de01ac10c82251ea93abe037806b1f3a46d410b917a9d57086c10b914e9d4f17742b34ea380e201bc74cc53f0b213a5e06e80d108f53a5609788528d331a641034e9183823a2e14d82068113012c0444e8980a24d42743c7490ec10f0623383c09d0b443410d91049ceb03540de4e7381aa034c2f84e7186ca50d2737c10b02fa05ba0b9c50502e539b603281b1256539ae1b986349ccf0a4c1064e6180b60e7c1d184ad081d022607880888e1f3984381423984721c3c730c7010bd1397e23283732869396e366871b0b7d1e3638d878c8f0f1c1c38e40c780da031a0c0c787030139562ea843e9c93174472447cf881a1f3c2084e51809a2daa727c53b0aa5393630386091bf139261bf85a30aa5391e31f865294771a0433f81a314760682722c53f0abd390e2ea80a7088b1b3438684449c8314642844e3d871e0e5c01a4175803605d271cc12705c538d634d92fd05bd2d265a4807e9c6319a44694dfb8b9a37ea717c64b0cbd38ae28b851b128938a66d4852e9c4b026c0148019013a04f40d249058baa2412450c8ab114138861708e1f8e4e1f8432b48ab8b9a22aa70ec09b013e0a0c13e85dd1af5386638487229bdb0c6404d809f059a37b2709d3272899383e0f481ef1101383629d85549bc7027c6f18e0d02fa40b2706c09b013e3f72482c5cf1209382e20c85be9c0f10642844e0389d23806240849a9bfb37f40958131104937f6404812f109137ee29d8231083217126fcc49b1bef0b846f9c7270efd2bfe04d80290032027457f819c9be3006401581f49bdf02748654ded8bb60a0a6f4c6cd0e12154a6f1c09f013a43326bdc019005607ea2e0cd7b0b81377e33686ce862319b41884ddb85ae4c3a6ebcd790931374e3d186cf0c1615526e7c2a703ae084a6e5c2a11b8d096e99386cf04b60b92188c5cf04621f9ca06831083bb07740ef86349b934a4426d85171b41371e0e782128d2f019c0e086969b8703fc1a682d29b83089c8d04dbf88ce0f12430c8610fa936e695486549b6f14ec2ac4db59f8205547d34db3820203cc7df47b58b761ed26d6c059027936ae15182d2839b073423a4da98e661b526d3c09f055203826d1c5db2801366e09093369aef00543574d7380ba00d26a5c54512b7193c31a495588b215ac1d8494788c6366a13bc277126703d4a004925a5fa1cf21a8c351032a1a1248dd29b0d1d240e29c855490a711fc268849a8a6f12e424d444388fe1344364849b0ef21fea0a0c64d0cbd04ee0a0801b0275110622186f50126110442980950301110e6bb895b0cce1b52220cda31266256c04a80990a1a1e2c3c687790e36110448d84811a96110c4a3853712aa4c04492862309a2157c1ba8498888724cc04c809512b614343c6870d0882246c04989030ba2110a220c099012a256c499850d2616368c33385130882251c6b987e6888311042ec8393095e18bc2af4da39266256c2678095013214642868da1951a36763cc852e9b370dac1e04d998bb218026c6c5d90d090e9631b831d0bb61a121cdc39b003e0e9247cd3010c461582220c44111f135fe3338d798e5e1b524a8c131094111064ad80950132024c499890308de14343c6870d1af211023ddc5190a5d14de29b87d71afd14de29b89470f7625446aac5cb1aa91d3e3bb87a30aa6184424c44438706110a18ac325062914de6bf87d70f761d3c6cc89031af20dd42ec8099012611042af85371b1936664818d7f0fae1d3c04c80931af2110a2e1c5cf0fce1c1c2e14d7f92b618fc6bf865686cf18bc2b0855f00ba0d9c1ce4d978c2a0b826cac095012e357a6c8c39325dd143628c850c9b1f185418b4d8d8132025c21d85c512a1362e31f86569b130aa419b4d87870e1b5e36b876e9b0b150c2a080349aff136c4924d7d858e54e26a5c5c91a9535ee38d86cc9af317344a84d7792a217344814d738ba2240a6b8c6710c06195a6b5c66d0fce0b5ca0683169acf51ac3294d638e1a1e326b0c2cd0bf9357e16b83169abb0aac6acc1d10481355604c80971a91354ea3586569aa3025404981809a97026404b85d9128e25446a4c53b0b89351e240850e9a8b019c3a993d5046a4f6c00582069a87026c07980e09a77006c0fa4d3986c60fdc96c4d3780ae4c4269ac05903f534c607680e501d63fe2697c22706ba0f6c498c3b1126201fa3b9c065098a1dcc96a814c9a5b18e40fd4d2b807e03ac11383e500fd349e2b585e89a4706bc0a44d1f8d5a01fa68dc0572801346604a8067053206ac9b84d15880e02322f9c5f30d09343e1fd8ce710d1342e685844d08ae495a685d2750896496a684c57d0b0618d2465c3fb1195341e289868499cf0ba41798c5986de0db431a4be5812e0a546bc4b498da2081a5a1c19926210d2e1a586849653117c1e04aff827a144c0d14aad87fe0222547c30b04bd299633692b494b700bc09c4a3b80a65002515c293038a025c9bb4a0d80da) (ReplayFast.packedGroup 6 0x4be474dcf6f2559227e1ea889e9b5336a429a491b83ea159243bc63b0c6e13e2411c7770931200624986348fdb009441b46a5843622321f3c33f0a6a0f66399873e86f304cc1e48e9725b50dde1bb806b25ea208c7b9437782660f6c1ea83c901ba034423d922e82670f64038813307920374068921f07d611ec90c4133879207241ec81331d2e3a6c1bb815106f20d1495d437986ee01c40378379235a49948fa9241051a03b410d92c686f301c403783eb1dae46a48f8923f051a03ac963437780e201b47c542b99d860f841f2926482670f640e4807100de43fc15c910902660ddc13a90f3042e034403883c901ba21dc23d846f22490dde0688017280104ce038806d20d2042403790ff024e3bfc01d83c900c2009c00b8fdf0126039435283790d7a02a405582490fda43cca5281c10d5e00541f383770266447424a839c86f301c47ef80e500de43fc0938eff00760de2352c071004605ec35243798d6201ec10f91288573072403883d900460de40bd82b90d4b05dc95442b983920f64038837902f6049c77f806f21fe0ae435a93a1051a086c07580d1002e1a94059437980e201b48348109024e3bfc03790ff05721ab435783e727ea03ac01d83c900c204cc24a905d223a0df41bc80ab12363f7c883937d21e6200434b4f8ba14e0fac8564f71864a49f23f6c0170fd9246e04b81c500291c7e31784b487b301ac03883d91ee10fce329871f07e50f660358071079203448868f8b0a02246c79741c987920374068847b03920f64038806b25c24b247be52e1a4923e1c1e58f9ca5933e241ef8f8ea4930f4c96443d9a4920f941f083d9079201c474b9264815b0954056524987b2072403892f51d87491c1f592489d771764722481b898a209a1ecc3db07aa0f3c0e483c901ba034423d925083930f641e480dd01a2009c00b8ebb073a12b40e4806b0792009c00b839d095a0374068881b25c13aee038806b25ea3b0c82c8ebb1ded4c860e08204a633061c9884ec39d860f622c9c72705c90fa6321865687b3164c97a83d925b601c40358f890a563e2a1ecc3d900e20fa297cc0dd01b6009ca1a9359001d4bd61e48e96a5b701c403583d925b64bd41e88f9ca5eb01c403592db1f413a6e0688e9aa5df071434e43d987b20f6c1ea9280a5c70a4c9f352c7835e4d4a93ec86128c149ae1e4905c804300842dc4e1f9c3e515a761c4ad1d854176013801707390fa682e83e907d649aa82ed26107da499275dc3eb20b907261ea92c6838f07240e386168b270f2406e80d100d649f42c98ebb25c311ec77d4ebb8b2649f41e4807100d63aec74b8f88a5930f347c052538a76172c2aa4f998a7e1582408c8111eb13aee1e480dd01a2164c23d8eba8e3f1c7c3ef4ebba4fa009403592531d763e62929c06b24fa0f2401294f31f020f347ce4f1985324d4a2c9c59324fa0f2406e80d100e2494c78c83ed07ca4b24012807129e63a5c92352c988f6498278cc3c9004a3aec78c5253879200941e783db07b24b242809252a5930f641ed859324fa0f2401280dd01a253cc23d92808b2749f41e480dd01a2164c963c3db08f6418a95ed32705c9164e038905a8b1f164c311858ea57703440de52b9a39209348f152ad804e005c6c6839ea553433c0be8fde9e330094038850124d53c5630a8609098d363631c8d8c9dff01c4036906902a240d2770c63f0d1d3aee27784d9124d3abe99382de9d4f07b4a264915a8fe196246fceed10f33b840be8f1890eb1c84a2b482380e201ac7b883d31ef1206e038806b1dfe0f4c77b4025a646034440d81bd219a01bc7538f152552054401284f711be3abc256887510460b94993873b067e0ad41138e84804b4aa440d89151e2a054499180d1037a4334267802508d601c40358023002e13ec2058375255a04f475d8878a55b11fc6ce849c922b3c5440d92a902a23a9c86684cf004a11ac038806b11e613dc205891506ea14bc98c84a09263004c0028930a5534c8c06881bd00da41b278ad32301a206f44164ea7a4fa009247bc07100da01ac78a83d31e15227e038806b1e6a0f4c797481f87523e3a40dc025103e206a411c1e303da07a447b8ea7113d206e86684cf004a11ac038806b103613dc205882710460dd423f84991b3b1ddc6ce529f8bb2157a946c319059a0d5240fc46f103d01d603a9362a4fb01c4035927b24da0fac7c6527b87aa0f4c7d152758bba1a1292bc12f094148b670c82dea383527c15e510da21a137427888f2a21b206c26c8826a1f701c4036806b1f3e3c4c25e8f8c804b0094866c64d26013abe0389035207a3aec75750cb841a1bfc0a64ec38046005c09e402581a2432c48d802500d63b0c74b8f9a9d8701c476150cb804a0374068847b24593dbe0688eef837a0c6c0dc4ec39d8644e48938eaf87b621d2416c06b1e65009601280d109ee0504416891b860e06f2416c06d00d63ccc83680d10046005c0a88307037a04f481d4817901e46fc8d5856b2381203e407926d0ada49ba407c56f0aea4a3234ac91b0f2d00960a0883d099e005c012865b0d2a0c1c40b81fb101e3a8c416864510171e9498a4695907a196c40584cf1d5e1a5477782b5107a01c403785f50b2620b4322880f262a3cee19d8f298e6a1ffa34ac6951ddf0c1c40b4811842a3dba34ac80b0d2a203e19288108d2b)))) (q (q (ReplayFast.packedGroup 6 0x4a6694c8cdca98b13c46d454c3a98617342e78b5aa9872e0c2ea8c98a9832dd42ea8c88a75311f430a93a8a97f10649a654bd85aa0b7aa5dc5d90b5d52e631284a326013cee79d8690a96f07a416f54b58b3a4e3aa59c5910b1a52c623392d8a95b049c71053a9a75212d2a55d2cb03e952a6333866b19dd512e335944aa94b1cec19f5493a926060aa50c51b0a594f2626893c88ac714fc2b1549f84aa0b92a4ec36508554d0e9a186030c1e3882a4cd2ab0fae184c75754978c1248b2a4ad37b0cb1524e37986f725fa19c430782e0a923176422e9396a76f14649db548f854217eaa46c64f0a8e18d2a45c0f50bf952260f781ed152d521e03c815ca90b19fc2fc548388de14b29a1cd530d3618249a154818c7e190464b54278a7a509aa3fc05d00b212d248dc5d9123551d62ec85f8a8e714649a64d618bb63582353c6a70ca951c62fc889f0bfd36e62e58db91c9d4d369fb934d289d51a62e986ce950f07bc0f68a86a8bf4b3c727545b825e126aa2cc12f27755156347930d0a594a4e39392928e7b1d6439e54538c82354aa27c5e10c8a1a3aa25c4811bad51261c1874ea88b1694581543fa6d6501aa1ec5cd24d550e615b9437a84219c2a19c1e915cd50c63eb812b257950be3728752a85b07b454c54298a361a3aa13c3a90b3a137c32b87dd0e2615da9adc53d0bc24d6aa10c735067d507e70c82e4a83b520c300541b8c9a13ec9805411a8221b52a0bc92505c950569c882e2a8231cbc74a540f9bee3a529ffc46b0bbe17f29fec46b1cd70ad42ff437186e239aa2c9c5930ce14fee366871b27ed4fe60f18f98a7e7172c9f9491b8066007c48d53f78a7a17842df53d182060b4a647c2b527a12d6664785d30ba22d62647cb7b0baa323a9f9c5cf0b9a2d5296dc241053e4b6a48dc37306ca246a9f8c4db19494fae3d487ab0e4e1cbc9f582e2a72704c42738e4d27254fbe10a833aa7db134464153eb8c2a127a9f3c5cd0b963242986c5df26194e5e9cb9434a7cb0d949689434a6d711749b553df83da240a9ebc45d28694f462358600a79f1c94393872f0ce2183424f53c58cce4f129e6c4cf21994f2e33393c6a793146c6ce8852a78f0e0c2e88dd6a78b146c71453c38812014420753c183da4efe334853b0b964ef696785549cb719a429d85cb1cb52c162d4859d16094eee9bd8656a773199c6d453b78a36330a9dac1651abd3b1e3218ec6a76700bc018824701be50d21ecc3d9067d4ec69488cd6a75f00c400f813ca75b36b499b81a4a753049c17053a7856a0cfa4bac9750cad4e7e26d8ca09a93172c6a4539d89a233420edc1db11054e6e3368ddaa60f0c94a30930711054e6639787a8a72f0dcc1b2855e83bf077c0e88560a68b4d143fd5395a6261a429c9c6571b2f1f5c99387771b2d4e4630a849aa71f199c99d538d8fae19529c4c7d70cb14e0629f93809af335e424f5385842a15e29c0c64b0b154dfe28c851b193d4dee95e87d69c83120472053098902390431f9308a6ef4afc2055375867e20c432a53718a664c2c3cb536f803e07ea984d3090ca9186630c8684a6d711942fe52f1a5e219629aecd5f03b65132430c8610cad4d6e1d485768b8f14f42f085c6a6b3146c297535781b600d29aac14309914d4639382e0a69f07cc2b253458fb251829a1d2fd05c14cee36787d728c14ce62b78402a667199c36787d71c8d4c9631f92aaa5f31f5c32952f582624b8625092df9be60b9296dc2ab0bf54b261fd858ea58f139427384d118a94aee26d89e69bcb37942958de69b2f365c24d526b8cce18fc6a95249a8d61962763c4db1aa534be2288d2e97cb06ac5f24ea381f20232742cec71d093a2e07782c09b8b1004a7a477383621dca693c4591a4d1e0e07587829b7b172c7514dbb88d63a2a056c043015936de1ed924882e706b40b94da381ee368a435c0e910d50efe15183be8efb0a543be443188a210c248cc449123136c62e58db6968703cc5a1476781ca1d9a6d7c095013236f49728dbb012e36c45128daf2a663714314862124d509ae154826a915717544554e318cda38c20cdc05303354ab606980d5048200cca1a526b8aea165422052418cce19ac4a151ad89a21262886c66d0d9943ce09382e4a15b166c0f585d3120541a6017801b03f5417631885909f170d34a3e4f7381ee02e234cc9310d31399e0e28e669edf016409f4effa44e48ec2dd91ce9d470e0c6db4e9b8c92190c3238d009d2f193c1e14e8b87aa0ae2518c64f0a7e162a221c131088528562a38034880718fc201868e92330d6c217841e8d77075c35d404980920f7c2a8838691ef23dc0f481ed146123de50a81ef1445227e2ed82d290370a8410944ffa5be06da1bbc08d16d6035400f92d8860717442a941c98aea3a2a099c06d00d6072409983c901ba0344181837708f63c3a1bbc1c911ed0c0e03683d507b64bd485e41c983920ddc0a8830286ef0ddc09983c900d63a5c9704379890212621bbc89f07920de41bb813303920374068806b0606054448c84ff103611ec798481b89520f2474d44ff804e005c1d0881b1d46196c27f491980d64be4088481b80de01ac40d89190ade3a5c7aa4919825e246240dc06b1d2e3e72181c13310360c0c1bc481b9036009276bc48110453b0e347929d0cad227e099837906ee49ac25483c9113e) (ReplayFast.packedGroup 6 0x15842b385fb0a864bac164834704265352ad8c5d9069a463a5cdc4e7173556be49985d90ac2159c2a092eb073a016ca7555ad859a0a1aad5c4531a1556a61ce85410ac1569e166827f2b4b0d4c154c2a9048d2c8e5918b1f0a324d12ad1d2c70bc55686166918e8f3b4c9c3bb944d178a2f645d3879d176d567ea1a800eab3b18bc2b2559b8b9a5312a68c51329a1566694b94d0ab2f18ac34255958a32146c6644b7596ee2f5c0ed8cec96e72dd42f08b72aa5b3a6ca965593852a564aac5d4610fc21cd419d824b260d561615682129267561449985d92b1601540fa85430abd564e18693e2ab230ac42f84b1d8a362c7276cced9170d563e192833cab1b5624a6b51df9f3e477c90187832371561605789330bb256142b3558b926652a291bd20b24661a3491b4721864a1c82ac4ce130e75561e5498a88968f167c5a3558584ea463aac1d4631b155606567846f15bd076e11881daaaff193caad8634aafb31e42e68cbeaaf7146c5e655798b52167c5d0557798d2167c5684f6583d24d72755cf651e7a3aac89e52a79db2327461c8b15254e33c25cdc4ef173555d60f4944caae730541928bc2aae30c04ab7c11f0c6955a60698336aac739cc2fe4ed99a0608c45f5493380ae3b6449995689527558c2d48a92aadb49b493d9284aad70c9435355699db254146cc4a938b3a2a4aab3cb4b2ac72e042d08a969ee33dc4761555b85b6558aa9fc06f01b654faa82c0570f853dc6a828f7116472c8c2f08b24a66b4cd45c35505aa0a2ce2a9ad53509a52dbe5bc851716dd3d96aad8f64aac70b7401a4ed99db209d405785d9231d46962f885fea31f558c3004f6da3da3dec10d91a49eaf3db48c782271ead3db610e821f1ed955961578212aac711ec23085faa53b18fc94e4ec38c7e3b0a93ec46f0a693b6602b8ed88807518420187df0e6649f429655618b9a2fa2aafc47b0bf949f6333863f24fa0c946b393dd08de17345d153dda7ba2ecaaaecbe70bc22f8a386c5cd0e19556e11082151e9d3b6618e85d90c72158431485411db1271620090cc9283250428b892c937726ec4e255599ef247a410d91a0aaab144c94b8035026a12c294ad295162a31bc2d08d00a52b2ba494a83791606167c67552958efe1cbc39387df2529312eaaa84e71895555ea268bc497df18cc17e44e597de2fe42728c1497df139c5f7555598de13946605553940e553e28b89feaa9b146c28c8af09ecb461c7558f64aa97016c09e4bbb9772148c5dd55438c9a550aaa3c117023218d2aa2c12f2791550e16e82fcaa6354c48c3821f1ec953ae99b819c83b7513419281da97132e245c88b8b29d62e32aa0c1bd03391c86390944caa7f01b419b82faaa7b190c642553b86125352a9cc64119b154c610e82271e9d4d169a28ee0938b271460a49bb937613544dd84ed13794fc627393f09377303427189ba89a754c427484d2938b308426b89c4a66b4cd45a644f589d613d44f35535aa6a13ac26a8b40aa6b2d7c26f8b3e988f139c62384df19491f4623e87d0aa63329c4f884e11891134e4ea84d313f954be20793c3257d54b63228cd6aa1f1194a8754af8c8e52baa95c64f0b19548e1c195228a17142c3f355299e521a42a92ce810edd548e1c08c40aa3b136c27989f6a73f139c9cf53e382164f8a4ccc4db09e62662950c6692541525ea4b8554942b151450a54af8f024a6c242852309924c540a194aeaa13174ca84522d8eee5152430c63f10c136c69168db0aa1307bc34d87598eb24bf417282df024e184ca8484b4aa37136c27989f4aa3319a43e047118e221ceaa8bc5d30b962e0aa8ac0ef08e9544e0778291268d54463c087d49b7b13dc62e4d63a73236f221fcd63087d543e050952ca85b07bca1652a783d20adc9534da189ba3684948550d89d204bc9c8c69b261e1de49c8550b825e164aa84c3750ab11a5634a852e8117146404555078a32146c4fa55058bc22cdaa2fc66928bd38369168e0c8dc71b8c3d055038cd619a4670550181f2069aa7fc33d29fb249417053f385ca1e3699386dc8b7f1e342df4b59a7e62d62a7dc60102c2102aa7cc669259e36f2a7bc12f25c153ce2af805d03e94a7632b929d0d2153c636794558f321fe4a2a450ba616142aa77c5171c5153b600e802f027953ae1be846f09ca4c6c1bc54e98f161de41bc54558c8e146ca2a4e0380ae06926fbc12f1bee380aa62c46f2989539e71e855ea9cb1914628540f825e503aa71c375253d53860978e02a9bb17647cc470d89021064272837d08de126421f870d0ef553061ba94a98bb2159a9fcc5d927f14bce979865696c752a42ea85cd16c552a663a85cf169d1f260d087c903493b5e1be8c6896a73b5c5a9495b8c7214fc4ad53138cd252a26b8cd710e4e4c4c16f4b53a98217342e78b5295d32ba42ce859f15892cce28c8b3295d331142d48ae8a9b719ac3348cac989713bc62554d989e627caa6bc2b706752fbe2778beea58f4b1c4e589f109ba329aa6ad40505f5534e2379370a9a3140425749a1934213745b649cb89e6136c27789caa99f033c0de8afea99b06f40d1441d834210740d254cb8cd619a46764d718fc235c2989c60f0c12354a950c7e726164a8272ad31305c11cae3958e54a99353242e685cf16b953265c285d51935531e26d84ef18ad4dc628b93712521)) (q (ReplayFast.packedGroup 6 0x4bb297fc64f03fa18c4182471f8bba1c7c2b252eb8bb24a9e1c98e44a52b0774123526b8b0e5592745c2911d15393e2e58e4e815b039c056479d8bba1e721a8c31b06a1096e93582598cde096412d94a4a4d71b3c34d873b25fa527c19f521380b60e728a5c1012875443699792ff28ad3dd616b8e21825638827b8d4fd2b1d3b5ea0e85f89d37413c7ba815121350b161438285058a091a720c05700b606726b5c09d0136452a618d46719b92e263128627024903c60789400970315041c8855e96eb56a42b34b5381ae4d5a499c63f2a5916162c2863488071f5c5a98b6283fb193c2c84027880617645ba8f9903e2009c75d83990722144c18e81fd1266533c1848b81095a54fcaaa4b81863a069c73a81bd0f3e0b3c2ff84d305051246248933696eb24cc0fe8403063a009c5c0830916ea07c40f98513299e54fcacc4b8183fa2e04184953e970307f4201831d004e533c2ec89330a260e443ce8399006a04d40d281a702360c245c080df058e1e7c141818b0bfd2e0619b821305f51e762a181f10ac1139651284d30b19077e0ef824689a717bc1234027880617642698f9903e207cc75d81fd12660c74975954b073a009c0168b811ad635f2269c1fd0612100c18e89330bb2140c61881e303e607c45b58b8917020ad46e58e411d36134c3ce863f09ca56ccab58b9a9d3748948ce8fff1eea48d49098437043e0f945614e418856501c0188dad1ad52e2661881f1063a1764975954b1ad62e0416782c7171130c618e8c309ad739d4a754c4ba80e003a618c5d9166e2ba62a1865c8f3b312c3ce87d70cae1964a408641252a3b5c5744b8988f617c42fc4b818506091c06980df0556557a272c4e51b161f5c993944d172214645c44b758bb20a141438565058e150c1234b479d3654e259bc285050e0b1c12347cd8a361e9a395d4e91c8110a61188d6a880710a475d85d91f32078c20181fd06ea4c4c4e594c3166e1cac3e64b31864a4e54a264a8f85e618d23ffc23104bd10a62018429266a531c598442983fa10a44e584028f9b30e45c38b1517d63b6415b81e9151e55d22e1c5a9249110a6a6187ff0f9a199c61a8c31172a302461382310bc210642e140c58a4e03142144b3383d25632201c1fd1666100c2ec8f9903c62d1c9538b86968f53246b84b3388062324a648b3316ea2e1a599d4c911922ccc5a3924896eb2c545f581e90f292cce9898d530c822c3c0f48d7096632c5464e8beb03d21754549c66d0f292326335866d17b1100e0fe85d908063aec7cc837503c6199c54994c3166e1cae5ba872b29862d2c5c18b5b164e4434237841911912a4e3338d8b0c7e1f5c9938a93289a354c595c5d50b9e2eca549cd8b0fae4c9ca268b25287a2c62201c66703fa100c3ff8b3729861f3633387cd0cce2f9c5558bb517ae07a420c8b8088072cac0fe85d91b161f5c9938a9324d6100c59885671647078ca264a9395262c8c5998f709657199c0fe837516561ffc59b94c30cce1cae39587cd8f9a0c94a6b82d72a1d1cae5f38bb517ae10643954b2b86ea07f46c587e10e6a1f5c369932716562c8c2018b31064a0ceca2693ef8496220a598d57915522a9c54d85cf2969100e6c587d7264e100c598832529e65132598cb3116e714645d64b2395263dc45918325253a14645b94b2b9b161f743858b2b24d749ac2ea85cf180d2cae5498b2a8e572e945da846f0baa1caa59bcb9516763024a66944d0baa4b32598c5d5271d2cb6115888296572cb45958b37251e2cc25f1d56903791ffeab387fe97032e042e787e70d361c1c97e93f7289a2f8a5c0cb1117ce0c94ac647ff964e2cec54b8b8117060c94322853d0bc21a443fc87fb0ffe4c9c3ae8735289a4fbc2bc550f95562c441928310a99b07a455f51c788de36a28acce730bfd452e06794cc9ff70284ad84b47953216a45a6491b8bb2246a549ca93168e561a7f3cfe7238e3fec12791589fe72efc2f08bc09fcf3f9c12582551fe53f9e7f3824d229553ce32c87e10e6a1f5494d932d29ae562c28c8aa2a84b013c5b553d3819e035c169536b8b521674587451181be1442623c05116d5246e8c78e730bf519762ec85608a23035416941fd86360ce449985d90c72311c289868503fa092416695ad26ce0a0c0f981f1001e2894123953327662dac20992e527a60a2432e93370a4e106c34f84591b5e50940e593a483fb18e42ec831b0a261a149d681b5011a10a4a798527018a003c9b5891b286903160fe80c5049a1442a79c5d905924d84007950f2aa217e2435c04510d54eb618d848c988f0c6c49985d90c7256bc623868529e60b349b38283001e4ecc9d654f3a9e6140cac982cb0bc6149c2149535049a1444ad0c1d10489564e34395a2a9e70c6c0d181a7288e1d7a623d5a5036a311c2ec95a0988f56940da85d9231e5694ad78189032a05ec1a683472626311c19c94f2988f54d426984e7188e2e6aa79c8a90a06564a0e9c63103a653caac9d0df239a413cac9920aab4b56bc18d89330bb256dc16681f12b4a0a0a623c1e3056a311c5b195bb84624a92adcc0d301be557aadbd5af1a7636b4ad78d3b126653aa69dc02f1a7556d602e855e891b12340d155b186ca00d2ad7d5af036a56c2ad9c4e715d156c62ec95b11f3256cc2b08567231e150c97583472aca5352ad9c5d91f32) (q (ReplayFast.packedGroup 6 0xfd475251438a7237a289ac1d10ae1449e2e5945e94cf18dc31d89f10256299a88ac12f14cd425e88a86370c76425c65351158c6e139c09789fca1f711e430050c18bde452a84ec5ef0bf5425e31c863b194216945715083aa0e554a836c64f06090c5e16b8231062d41960f69386a0b702bc1434d078c760c746835047860255c4a02501d83de1fda3a7c74f25f11fce00e87f29ff707b43fb4fd18bba15827a3c6390f7e177468d48119fa220447a34fd19fa2086c10b915c9fa3450c11091909e17018c03280691e153dde11182151eb122fe0758227117d3cce33f8681034534d60e78d349d2314647704e878cfe1a0c14146a58a261a92078c35b08423a1c1c3404b809603c2590c0550f852a1659081ed15090d96acf8365001d395631f8db89c43016c2574e07890a381a68ac0530f85323e28984b497df027c155914a96af18945f74241837e09025a8c0e500fd2d3e155824692eb0c345e1496788be0f124afc37f0605256602794aa925b00f44964081844e02024a9c21305e207624a5c039015125069658d34925b088403d4927843e15bc34c492187ea51e2487c35d08a20ec2479c03900f9236600d88d891e3025c04a8fd091b300c41cf48d5812e0a2c1259348917f0a2c16048af81fa3452448c04f03f607d4446c5dd0abd2176026813c907b118c1b581788dfb15b474887030dfa16b234ec00d00261a722f4c5cf0bd1067e2ed819e8fef1fdca4c8654906f03ac8e0807e905b145c297480796a2201c5ad8a8b0b3e16942d48b5716aa2cf475d837507262d3c2608b5c904f112423a480796a2201c5a78995025e4f245ae4807900e2a2c27b868b26622d5c31286230b3636445aa4807967a201c54585a10d162d5a403cb3d0282196c4038b571516169c5aa880f8a7e537475d933f00ba52cc10781f4900f2cf42d08a8a8fef1814a4b47ef8c82178434747ed8efe1ddc39a8799067e323c29a46a5a52e12ba34bc7272899165618c94a28ae301747fd44c189aa4cbc6c5434188a6113422d9278862733dc2e88c988533018ca904203813e026c13e8866809310bc02441c788a20d741d7414b86821a120a2c1b10fdd04ce189873a8213515c6f9885281bb03ac03f406189b60096a3183e8802f01840848017004a133c1f487df0e661f5c993865109fa14049ac889111b22564a26957503da22bc4a58075872601b62ee8e4480c301840848017004a133c1f487d7264e190c32884fd0a0201b4448883d11b219b416b8e1f289a55d447d812703c607b4457885d1296144c1c985dd2b3a23ca036c4cf07d21f5494d864300e201bc03686670a361b24761831f0bbe0c1416a880f00e9036e0a882e080eb01c4037806d2356420c2b884c10c2d00960848017125a03742679582802f005c0128926802f005c06d806100de01b40358025272a052c03a8133028a3c4c841909d069a223410d9096828b01d4037806b02a23ddc1a6888d1eae3e8a099c07512ce191c038806f00da416c8238133068a0514182407580da01d20a5c0d100da06f403ac82d20760544836402581ba009200bc1090046005c09e814b272a13dc03a414b824e0184038806f00da00944b3864711aa515c38e929b0d921a3c18f85df060a18c42ca8953289e257a0a2c07100de18c446a94570e3a4a6c34785df0aea16544a9413392ce01bc03682fb06020c7c16a8e550d91036e41b80db004904260a2807100de01b434b86670d4a18fc3f68d8b0faa4a6c099851b0d9243ec93491b92182407414c84c1040604240d781510292071c3fb41338d4a1a5c3f6814501ba04cc038806f00da01ac93491b921823e7c8328ec310c2080c22c83b5021206bc0a8875125a6052a3f6c90f0d4b1a5c35288070a3613743f6480780c2201a352c697028a01843528807a602249a352c07100da146c01290fb218240740a888368d2f018434b414580c2051434bc92d0d2e1a9498089668d4b24b41f487df0e660374297469789ba20f20a2c0dd004a0514493863f024e22fc4138e1e828b03740a290fb004a03440378697106e13748dc9135037a0d3435292028d2f01c4036909d246612f490e414589b6191ca2040618c9a01844878061028a249a31ecf292b1d051626e883680c301840a2802501a206f41849114828b19349ca80dd02890eae077833e828b0514030865100de008c430831f2a750516496806101a206f431e807100de01b4035864f12b223c4403883d026641b488191271e6625d40a2856f0756054410d80eb0d2e5252030c92101ba018431e94409243243c03043138da60c4a487c4db104f13cc413431385ae0c4a47dc4f31c4123ce25a8393121e252c2e88ec6900b17449c742038aea4ce20a3c3cf24a103764a0851b0a32248203ac13300e9036e41e851b104d0186326806080eb23cc28d88fa80c301bc036892701b601849ab907c80c3036c446883700da01ac0308f07043e427a030c927100a01c40358061028a051c3278953272a08041018f7700ea487206dc88d00de01ac06d9395237e3d5c1a6910281b7037406d80710c9e254c9ca85f1101d0eb628992f680eb0eac1d6807700e94fde1c9929ea72b259c28d8926a59f4b3c181535780e201bc8cb84c5233d347e0a88f348d2f00f434b8d1e9aef35dc03f4279968609e299ac5db059a17ea997c7d70eee) (ReplayFast.packedGroup 6 0x20bc8a7915521ae454c7f1914704260bbc175845106ba0f6c072856920e245441d881a9052a1a8a0dbc879044a089c326932301ae033c00c809f0056027432f822f036e0b4c0fa882f21ae451c175830d22a106de32680cf063a06dc414827326020894113944d0e4a1cbc4218019005204e4980809b013a23a41ed8825025640ba414c0cf036e4c04112944d0e4a1cbc4148843901201e442184f710963a544244829803200a409c93010136027447483db1102209640e84f7105237f44298824910304ac814422f844a089c0678029003208bc18e8815027206dc420812b205e09cc814422f844a089c03180d7019e028404d80910032027c015809d05a607d441790d722a63f8c8a3915505de0bac228835d01ca00e4838915111a606a4086889b052a08bc9b14879a64621e406b833690f34c8c437866d0c9a033c014801905ae2524093813905c2533c39381bd0d020c7498088670ce221e42e9888092932034067809b013a2524aa0883e9293033c04f809d02f604ac0db901f205a23761869032905f035c067801900560b4c0fa84ff843e089c112913a884b235c4478203044a089c21288ef2b120cfa212c963084a173c6f688ac884b258c3368ded2b7622b2114c66d286d080e06b802b040608a427f8213084a255c4a78203045213fc2128957111e235c4b1802b01ae084c04f894911ba08c47bb88ad1bda2572212c5d900520064991864d084a1804980940b0e0a20bc43cc09b00520064015809d033a22dc3af813d095a159a432c56f1f2113fe11480d7019e00a400c84ff2646193421282d328fa1c1445b882f8272219442a882f02563bb2432c019005204e401580d7042621e44328894916f0c7457f4865813600a400c809d266204f40ce88791bfa2124084884a8e0b38c446788d310de20542d088b72662230c45e88b90b9a504227fc8d709fe0c2444782b5045213fc47780d70e0a255c0158213013a29948cb90dd04320c34432944c94cb036406b856b0ade17c48d148798136027443c8edb11d1253e067809b0032027496087af033a216c474856f1bde40ac0be8fda8e0b08a44ab802b01ae084c067809b0032027c04e894925821ebc6f1819d10b513fe114895712c600ac06b8213019e006404f8ded11ae22b411892bf129108a61018019005653740fa820329ba078c29f81fd09fe0ad421281ff129e223c1148705264e513446b494fa9ba09cc6f68a310bea3aec29f81fd0c9e15a406c80a10136024401680290032027c04e865f05d60b9cacf895b28fa52e457f813d1bfa3bd476e8ef11dee3be47758efb03560a54228835d02c513fe212864f0c72033c04d8029013e176475d94dd03c637c47438ded050619dc18e895d0cbe529c17384ff12b652e44a7495d91ae25a439088ee929f37f477649499ebe15bc7a548eba5723ff2474d2a9206923767b4856f1e99225641f88550b42210a442c62720b921ce7d685511f71080e21282028ec3096c4564425819e006495f42038406035c212895712ba233c991833711d60c9406b80190056084c44281fb1ea2086479f442584063b942b784250b36223c06b802b26460cdc109889510de21cc7a8442581ae00ac4a4894f119a4c8c19b88e9064a084c7a843a19d9a3cda101c3a104063b9406b842526460cda212c0a1127a258c49584c51f2a106448543a18406028404f809d07423c747b08f031ec614143b043a1884a0e823b0c64f05da197c49e4425805250121d0c5691dca028404d802d003202747808edf1e263c342828457035a0d74212829705163c5c78288dd083e1d843b193d50dd20edc1d88e6f09720f241e68ee91e223c2425683a091bb0284786809b1dbe10cc2fa8f0e884b0284786835d013a3c0422b850501363b7c2b4809114ca109420f88dd237129960d6845702c63c3c3b0876327aa1ba41db83b11cde12e41e68ee91e22371478448dd8c960284786809b1dbe00b400c84371e120e7c99883a28407080c79c416380d203a40b14203a646033c00c802b03f6080c46e8873119a21bc0f681bd1e4921ce00c802b03f6027c04e832511d2299443948dd803200ac0fd809f013a253c46e889514cb07b478d4203803200ac0fd809f01363b8c7ae8f3f049e2994101886e94cb3cfc1118f6728fa3caa101c88110e6080c2a782b514c93ce604e809f11ae252400c802b111e07ec0f68f3f1e373c6c1868f389dcb46ac04d8019013e00ac99181fb1e823b9413e947d1e5d3b9604d8ee5013e3d7c12793d310ce088c7b451b99216106449e51ab92d23e3428d892aa32316940f6937b28c1425e2ed85ae9ff719a4757c5cd0d9d36e67278db90f5618249a84d298b4a3fea692c5dd07324d3a07ac0f526213476a94958e9a2f0c94099958e9a23119c5064d0d8f46341675786130aad299e2e887f693cf4f642c642098382085c1044975996e07b457646c18c260b7a096c9e7212e13cc0ab812714ce04bc09691910d8225d2261c4c303f525d633d867d1a22069a360c3390c7618dc31c8cb715da07b48d58d251a2e0d141a68d290d82061c9be8d0d12ea3472360cd21051e18e431d8637196e2bb40f68d1703ee09240bd8d0501ce02a49d186c0a3570b2c70451918c6e0c246e888971a49299e0978a669a230d8468849e78c6e27f431d84e713cd40762e9901ca2bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b44105484786d235ca421cfb505de3e9a406cfa70daf4d2c7d445ab8ade3f1214bcfb11f5a3ecc13e824b04462a42024c359101a112c01685ab0cca15447d980ef052e15bc7d782af108611947de88110dae0122421c0f900d60382420c2230cca3eca1d8c0ed00fd0a5e14b83b08ccb3e2c7da45ab907e3f043328fb906b220347e3800d0ad625547d9875302c21b9443985ab0ca235bc7da483f81f20e9c23584cf107e1024046483f80a24b02406c3d507a20f2c76e876d9f8219947dc474785de3ed22d6c56b1f7221cc1e68955052f50bc2d64239852e08e23a0c2eb1f6917a604b92ee8a3b08747e244178ada20341dac00100162d22009cfa71b6a4d4a006c741001a004c745400d801a004e11382231dba3eb41658faa801b1d042b583d3052203bc22580691a7e0af400683b10ea64f5437286eb0b5a16c469385eb0bd251a43f387f90e0e35549ed83290a424cb2006c29101de1d0415e856b07a6112c034800d00260ed43a993d50dca1bac9ed85b10bd617a419485210ed9004e006829101de1d0415e856b089601a400987c527b617ac2f4851d0c8e0ca43c7401386b23ee40098007052203bc3a082bd049215ac1e986b128561d1c03f82070b5a3b747d7854b00a2105c7d6824b0d763ec23a0c56b07a60a4422587190e2a4f543a083b50bd6146c7e1483b9f8a08640b08fac906b535c49294b6905f174c2e88b5c90572bbc1928a9e9053303c1928bbc904f30540988a4c904b2094095812f145d20964cb813112d520864109147051e4522410c28b052a4542078c42f01e120661ac89548edf39dc23ac6370c7613f2210c4750ede3a04210481580ba0e8a09fc05b027d20462178826901b0a6c10f9536901318dc1668309059e0b340de8dd0900f18e431b863b09a2136c4ba480388ce05e23caccd70b4a2bd23b0d47b08e91c1636191652342085c7bc46c38d86087c10c8f3c8d8744f41128f4e8d4754c4aac45d79d0a3b2c79a45bf915e0e822a7c219043e3d2227fc4ff21e2087c79244ff844a086479343a19022153c27f83a08b6f2a1c55c454f9022088c11282191e99138e2e88c3a8873191ca7244298ba21b3a1ecc3d90a5d10961ea83cb1f0d023e07d808e865703ec0464311a97213ea169c05b022604f2142cf9b07b6498a133c5cd2541094e27384db122d02467158922805b0a140148019012205ec09c826706220244095802d003200a40bd8139050a099c1958de3019e026c16993431f56094c21c84250bae1b0c3b392bf1dd9109600c802b0a96153c0fd902885a704ac169802c865700b427983119056208420c883484cf028404d809d04ce4342048c285005a026c04e83110656067445b81271c62109440a82d701224c3a212c02d09e60c42195c80909c6212a188c285005a026c04e8311065606744278859108e19ac2e68d7128a6078ca6e885486570a1401680290032049c09c88b706550c46142809b013a0c440ce88b7024e00b4195c09126850c4601688510b4a20fa169c2d31bc616dc9a142d38142026c04e826720490ae60959342850b0a1406781bd1bda0242142c0cf037a37b4015801903ea0a1471881b9063600b415c8e0f05a616943ca88cc85a71e5443742b99c6218e42ec856129ba18a43428513057221fc406886f10f60b5c6fb42b9805a167c0f48795119d0a1601688670b4a167c45294dd114d08be04d809f1269024648288ab100d00b6016893d005a033c04d809d0cd60a1442d8091045e23bc0de819d1f9e049c45b8760845f37b401688d7012222b44b181698b9e10a2048c02d050a235c42d866b0136027416b8091033a2bfc45b8127063622b447794ff04b608ba048c0cf037a37b415c802d11ae22b411885cf05ae05a4335883b1006028404d8091013e25a428c8311262e38a48ec8ff5065603a4219844909e2021a15cc02d12c50a1601680cf02f606e4142817b107600a400c809d027204ac80f42859076033c0bd81b9050a00a400c8505027204ac81d428582f6028404d802900320274868813904cd035e20c85cd0b7e1422016c0d701b200b40bc80d9005a035c96c93230c964cc406781bd0136027400c8029027a06746fe80a10d460a1416982d7084a0ae44694285819e06f400c8029027a026c04e819d1bfa35a414282d7118622f4a0888148d47239440c88e11d6e22d2169c09b013a0064014813d033a37f41708725264e1bd439d82d3084b202442588491d6e2102169c0a11bc605fc81b833d0b6e0c3446942b99bc616dc81b4285819e06f404d809d003200a409e819d1bfa4c3a117c09b013e02747e7830d1fb9080e16b8f70836f0f6c15c40d78406004406b80cf013600a400c809f00561094991864d10f2087c11281b7045e387444f85af050a197c98081fb28fa2bfc09c82d30d4637f481546a390f2087c3269323019e035c0db822f1c3a197c008947d15fe00640148139044a227c2d793010056027c04d828503f60b4c6f78e990e0a027427b889511d205941ed88f485a700640148aff0272133c06b80a101360244015809d04260bbc175856914623aec2fa8375095237f416986a3104a3ea48129021204e408c80a845106ba06bc14a8162904b2374351c09f20590b4e97088bc845f21e499180cf01ae0b4c112822700c6028404d80910032027c015809d03ea) (ReplayFast.packedGroup 6 0x13141498107054a1bf4a09826d806202641db8fbc8093012441f80771f4e06c40408fbb098a0a4c10d85ab04d90ede232943484db351434e83b6804702047dd80771f4e041c011802901c6105c0708fbf08ba3f0c3b98fbc839304840918388810301dc7d380650526041c0188081088e118c22f8fc31f7a3efc0d88099082e141ca0986f909763f040e483c307920fdc4088fb8839302047e180771f4e111c0d8845f1f7e105c083829308c63ef404c941300ca4acc37584671f8e15a428d85ea810300c496c80770792116496986b3052e3b7436c8faf03923ecc0408db507ee05ce0b98fb8810320fc0408fc4839300bc0e482a104d91b6614b8edd08b24b4c35986d9046a0f2414987470fd63ecc05f81c88fd70f2414988810dfe01fa3a3c21b01ba1bfe002820488b301dc7d3845903623f0a22cc6ff1f6e0f2403b8fa70526041c01880230052052414b81791dba15a46da83fb1f563efc7e283bf082e212c22c46ff879201dc7d38293020e00c40d7814902f215a414b8edd1b6a0fec7df8fc51096105c0e4845988b23ebc2b1c5870bfd116610f83b50d41072603b8fa700ca0a4c083803108b20a9415082a3053e3f1c7d78fb71f6206bc04b81c927b6105c7df92d907f63f142b68e67046a0ff436c8edd1b6a348a28ec6ff1ccd11660118029047a0382136c26d1f8e161c109423d81fe3eaa0e4d42b0fd6399a0e2cedd02e734ac7e24077806201dc7e381c510b605cc03b8fc7055e3ebc0e482ab1f62006c06982a51f6615cc10d8562839305cc03b8fc7055e3ebc033811b1f520a947d9883f116a037c04a8293006250ac46793da838b05cc03b8fc7055e3ebc1558fb1054a3ecc41f82b11f6e037c08d8fa9023e04746a08d3d0ad234247dd8fc5043a237203bc1730a3a3ecc14f82a11f623ebc11e86fb00ee15a4971883b11023b7203bc23d0df605cc28e8fb305423ebc033811b1f520a8c7db829f1f620c340e288b5012a0a4c22c931d0e8e3eec2ba81c910763b7403b89ae8e8f05cc06f803102f108f608d8fa902e614747d982a31f6e0a7c7d8830d05423ebc0e280df052600c49f4823d0b76233228ec51d0e8e3eba28ec51d107e3f0c22d88b685370a6c7e248b7809222d408d8fa9012a0a4c0b980df006222dc7dd85750d4122de0bc92d90ad20f24a9b48b582363ea40d68fc28ec73ef42b4883c886323147e2417382e63edc1768fb482e7046c7d48107005e10c43b186e9116a11940b98fc2916b10c437e811b1f521d1c7d7811f023a00a40178d411a7a22dc2b48d091f763f1446288b511bb06ac14980310bd2233e22888cda86a3ef2462c21d043e3ecc4288edc916f17c421841739f7a05cc18688b490b7200c7dd476388621bf408d8fa903561d1c7d78067012a047c08e82931a8234f41978763089611247dd8fbd1a1220f23b1c43102363ea40d5809505261d1c7d780670dfa0cbc0148023088e216407046fd804600a4071841701c211847df443182363ea40d58107004600a40178fc70dfa038c20b80e11f7e117c22e8fbb1f863ef4282885b0ec610c445ac2471f61216e20b8fbf1f8611747de85050dd205bc0bd92dd1f551bf67e386fd02363ea404a829303561d1c7d7806708b24acc11a885b115b15b47e2485b8e8e3ebc01782471cce3ec222cc45908aa216a37ec64f0ad23f1c08d8fa903561d1c7d78067023e0474149801b005e350469e86350a7e091c7d881c5061a1bf43be823d049216ec7de88ad0bd207e47d681eb1f861a345ef48ad8062111ca1a46fd812a0a4c9f4931d0b13116422a86fd1f750e262c085890c6905360a692d5038d0a4e1498289005e091c7d88295071116162bf858485273ebc1498fb1051200bc123480d836206b4406426d889e116422a8fbf1f763ef4050826c91570fac7e248a79f6e1b5e0d78fa703561b5a06ec21b01b9229616e811f151d226e152943a912b03f40464881843e3f1220bc0ed00910f2e1e588fe8537087c14d841690ff0daca1a487b8cfe1802439c58710830fec4b3483f81d601267d580491db91db614882c08e07116422784551f763efc7de870187f61a22140c071005a03846d38289055a0a8c7d88faf1f66071414082070e061c0446285bb0dfb4b947de45ad81da0a622b1d2bf1db912f62c3880287131d047db42979f56012637e83891f760a5c7e280491f8220fc7df933d1f720d647da82cb258221cc00e82ef1f4e12f42b195650b5a3f1a2b1c56315e51bf67e282cb10823eb21c4c2971f8a03e41c48fb5059602347d683ff04463ecc1a682f126020c22332c2af1a210e267e180491f8203e42958fbf07fa09ea14bcfaf1f8a03e414b8fc707123ecc0b0808d257e3eb41e48051043219921c4c3891f763f1410e80f9011a0b2c1e483f91f5a199643986fc852f3ebc7e280f90cca3ecc1c48fbb10f6023416583f910e652a414b43899f8a08740248fc1107e3efc99e8fb906b20f5c2b7828d01f24afc16580371f5a21cc0e0838880933f1407c88af011a0b2c7df83ff1f5a3eec024883f0ed921ee23380f900d6027c15580e0850300b42b7856d1f760a047e348798012002c865486790ce3e9a437c11d2add219e17c8fb68da31b4403f485b9f7a20f47dd48599b663eaa42ac02d1f89214603580fb01c1213e04b829527b5212e2268fc29093)) (q (ReplayFast.packedGroup 6 0x8d618e81a0840b38642ab41d782564c3a0e2c5db0c0106fe018801f027106c6097812b14c5059e279816682e7145c6d0416f8d020d3a0b3c4dd09d2329a0a7c51b198905160a289f109a227f20a6ce9b029a405c0ab8f06829b05540a98ef2828b139c95d40dd93b2139c4f140d18c4a18cc17f40b3859a0d3a037c5cd083210fc703401380de004a040c1311d66128203dc5dd0ac901de23f8383093101c699e81610c0101ae07b80b2809318c431182fc80470ac4070400d80d61014aaa400986360d4a003c44d01d210cc282816f0dda1ba40a786bf083e001c05540058f86007c9eb4003898a4182000cfab000603fc7d98001051e3edc14687411f5d0006000884b00ed00060028faf0e820002002c00d000a3eb40e087e3000a3eb414b8edd007a0034024800301c6035403d8db51f5636cc0b3845900123ee2002c00d0006034414b8edd00463eac6d980710d5a059c7dc8005046a020404b80991f6244d47de4081800601247d380e31cda3f0a002c00d00060a5c76e8fab1b6601c435681671f72017410282971dba059c7dc800301a2033c01181bf000a00d422c83631f7501c600082971dba01247d38fab001a000c07180630046350469e937300e21d0c0d482050ae63ea40df8fb102ee08fc135818904de1a12038c00b0409003600180d501a6033c21840099a723eea000cfb7000600347d7807101023ee442c8023012e3ec40eb80991f7a000c06885711f5a002400080491f4e06bc07180d5052e3b741498fb301ba36d40a686ad271634e47dd81451f85053614b8edd0442000c07188ab00fd03760a48b71125902060018081047a3eca040c07101323ef404b8fb10006038c14b8edd01021ad49d08fc5044e0af412492ac81030a5c0e2407180923e9c0d7800301c60a5c76e80630e861ab403b829300e205cc7d9407790b2000a038c0491f4e06bc14b8edd0006038c06880cf0046350469e82931f663ed417382f100263eb401e822111560a62009c1cf108d00360248fa71f6e06bc00180e3052e3b7400688811e3100360248fa71f6e06bc00180e301aa0a5c76e8db51f5636cc07f8fb3043600347dc8d391f760f54040800100161f8c06e400d807e059c1f082990d5a002c3ed4003800620347e14003801a3efc009814d1f76141c0018faf051a0a5c76e821b107e01c47dc803f07c20a641da80990ec501c611d8fb1013e004c0a68fbb00e2141c0018faf051a0a5c76e821b107e018c1b1807727b602647de846301c20aac7e381b10ad20ed4140c3c90d1106c60018faf115a110203bc14d1f7601dc96c8077029a3eec2318fbd01320f0c2b481b08477004c28380031f5e0a5c76e821b107e28aa03bc2971dba141c0018faf079201da0b3c03f07c20ec2006c013029a3eec038850700063ebc14682971dba086c41f806308be00347e2802d01c20aac7d8809702ce4f6c2f486b10ad234ac95b8fb882cf00340a68fbb00e2117c7e2802d01c20ac4453400d82ce05347dd823b001a3ef47e3814d1f76117c0388281114e369c7d885bb00063ebc0098507051a0a5c76e821b0e1e4b8a140c00d1f7a02640d8814d1f76059c11dc56912cd06c6009850700063ebc14682971dba086c41f86a082cf3f1c0a68fbb08be004c28380031f5e0a3414b8edd043620fc1e4807705363f1438c87c50ada0a043b685eb06523eda006c14d0019004e7e1850700063ebc146883f052e3b7410d804902ce004c7db814d1f7601c4226845b08a63efc7e38fbd05624eaa0b3c14d1f7601c43818fc71f8611342298fbf1f7a0fec9d585ef128d05360b380c90299059e0018faf0b560a5c76e850704360a3441f84171f89053628380031f5e0a3414b8edd043620fc0a685691f8a105c22b8fc2829b141c0018faf052e3b747e2856f08821e147e1408180c64f6c14c942b0dfd000e00182af0a0e39ac0018507052e3b740a68289054e3ec41568fb7107e02040b3871505823eac19c940a82cf025c41f82971dba018c36b874281030abc2c48fc6801b4b947dd400380de000c7df93ab1f7a02040068fba829b089c7e2408180063efc037845f010100360068fc281032154070400d80063efc0378fc50a0e0a5c76e802d01c211847e3856b052220340b3400380de141c15a82971dba3f14016822707d6038411d81b11f7600347e384651f863ef40408843098a05340e380030eaa1adc22c423b9f8a141c23582b50476158c7dd423b8ad20a5c76e8507044e20fc0068fc708ca3ef411d875327423eac0de8339117e0b0c7d882490d75141e1498fb288b30f541d84209841200f436841d983b2084a20bc3db0d310a4e7da8f8b1f5509b602892be83633ecc41f846708c63f1c7de8213039e075c7d68fb104461ed2040c1b10366219a03bc28d0d6250ac3a340139f4e06bc009404980465012017c1031135008e01880811f76008c22388ce80473f0c0248faf04da0ab403b8fa7036202047dd84c50526041c0119413012e28947d84023805e008a136c0491f5e00bc136883f1f660a84011c0230ad2084a136cfb701023eec08380771f4e06c42628293282609b47e3868d125d01260248fb301023eec20b8fc70aea116403b8fa7036213141498107004621e4a09445981023eec03b8fa7020e0a7c7d8851d0289105e0248fb300ee3e9c0d880811f76) (q (ReplayFast.packedGroup 6 0x925a3c4fb0d150426098810896733dcca4580b8961b17442e58c3e90eb04ac43a484390864be2582c5a50b2e2b2a547c843271122d609788b4925b4954926850521c9248e333866918d91df6624952318c508f611e939900ed1aa64968922849f1aa429a40438086093c0e180a928ee1df253ec20f2a5529de08193d890df21bca024a658ba228ea531c12f1c3d29862e68e0a94ab17746834a4d863a09fa521c5cd28d928ee335869a945f14e410246d78ba21b5a515c5d10a724b3a4f8c4ad2a95276602d8e02884b10944ec8cf30b4e319a4ecc5a10b36318a212cacf161216645864147884a3e740a39264884b36ec2128f8e932f4f3c170860f0c2a35e24bbc513096d25d6311862509ee36424b9c543039e15824b7c4330ecd25ae04e80e092bf4c142fd4957812602647ea4891a52e12d20a2c1670289114622890a508a642aa228c45708a242d20b8d36d02e110b602792bf01a6371c21681cf12ae15fc448495792be013c95f80d312ae371a4afc04f257e034c6e3842d039e1604448442d885a1574038495daaca17fa4abc1cf146207ea4aac04f03f510b6027842c827f3dbc09f856480ab01540fd494f81d6089c8e08d2a8aaf14e40f685569297146428b8c5692934e0c329493d89d2330249ad34b033924b64e584dd13a9233e2ee88cf0f3a38f2491c9cb13fa13c462a46278c4e18c42c64917aa2e2df42e78cf691ff166429c895e8aaf166c2ab48f5863a297c18c8a4d148219b45368a7f0b9a1b3c3fc8459150523ce095910c916b4c0426788b48f1b04aca2b878d11e313c4a4348ef92de17444b94831864a20c2272c51909c904ce099833c89eb1f6c27a48e185620cda418c33d10625182467c8cf0abd23762e8854e919f36140f98566919b1e74a7348c5948604c45e248bf836204c44f448b7879201fa45aceb31c0122b6456812b222922b64f8813112ed22ae55981ed181d229e81e8d1f20dd1e1616b81ed0f09226e0988dda9103139c5d448798c620b74a73486793d6172c4f748638b96326a42dcc110bc2304a42cca3f02622f02156c309055921566f982e289cb0c9443041dd8c62189c316863303ba1392263c4850a46131a425c643090a145c3299511098d01be28b846f00dd211eaca8cf090871744a24430f82020c3a06bc51301ad20fe3239428884b0f4c21247ff8b9e1ffa41dc5a520c9206622795148e2b086c6e0461d87f61c5214dc61d05350f2e22583ca818b4d9c062480d81365142405c0e511e5067e166819e8fd700e45a8474f8ca21d3a3a3c5db0e8d1f8e04988f08fb703dc69b410f8c5218842c586730bf20ff42459407021e17ea3e2c5db2b4d1ed616e9570858b0c64162478b8bb62cda3c2c5cb1c191db622795128ec71744a7c448d8cee12323a9c0eb1a5d1d3e31f8b468e8f0c64ad6474185b6523239ec5a316091c661b1836d09691c5622f879e8e1f3134381c51b18b91bfe0fb81fb03a23a1a37ec0f326311be602c931e8de309344a546ed879a2062375c1b30d1a218a374c5ed077a28c214dc6230c6218a414d46d9826e04d450a46d78706139c3a7450989e64bc429741a18daa512c39881a10a1110c621882868c171e8c72485d10c161b3a35fc47d0c5e538c24c46b38a36202a350c647110e50a234ec5db1a0d1a661098dcb0a86158234ac2d10bb243ea2f5c5db059a10c4ad645e988fa4d5406845c3a15a1cf434945bb89d214ba0f0c20f03c116ae323832504a23ca498a450b82ca142a2c4c63924e902ce18c80b28ae3172c2e98b38814f029c95182628ac7151c12344f5969e09f226fc4df09e90d260c983490375154ea0f8902855b0bfc18082ad03b1153e0f685078d9a19c438487270a0d14762e981ef1ba5141e360855489ff4e0c6c544a1809216321f4c4db07d1118e268807688b30c94364443f8922067221ad2fb001110c60fb81fb0bb6510a20bc63105ba0b6c71e929e876b316496c437381e602e20d0c42f086a1e9a029c1a300a6068215cc69b0c16154a119c5d10b9a33e20bfc11502ed035e0bf80d719be08cc06b8c850b9a4c4c26784f7238e315a06bc17f01ae12ac15c8c8d193a145c4f2812b207606ec1839050857308cc0bf82b906e610641da817314250ed627b817313ad0dce6de8cf0857308cc2e69313099e471a14dcc59078508ce0bf80d7099e326c6778d0309ee31b466e846f0a2e14cc3cc8a8d0d9605945f4417f82fe33bc50882330f361f6494c4233899e20b466e417f81ae08cc14d953d099e195c14d89e5191a133c3eb87df0de21ccc2978505025605fa14dc4190572281a119c0d706e60a6c8418a07046627fa1b9c29b0573173426782b886072b442d28c64853732346e48c8481af4c4c540829b14f614ec5308a77083219fc2678a6f090a145c9b8930d01ad0a6e1818a8314c229dc20c867f06e629549538a6f14fa121428b853d0536035a1b9c303150629842e684cf0b8628a2181ca6114ee106426784f714aa534c53742f18376444a161c5190d290af664585d516ed0a9e2328e70840b07b410282e48537136c32184852522145c3c587d90eb6194c2b584c6852f176c51d429386e610aa148c5d10b963222137c26f2386460c10b8fa484df153c7ad8225228909ae27f90f91e6a085c882423f8bb60b34300423d87060c0a11dc60b2555) (ReplayFast.packedGroup 6 0x15841cc8d1e83a718c40e942c9a84a311c2b340c585fa084cab282c901890e762ec89732aca4cd40fa43678a860c14ab28dcb0bf50d9631182f686770c2417841d383a61582180d28d005a02ce99a823f061e02ca17bc30105ee0bfa181c2a112a50be69b5957685ef25ccac242b38ca2017c2ec802d0c9e3aeca6e853f00ba14044e582b3170252cc107842d0bc63832159c65100be17640138ebb29ba272c28082b300ba193c1ce836716d60d8c2f18e9912b60b9c17842b39d76537402e853f0c9e15a42ec802d05662e04a59820f085a383401a949d09160d942dc81070c364b6417c85b50ee611a2159cebb29ba017432785d9073a0d9c27c92c706c63a6421685e312b60bd417380b303a505be2e6841927f501861c68cd680bf017c15982f702de018418142f780be0acc33382f7067505be0b7851b060505be28d816e83f300cc00f81f885ef165c2d285d115b50ace15982f686773b1c0b7430395e6167c66642f79616167c67a42b38b2e1694587416f8ca2165c3ca41638e7a2c1439e8c5f159103160b785fa80bf017c06282b302c62d6417b42b388ee11e415985db05f50b461688600818b017c11f80c485f700b45b8909d01c10ace016819b05f600b40cd84770c9e376c5b88d1104220acc2c6854704890bee23b802d1bb62dc42f7895e82c7058c16683190bb600742f580f7231d0bde181863f0cce272c6a94295863217aa0b1c2cd266a0c642ed8162818b031427984db13ee16944c140c78c9e031a0cdc3351bb5031e17e82ff0422031a0b1c4d300a903165ac8dc12626354a010c021018903460b2826680bf017c2f78337005a168c0b1865100be0bec184819b017a083c6e085df05ee2d7406883952786050c20584cf00e6195c14a87d50fbe1e0437085e902b6420a17bc64f0b46058c328805f0bda0bec0cd8309017a15fc6e085df05ee0bfc316833b099e195c14a87df0e663714416944519c907160168c4903890cee31d802d08124f0c1c68d2285ef18ec17b85850cea0d94a3284b485f700b42d1805f0bde376a0cdc6510b46058c02f8dc10bbe0c2431d864f005a0bf417d8b5705aa22140ee814326260e9c1dd8cc5072a066c19d84cf0cae0a543eb87d5264e1e042658dc501ae4ea219dc3951bc610420cdc3950bea0fec6d984b303363a1c0938b59261d017e2d1805f01be035423b947080bf19442d181631b820c2432784a1063e189c39485ff056a017c2c58df3099e195c3f087351b42218428d833b1b91017e328802d0bfe168c0b183090c4e0bd41078211021e18ec1dd8581071238341ca802d10a23124406841103ee129402f47298942168c0b186510612189c1088dfc8c4f193c2c6858f0c4e18bc18094050226380c39485fe9c074b241fa84b2894319442d18dc10612193c2508e031c16162c6f99313099e354c2e485f89c1b18ec5ae8d229c1700b432785a302c61944184810f0942380c1dd8581042217fc6e0863b10a23124406886f03ee0bfc16a8cc5072a104402f84cf2959380e3288309094208442d18dfd805a376a6f8c51b25e5378e02684b28943193c2504ddb88ee11e40704dc58a363b0a6dec4db15c5368619d8dc486af398420541638b46193c32884fd02c611dc2f683bd1b4237cc2c542959b7a372494e83251792169455041639b8219440a286570fc21cd43ea878109fa0c249198ddb2456113473b85a30ad200b46f88de303ba0bdc17a91cd2136482c04b8295035e37f405e840f2786486c1b08cc51ffe0d5c0b14dfd8bfe48dc15a833f1b89378e73c8e770c9e378c05e840927860da41d14de38c9e39e473b8df30c6a11f4016858b0bfe0e9c6f183bf222537ce2c0857f081e4f0c97485fe9be3194427e8309028a39e473b864f1be216343da85ef066e54ea6f8d19d2466193c318854506024d2c86f9435280a489483481130a0a420c8b1904f025e08645724def8d0217ea6f1cdc10c9e0bfc91b8143099636f26edcdc10ca2051432b87df0e6611ac29a4dd3a6fe32c26e8c6790c01370631f8dc09b932ad42d28c1a9b8b2b042d28c2e9b83190c6deccd30b4a2bea6ddc363296130f658686ce8b47168c32883090a02272c91945a3860630f42d193b680ab09fc02a828286070c0c2d485a3161536d6728816a9b6738842584da78c7e14649794da18bda0ef42c74d9189b613cc4ff4d8588be0ed237cc1350df135f6291864325361e04770856b098d029e2ea80a6924b513449282509af3083c0fe485588fe04c442a849a9ae7146c26d8ec29ad3146c0304d498cfe17ea61ec5190e1d298e2768a6296a3174ca1c43ad8c760eb2586cb0d16a230f2012c4db0049317e2cf8c5e830306042874d45846235226a1cb4f050535061ba8976951307bc5444d3fa696107269ec4db18a134be321946c9123166c9ef4017802e22424b5c01712d51be600b86f8919f005c46748cd802e233243cc01710f11b6600b86d8861f005c1874d27802e369a20bc017082d285600b8a14886b005c21a402f802e00ba011c0170045348e00b957e9a3f005c6c246a5802e1a92688c01721812fbe00b8bee99e7005c8a54cd7802e5552662c0172ab5318600b8e3c877f005c1df4c49802e35f25f4c0171a852dc600b92fa81c3005c0704035802e00d25aec017252d2d462e68c6096934b7c74a40258a2e)))) (q (q (ReplayFast.packedGroup 6 0x544000480186d22002313c4fd0c4d20be4178b18963b17443384b19992617545bf45eb944a17aa2fecdbf12ce17e22f8c5f10bf92416aae8bea8f63199c3d84285850a0fac93d8f8c86fb2c641be8cb691432414450437d86fa0e046484b1986fe0e0463b4a138a2e3392129c253123a1344495493d927a284a0a7c14f19d6145c66c4847ab2a211c28b8cde960b145c6424adba3fe46d410a917a8b73419c2dc8fa0904714147cb4355930a208c4c5434f8a260e6a187cd4906aa0c3c1a74a8fa84612fa519c5d90a861592059c0b32519252e4a58f4e8d531aa44e58a3294fb46740aa907c8adf29f42b6856f244129f68cb856b234521964328f530ad63d6a4a5d19707aa466a059cded016521962b688648e1f034c0dc41b792961c3a0a3c1b7028d29766688ce30a4633ea519c4f109b227f2516c2310b811b8e371815c942b2fb49ad8c04932b352c50a8d2289eb190431f84f492bf19043218c1c92b3190ca1342b98caa1f5c3ec87a305711846308849e92af173c924422f845e312482d80e0924f173458c48cd8b9a49223e2c6690f89218628d948290a3173c2e689949097172c2e689de908704ac172822102b9208e4c0884312fd203604680891ca254023f8c137026a347a3f4c221106d1f162e786ce8f2b1734516477396562c92212c4e7151d058e0b18424898f191c263461f89b6212a0eec61f03b91bc607286f08477180c11d42b3894e0aca39ec54714f9123633a848c895702544ab4195832a12ac09d47298cee19cc59b46f980d21fc2285c66d0a15170633485c08dd7018c6bb400d80a20032370c3190f891aae1ed89268d330a8434c423b8cde08ea104c2170411001e0d6800681e703cc7a344d389a6135427689a88caf495493683cf1f45189e0a292348b4b00242d245eb969e163a2f4c05b074516e60a890c28b4b4c4c92445a389fa48d22cec39329510b4623c82d08b1319b43348aa8829f14640a744ff89ce536a27ac4e7197511a627394d88813116c37543b98706302a1d3c46904fd0e46079828286770cec8c743678bda17fa19dc0f7050506de0db8db71efa0f7c7c443018a7e00b45c0855f2966083c0cd42fb863a162217bc53f1d320d8ca59419b8722066a162c6ab107d0ace08c954a852700cc14942ad8bba2332149c031003e4cfc2ee801284f3139c6de419b8a7e0e6470641399bae2d9a062ccdd0b9a321202fc79d09ea159a009c02d18c2347c2af40098566017c2ec8639005a031409c800907264fdc5c0862f0c52188c37c8c8e8013004c09c81e300121d3c17d86510cae1f5c99384fd06120ab4919955728b2420a004c0c5063604e4159805f0bb218e40168293266a08fc16688cf0f3a07cc5a7819b08ee002401882832b3e09e2149c05f05661a5432884fd00261d3c17d813903c6176499f82c508d60a4a162c39d2a5d0ab617d874f0cae1f7c3999313055a195c3eb8777264e1f5427f8d5305be1854162843b175a2eac6be8bb0858b12647f983a6855b14b46d3851b09fe2f1a149d3131aa6532427f92f316562c7209cc0c50026194402f82b3005a105c2ec86390ace15841c9862f0c52188c1b3829305f604e4156830909fa044c08d904f21be48cc91290830a0a04bc6e941398bb2159c1c985610a8618a41cb86390d2a13bc27e92bf027211dc2fc84672a5d04e619c802d1dae066c5b884350bf60e843df8bef0e8e3f9c76991de818b004c159805f0bb2194401682c507264fdc5c094a90c5e18a4311854305ee04e425984b5099e035c27780c50612012418f929d280a177c69d85f905f335241638dda818b0b14159805f07264fdc31785d90ca2004c5c094a90c52188c17b8139096612d406b84cf0d2a031420481b90b2a0c0217bc02d082e18e417b82ac858b004c328805f0566176416280d508ee13f4a9783b907390b16009865100be0acc01684fd06761a5416282f906024cd411f82cd063223440dc8352860334eca0242f98026194427e833b058a017c15986950fd204ec01684170bb20be499a823f059a0c64467879d0602066c1418305055625ac5c442f98026194427e833b058a017c15982fb267e0bdc311929f06ea0be219dc2fb0ca20cea162c05f0bb20acc2b3837515d2004c17d86951a6e0b1417c44ef84265594a4743678bb200b42b38ae918c10bde01684170bb20d9c17b819b0686366217dc4e709b60bea260ccad0b9a31ca180cdc71b9e55946e580d31bde11a217cc74f0cae1f5c3bb93131aa653245b1895109820be42cf8a1e85f7328c2cf8ae2818b0c0434a802d082e176431c855f295218bc31486230a860d944ac80c503360cd450685f908ce102a009c05f05661764722864f29ba132c29f92eb005a105c31c865105f60c240b5895b208e13f40a280132a8e047c0a6908324650bee2ec86e90d2a0bea269c4db1771084632785ef04221632265c3f9085a3a62250c4e716c50e9e6c58ec30fae208c9bf439d900617e217cca330baa2972159c2b305f2128431f8657073a1f7c39983a70b3e4d6462843a7a6b22b1a09cc113027201641d344a189de12842cf8d3c8943136c563439d8c7e16a42ce839d1be22bd2234c7e905050e762d4859d08de2b6a1b3c02d06ce4a7c02e8cc5073a0c121b3c5d90c620d9a204c31f0686221c94e43658c620d921d3c02d0ace) (ReplayFast.packedGroup 6 0x4c451b465383de542a310c6450c8e2bd230fc1ed0c3307bc54a460783de07b44bc41bf837e1c622a4c86f0a925012302c37108551696aa194d48b4719b433489b08af718bc319904689ff0e6c0a344f38cce1f32276c73315210bf61548a2505f9018603086a489d7100491a44db8c421862263c03326dd037632880dc8943152c24fc1f7033d10265018a91198d100e1c084ea87df4cd40fb423380f60fbc1198c930012067c03d83ef0466300c4188bae846708cc1f7807b0012100c321946d0c1e19a453c88fb1411100e03d83ef046600249c78cd28467173403d823300f6067c1f78c2d001220c45ee43f38706127a1f7c0d107de34a41f9866d001251b43218ad487e72ecc3348ec717550fbe06885cb19360344004819f07de0024a3087e10e6a18fc1f9958f05ae23ec4dc43f39ad22eaa1f7d4610fc21cd4522958f147103462e880091a524c4ca3686070c862bdc5508a1f01a22bc215cc2b90c0a180c6f4438d825e2d2205cc54701710d564ba9330818f0b74063416f8cd205ba180d2a70601017e2ee805e853b0a7420443438c8e1aca16dc17b117d0afe16d8878801b0e34006419f8012067a0f0c4cf1a81067e0cf807b03c22b842c48233057d078603d81e11a5208cc43141e19926540c11981e0857f34bc57d41e19a5e334a0cfc19f057e176c16681e10d3a50fc007831f110e1daa0f0c34328c21f5c3d1863f00f6194440283f303c2100c1aa86d681bb13cc06e4343857e067c03d834307de261456c8b0709e650f21a1c2bf0bb60b34a3087d5253601ec9cf83430c7e2f445008a6319550d565318354833f51843eb86d3057e01ec0cf822b098e4e3c2e884a11076317c8c844c7a8c21f7c399938f098e23bc53884f30f75131ea3087d70da64c9c26394571abe04ac44444c7935a249c5e844a1953a28749da8ad6880720ec0f6925317650fce5d4883b15a50fbe166819f0e8e1a745128361151e149a1afc4db09e627ea1a1ce9127fe369a15fc07b06860afc4178009203a34a454c434380f60afc4178b0b16fe07a46b884db19a50afe03d800916b24e3a0f0c65109da0372089ca8b134101eea6e80018226000415f81e1063a0d0c1c994cf00f50d0e32881450002002432883090b45078615f859d29520dd400481e106850afe4e5865100020c2400482be8687196420185a48227044c2ce89cb0226167400080090e9e194c3ef8733068613fc1af931328da0fbc64b8c430752187c64643ef887614d21afc74f0ca61f7c39984ff0fc21cd43ee87130e161f5c1af8c9b192e302c486891118861f1429e83ef07522564297833d26ea15ec1f981b304361db21afca4319fe4a3c636434380121d3c32987e10e6a1f7c39987d50f024a6c3ee871302261674000938f0dc21734595834309421c3c1d484c706bd1b8638b86e1094211649f0883e8e2f301cac78bb2868721841a1435f86be14ba387c7e10e6a563c5f044a1ab1e1282370c5cd142a0d0a27fcc8524fa315a27ac6670cd23372089c74f001219543eb811309ce136c27f41138e9e002432a87df0e661f5c27a811309fe4d64abe44ff98e23fec65244f58e9e002432a811309ea1f5c3bb94c125d913d627a85cd2726295a27aca3514d512865d585cd17950d0e60f85cd17fd0b4e5e085cd1751078627a84a109fe51b2089cd67266619a4a6d8a351501012606f833680035374000859d0091039e31787f1191d012638f81e10636000402486e106860d1c57f85d90d2a52a457480e71a363184089893480931b840f080010bb2197434a94a915d2012427786310c46346c1a6830505a624d2370c1e102f60004004865109fa051419c85d90d2a52a457484ef240a46ec8bf8d1b0f26404a0f0c0010b3a07842f8c65102890786000800918921d1c0f040498bb2197457484ef00910d962f0853d145900064e581e5000104feaa3813e80030004166800903c10afe280923483c34c4c0f0863f15d5078632987d7264e492415f83648003537400040b985b60782000c651000232b405c85dd06320a1c2f886e1003a28cc98887db2ac502e62ec870f0012194405c87168e1f090c11b95b88be31c3c96e879f0be11c5e280874f1fce4c4ca3683658f2a1dcc7ba8850857f1dcc2e785d52aea2b72000c00103cb194401340018002177418c81e504fd000632884f90001079657486e10e1e091a073c3650ac1000657482450bb20ce405c813b00123f9c41280012082412482681c30516039c15f871727d224540f24c5f947204ac4d2471fa9ba317c0cf407b8a2601ec3f8871e995b16740134c5fa66a08fc230818a948719a45214c498d2a34dca544a35826239346cb86528f2b1e5451a4bf781f60a1a5d8c6690d9d2ce612a8ffc966f0bb40074b2b9746563c5fb40b9817239cc59c4aeba99249224cfc82b15652146428899e89d713ac1bc4a8b8ba2174c54549278a3214223b9c7731656249a548c4dd26b1268654885d515b126664cc89a095630d840b082828e232cdc4c584dd15f1097e12f871129ad0976388825c845f176c1174a9f95c62bac5698e0715c9109655c8ab1084a2aca36bca9f0dae2a72189d3e706252e269f68c7696cf4e7465b4a2b870628aa5abccdb09a232f259bc4f309b6260a3bec27915f213445764103820611ea1a9c70f06a50df61be877c9633)) (q (ReplayFast.packedGroup 6 0x1148ca826d1e9e0e2c1f591a087170e1c0bd8feb01fe01148ca826d1e9e00e48c3838b227a3aac042878907610e2e1c3817b1fd603fc022919504da3d3c01c918701d2017438a86af27ea1bc4054918504924d921c3d0fd01fe06e2056d19d14fa055ca329042809b03a43b080aa808b03fc02283c907c202347a740459fd6011420f843d01d201340bd876110d50136a6f90fc808b01147a791871fd6013421e86bd0ee21d9c05688190492093489e8811234501368c388511e9d01167f583dd0036013c026913d208646842a883d1087a01141c383cb232e1d241ff838b092e46721e5d0fd0d7a21ac0bd92c2870f10f40228359070e1d143a5919f07961314a02907c8b631b740ae441f889a467a1eec0ff257d0f4607f808c86bb0474a0241cd8ad2071e00485b081ff1ffc8cd80d501a6467c22690fd01f22fa407f8f4f1fd6461c0e383d10ffe466c07181cd0e29071e0e3919701a603543ff919b233e43f45f48feb0a56467421e8854838f034c06a919f21fa2fa47f581c72332218406980d521fa2fa47f580ff230e0f7406980d50ffe466c87e8be91fd603e47a7844d07a2038c3b08766838f1ffc8cd90fd01fe461c06980d517d23fac07c8f4f089a0f441ae843310f225bc35e86b927aa1cdc0e38517083d21e606983dc90c31ffc8cd80d5087a39c48ca48518d621c5638a87ea87bb092412a824d227a35648c243d18ffe466c06a83c910a246741ee83d1232a1fd48cb48518ffe466c06a885123420f7c42acd39232921463ff919b232e0f4c8d048119aba46123ffc10121f91fde004901c8c4f0c243134021801e0084175816a8fd333a43358c9519fa173420c87e726164ec23d9c66d0ce21cb454981e3256a220c15a822b0c791e96625868485c70b8c9f587250ab21846397861084bf0c9412f4741889a114c93b46ab8a361e9441f407793c201dc50446a7a74e180231ec5db149918ae00e8a5a886b10cc80041b5886a06d40704619a9122c240f48b7c8b57078c03d459fa7de1a9a2c5c671252651b2271d3270eee16aa21cc63d08b100065ce8c57087231542718c4f158e162c628859f270e078c000443988724c8c5f844398872315a2d5c2e10c2a516a185c2b7061515563eb81e31c2510e65ce858b08720c9468e858b18a2178462944e389c607b456344e3973a162c6288539289a1c8c3848ac70b36138c2aa458b8b56313c2c58c530bbe30ec72d8419189917cea0b833e8b5714fc2d58b411fa2078c61d8b9d1526173462945ab84921b822c5cac70b16313c629853b0b9607b462b85f318aa4c8c5f885ab056a0adc2fd85db168117ce00493248b6f11ac6d445ab924a2e722c5c64f0a7e3aec2c5892128e90c2e0f487ff061655d2257d18122de3d148ba875322b5129e39a958e87df07cc0f88034866f193418442ff8a3616aa17ec46912790ae62ec94910bf2397c2328e71253d0abe22b86aa852b3db414a8227043e462214acf67043a3d42148cabf15560c9458a428ba5ca4a7c2a093d7081508e6217881106b6361a117c2af12a60b9c2c241e1851a085499041a7834e068c08a885c83872a1c2db81e91669064e2658e44826f50cc5b040af80120036327800d026e02bc1ba86590fae1e8c72787df0e660ae42e882910f76326a057c0af063a176c00685130c76565c25a4137899e25dc1ba8d911caa0d7a057c54b16b2003405781370cd20ae40f09248826f34a430c40af8a962d643fb400d801a0c6c0c986510612445a006c135026e18ec2a58651045e129c0578309001a0a543a081fb27ca15a48b281c303ba0bf20e1d23b244e11548e78eff0386407411c400d8ca2152c11784a7015e0c2431d813706ea049c28985ef1cfe1d042f9929503f600348b291cf23d23de412581c301d608846dc87b2801b04dc95f8b6b019e0032057c137051617bc2f680ae845f144c2a58651045e12bc31582ff033e1a740fb42ff8a2612bc247862b026e18ec184857b041e35ac66b422f8a9608bc14582ff0a2635aa17fc137045e19442a584a505160c2414a81350c76265416a84cf024e4cac32c4295821e36d2145c3ef033d08be09b854b0ca217bc2f680af061217b42f784a50a2618ec2a582950066131c123828b2ad208bca32854b05fe18b42f991cf22ca47a49068a87285a092c1928a84851704dc289863b257e05ac2f994d107923de490a91cf22ca47a401f828b04961fa214ac4a50a2635ac09b863b0db2348c19b959e815f067c6bd81f7052a02bc070483183da2a22417c51907b1201640293b719a50e761ce840a904b002499d43c187822ca42fc47dd8fba0f341f28f2e901f078c54946ab81d60a343554805a76e284a3f8c7f122d247b41108f7a8fe31fc47b3822522a1097e15b825e8fe3088c1138f3e8fbb44741ed8f2c8f9b0dc49eb47959cea1e7a3c9c5db0f030d845fb808c8edb034c49c4747a0723cc40a8906a896306fc1e142f18d521404178401796ba005c20284b08af718942bd471fa32e115c8cf40918142027430d876501211c5e04f8eff12c517063d885c081cf0e4c073855e8e27186c683466189ee19821d3c62f1a4a2d721c8c391074d1c3e28c931b1c011c2e0f488548b83340c76c8d010a7a1702370c64f101d0a16142956c8daf0a6c9a0855e887f10fc64746b3962a166c68046a596ca) (q (ReplayFast.packedGroup 6 0x2c4c2c4959a850b176431b851b06863aeca6e864b0a7e01741ee92eb1702128c1c582c905ee0f4414280bd0bf10f761a18ebb06ea146c2ec84cf28aa1ddc54692ed153d0d0e28d93230bb2133c32683dd283651543bb834306ea1004976860115660ad41ec43438c8e146c2ec85670abe02dc318854308d613bc1a1852d063e1e6c182875b0286132423f899e87bb146c99185d909ee0e2c36b82c907ba051ca0587dd0cad0f762ec84f705921b5c1c58b810c9a146c26786370732128c142846b0eda186c0ec83dd0c621aac29685df0f2e205ca578afc87bb19741e8c61b0c6a4b2c16e8cc525a2033c23d43cb94aa17746d6954b0ac902b618e80ac8327064c7cc43bf89e249f2149c293098d0ec62a38d7882c319040b043ab8a7e3f42180c64f06010e7633382c481bb03745c4425784aa095ca49438b80022a6c4be838b1d6e2b121c5c00112fa13741c583870a260e74557831b101a2b44183816b0b5e17249e2439d95a2000421c8a9a87172b4450d897d000204ac5488799264e515c54d4387870e078c5618acd0b9a2b3c00489230b150e1e5618acf124601ec1158ad106b210a43eb435d836e1c4a1acc00928c108ae5cf822b06b24c8c5f9435995920d64632832516662d1458687b286b33194527835917e60c9443a89ce86b34c8c115cc6518c600249c381e3046631946318009270e078c115819f17e508ae6328c630c7e002432a87e10e6a1f5c369938703c60c9498382510b3e08ac15a863d16890d4600d82cd063216545a18d42869714f45304347a84a1e4a073c5d901ce009a19dc38f1c890c3e3269330853f503c3079410852f2dd402b878a85170c64166833b047d000e82c8003203109de96f849c84e344a489083cf1e6909b60f68b0083af075c53a42698cce53c212fc53b0f9506b613985fa8057129c33840198056006470e81f4835706ac229845b24bd06ae92d845524dd06964e689d30832271a0cbd5b50ac106269e885f8830f08c412f417d8c8a3cea0b0c6450c92337a0a9c63f0caa1f5c993814b964601ea026c04d157d04360e892da821750b458581e916fd0196303806481ff13449e240538346014c6d140e98112069a063c3ab0a6902de6cc81610bb24a7ca7d836f0739010699e8040816718bc2ad84b4815b02c414140aba7e22d5a054d4250f01028648187ab0e4e0b7c307850680cb26740f48984809b5464588404b8356213a022c0d3054a279a020cd990d0e197201ccc1d0b36306a017c2970b5d001e0039083233d001e0208f4f015a43f407f81b9000e466c0208f4f234200bc1f283db232a24848cb402f807243f4003919b008a18748d191a1005e3fac0208f4f01ca018c04990fd0b1e15bc56586a326c2464c14e919e808b001c8cd90fd08c21e7a01cc02f1fd601047a78039000e466c07f83c907f610048d0802d08ee01142fa8023230e1a8c8c9828f106e09241268255230a568489e4045800e466c8ca919723420f240bd802f1fd601047a7803901ca468c376874d0eaa4fd435b80ab01521fac21b82490d86466414581f927ad0106003919b115e43f4020946f208501068ce800723364cf48ca90fd01fe049c24b92c3112e3bbc4bb8041031243640229199014211745b8830e808b00bc7f5843718e614148cf4041824e43f48ce815320fa4b0c07f8eef005e4d2c0d2402fa1fa0e1c0c89043032e0664003919b01fe385470b80411e9e055c01d919d0c3a465c017847b08ba11844c79199234646848c3856b0ea500be87e83870322410c0208f4f02ae4674003919b2816467c30e809b2342011401783471226468c2b792c923261c1405b4045800e466c87e83870322410c0208f4f02ae467430e9197080246541ac91a107921c7c0c390d900ca00ec04a810b0136461c35180eb0dd60a64498828919e615ba020d0fd070e061c0c881970332012c059841c800f43f407f81b90082465c2258069000e11ac87e80ff0322061c0cc904321b201147a7894b007606f4032804d233e11ac20581b680cb06b48cf404d86723d3c07680951c2a385c026814b0696464c8c3828f0d4616b2026c05701fe1ee489e8d1b04ee09c48c38eab11aa4612022c361000d01060038361000e43f402080b5208501067a78041232a0f84076815120fa50149a5803121b2011441e8803233e46648d18505085e2464a9287b6808b43f47a7815120fa01048ca835d280a011470a8e170af6001c04d846b01fe0ef40638d09077e17fa022d34b21b20f8434480012332467c28287028083001c87e8363016a410c0a8815720fa46741fb934b0d123a5c8cf90d9233214148d0800907d6197c62d4007800e4674295919e800f09b487e947d04da43f4003907d1c2a03fc02291951d123d3c0a8904326c2464c0328feb01d2385c0dc817b030a0d4486c810d233e11345f29185053e09a4121400784da0f2c1d8800708d6252ca3290431fd64d2c86c817d280a00a420f804101fe4684004804d23320e2c2b7858f0282319a1e5d40500360f721d8c3c9000e43f4a3290431fd64d2c86c817d04da5014014841f008203fc8d08009009a46641c5856f0b1e1fa49b085a4809b10cc0264007a8ca410c7f5934b21b205f4a028107008a465400383f707f20ec48ce40078d12467c00391988763055c7a7438b854a1194506426d81fe) (ReplayFast.packedGroup 6 0x4a1c863928b119649c2137c07308ae113422d81e3044a0ae490493d304de113422d844714ee4a1a15cc217044a078c03982b923fe0e84112920510e647d215cc5f5236a02f493242a986d60eda12ec009115908362bd8954831b3d647c785751f49042652f8c8318ee04245da4181993e27a426e8cb109824f120b9d44d03490266a2687871bf5025e4f18a05141e19ac2e684190daa1cc494889fc812b04ec0dd856481270f2c99f400b812602540054093812e002c00480931aa9025e0058097012b02544b283590fae2a3404c850d126d025e0058009012e024e3de87d90125025e0058173088219a404b894d12020d642e6946a812f14fca6e82110016002404c809726d20ae48ed41738132025c29e85c70b1e1712061c009012702dc32c400ba482002c04a80990126217c426850d0e621b5442b800b0b9a2112049c0950132024c06189430302121449740c3a482025404c8d510dde1bdc985850d0ce224dc2e688fc80db1344a2a400b80162584005893b0cd601b439885970da901b604a86cb1251002e0b980c30016025404b818d00da0c54369873b2b1d01b604a809700da22c20c6c00b1132024c04b886d056e07a412e86928187002c44e88b3012a025c9ae81e910e101b67b2889280171054154859f0126026404b8ff10016400cab48d26801702642cf80930552002c80885a32019002e15480930132167c25588e1200610549a58fcb201a143c26284bb200e402c69c90050186002c0368804818712ac04980991ab60c746df909707fe06348418b191dcd002e0498099012e3fc400580c30ad2161c7f6900f0aa208347f2937311521ab47fb8d2b1dce3f8402780f915591056154859f0956026404980971fe2037c20a459f8b3e0aa43f18093012e353431b8d9b0c9a18122cfd5331b12167c154809501263f5c7ec8fd30b471a3428785171285143e471892f064a2302154c2a91b5e1a7404a80990a1e236c4a1891f1a8e1e443968d948a1f49041548daf0d3a143c3cb85a311fa1f9c2e689368b47025404c850d0f221cb42d18d951165168e04a80990a1a1e443968519012e0c5445d85bb1025143e04a8097281a143c4738943062a231a287d40d2616025404c80970a1a143c6c788da8553063c1d280990126025c6d782a91a9a167c6ad42a99b5e511c9bc949b0552091caa4800e8b3f4ecc99b4173a64605cc41c45978b9a24220b9d323127602640b989288b1f17344884335866a03822bdd443050d0d4e2848a0884cb09941548353048d15bea1283c68ad751fc0fd4565915a40c22a9c671261e1c9c16b82e5155607a459345478b36154a171c1ed0ba20e0c17144f189e213a4622452d902a1f3a295c3610fa60a1a279c287009e1bfa26ad0691b590d7e6698bc9064a306a0dfc1bf25b102de1af866909aa17c4004951d00f6078c2c589cb0726133c03d86510b92173c953899927ee07cc2a080b70f9e11e495f44d586be172c004938f1b21022e00484d51c8e022c3eb44d5a62600245b789571861022e28d851901161f1466344c98cce174421487c10e761a3419f93fd262d131e8ab918b04322b6a11ec5390479127633887cb083f1c9c360435d825e265a188c4d909e5069603789ad01a226d433381a511ba26920d2c41f034a0c4402241a5804a0d7436381a5135d0d761ae841f935a01be4d889a500de26d21aec0d1134e166c4d789a9004a1a2c267847f0b464f1c4d24025936626a401289aa80df26ac0a989b30b9a146420c934d135e1a2c75d84cf06ea1cac4d38355008a01bc4d4415386ba17342e5800913be054c4d2435d976218fc004938c8623169c06842c583da0b9410286110e4907ae1889300808b01144e941a58b3603420c3d2b5152619c415a81e30e5a2cb413f4045883e248c0d285df008a176c0c3822b13ae172c2f089d10d1617e426785b6830f06942ef841f28ea275c2f089d11d7624849c04045834a177c20f881d030e08ac2ec8044830f107c99189d7132603440f589b71346173c0c34045a8ea17ec4eb85e1093a27449e885110c9614fc02241a5858a08ac0d28e5a858b00041ae899313ae173c49182c4893b4c8c20f435d883e4c8c20f879d0bb20b2440e849d07561a2c72281e3099e0dd41ae896d03764bd4088819b13910d764eb82c9139a06941ae872b139112764eb89d1139a05bc4e3449783da034222ec5cb1049107e4ea89d7001251843eb8ffb138d0f763d181ed1a09034622e80d113020f744c584d51305034620f898512fe17441ee898b01a202bc4c38597271e2632068c98b083e2614068897e87bb1174267897f0d16261c4c1841f07ba261222ec98d1306107c4c2897f0ba24f1222ac1ef0ba62a4a219c4d12459107e4c1898d0866146c22a864b130e107c4c4445588660a1498044338e22262c22a87d7086625fa22ac0090cb110ce7fd8988883f17641429301131a188ca27855f0ff21ff41ba87770e66107c9fb838b12fe1364a41441f930211fc8d643dd931217444c683438bc20e7214fc29f15ce2bbc333851b219a133c297879908522b4a14fc64d2602133c1a183dd1d2a0a7c20ec5c90fd90f7623f898d130a4f2c4bf4343a6462acc4bd8e950eee1e645488ac0850b0a141a1858915de26345898ae10b9a54321e8c1bb04e31f741384343850a13dc1c5898d15c2))))) (q (q (q (ReplayFast.packedGroup 6 0x339467580c10e461c2447f8c8c818351345ec40bf9606281c03c83c90bb20b245818ceb0b420f2466586d7103d02ee09784e2813f281c2708cca80d72c0c0f68ccb071a281a014ccef0b964c4c0148cb11996504450340298d1613dc62e8b030b4e4f02002c09f017602fc2fa80c10022115c22980290e0201ac1248237000a0324220845708a6397c01440c99aae38fc1268e5880d709248f1806b1aba001459c915e80d7478c12491c911d6092c590915e805301cc014921712420fec439920f0d460f2c9134029802203248f794050052006c083811d023e046c87382f31d52004412486350d8a4744126900701ee541403588d1248a05ec91e816d24ba1b9c3588d2a81930fec43b8d0e8183114c12480c923f20304805912f17de475c12581708183092412a824d22e635748eb40bf813e02ec22d845708a6004405f8447286a00c4a0240bf8356228a05dc09f08a6115c22d80bb2172431438090ae8177027c22980bb2166092422884530bea424485b822706b102ee04f8457017602fc2fa908e817f092406040bb907a027c05f80cb049215a42c380bb0076071c861908103820a0403f86ad26e64b8c0ff82ab211907fe9718207048242320e3c701013d070610f82270bea41ea05dc2490e02406c68a8fcd0bea42541268255211a357483c409f813e114c22b844d08b602fc0658249017642ec85890bf214e0dac0e09019107a071c01f90a307ee12b490941c7a17a367c00885690b0615f42c3954720fe087c15c93730d5a01fc1f289f121450706226845b217e115c8538453216242f405f80cb049200ec41e85690b0e41fc344821f057204061e486d0817709240808457089a4984229927306d6116c941922b017e1a2441e82ed097a0f242b4924323664a0410f934b21d602ec10491dd1aba45da080c01108a6113422382490202070434492d9062a488a0e0c2490202115c226845b088e486493395ab1d5a004417782ed05d20bcc1b881c11cbe52ca0e0d23f2352062c8e9934b03fe43a2080c457089a111c08081c1243256ac0e382ed269648fc87482ef031646a48e981ff8176087c93241c79cbe10540ff81fc838304041e48453089a02fc06583f7038e488c917921106d620f401f84bd0ad2001c10f807f0d5a4dcc10392e30382472c6ae9160838f0fdc1e4801108a6113405f80cb088e0edc2b4858725ca492c3a091b1007e087c424807e8203115c226845b088e071a04fc457089a116c223809f0202071e1a0887f24cd040604f8101038e116c19c940b226d071e19c845708b6502c0e383fb2255071e008845308ae116c0e381aba45206ac7608d0e838f116c22b86890672502c8954101813e116c862845708b642bc22987012171027e137845308ae0a940e3809f020242cc15490a882030404847870121210406124810108a20d661ac8fcb2a0a42841fd90b707970f941c543598492095412690751aba4222080c2490202030606090871aba001483982551f910306124824d04963f245909072813f071c152845308ae027c06083cb049208dc1ac43cb8672502c888435986b223ac080c36b02010d6619c940b04921f0c00f910f02030feca5840c1a4360aa4912409f838e0a942298447018203248fc835923ae027c1558a0d020244ba1acc249049a092c8058171964245ca064c45708a60aa4124925923e603248048255049a45b46ae91d48193092400240c1838e0a94137833908a6115ca0580c10192397c89140c987f615f414d40c18672502c008845301820fec4b3868905d2160c6ee8d8481830ce4a05845722120324a0582ed08ae446422382492696433c177818b21fe441c12680c11fbe05ec7b940c985de07f2060c0c9061a03042b9852502e21bea0e3c2a504de00442298457089a032c22383cb038e0d6490c84ab2b550d66008883d076e488a0e3c011017e032c22381c71a163ae41ac41c78022071c9308ec506b1071e00881c7243212ae7568e5f08832294a0241c78ad200442c385830afa34e434483c9088200fc03f86ad0d6a4dcc372820b038e46d2220ce9d10dd0f2e1249093217642c485390bd107a15a42c3907f05724dcc3568d2b1a72428a15cc20725c607048458d5d20ed0a96137833908a6115c22680bf0196111c2fa82b9054a42c4853836b1a7212f4344883d214641fc1e48569007e01fc3569373040e4b8c0e0908b115241da152c5f508a6115c22680bf088e0a9490c92230d1220f469c83c9242248bc01f807f0d6a1b940e642a584920a921dbc83d02f20c5675c8ce6854b0a942fa801108a6115c22693031bc244941e5912c857317d4137844d250217d4226845724c2114c939844706d600243b4851f162909be19c845308ae113412482b704de0ae418a85f5076e48648539265043e105617791a8876f114c22683b70e82087c05e91b0876f00441db821f245e42f476483cb85d2501441e811f1a110ede1db907720fe161c6e543b7817a20f471183598b0615f44374315862a47c405e91ff043e462a18ac315212a424484783fb128e42642c3821f20f50c5618a91e7240a087c177918c862b0ce4008940b22120fec34491e51cba343a15cc45308ae113422d82b92402481c8fd870123ed0ae622b844d08b6111c9e982b9043e0c5485f923105de46da18aca77210a46f446591ae8573) (ReplayFast.packedGroup 6 0x5134172885905a61734273819282134c4c3f481610212082411b8be7120a55ec2e687b0846f08dc0ef85cd064a336c53f8443197908de367939b0e76563c4134209a6262fac0ee8a831136330204ac05f06120bc2003c05f0bba0c24327802529ba3aec00382f7004e10b404a8847247102560b583010129081e374864b0d1634e42c841ff850a2ad20ecc623260207f4a0d84a9295207cc0ec41fd86aa14520ecc0d5257e188c98086390a7e18bc06f81d900be06f42a085dd28360f0425483d103e30e2c0db8ebe83cb19a42e6939083bf30242e68c3483bb32742e68d0280bf0c646f685dd0c721e7411f933508c2017c4678695066a077a02fd335047e1e7499182cd0632009c0ee826500bd077e1a887a483bb177414541c7838e1fa463f80c30fae3fec66a41c799aa31fc2e68669038e33340ef8ca306aa077400041df98fe077c66a85cd2a1a27e20efc66919a90776a6289f8838f07740ef81c71945077e57a8cd90cce0c3c00085a711ba31fa0e3c9f9025e071c57a41dd8fd2030c3eb87a300122bd40f6925319a9071e08e8c7e82a300240a840cb83de032a0d7cc1703ba06bc6088c13182e216c32281c70f61077628d8c0c83831f5c06141af9826305c3338b8d035e30540048825270e172c0f181c0838f17345fe41af982e1a2c2678b8d038e2cbc2ed81dd035e51320eec1e329ba22aa0e3c5cf1526078c0f781c1a9ba303a0d7d32728aa30320c4c1890bf506ae1428ae283531a1c0478566819f033c8c74167a89a4ca4061402582ce00940f24193975228d451c4167a7f201d401280c30fae4c9ca268b9b0eee002432882df05ca185475d88c509f20dd49448499177501d601286e101861f5c993853f00f6078ca2681670c72193c0f883a700ea19d4a5e863482cf002471888d3117202dc466407580f607c40f1802501861f5c9938009074e15bc29f86390c9e066c31a863305aa38e425a4025a5d601d403d80c30fae4c9c0f1944d09a6030c3eb932703c6513432882df004a1824a2c81e305be183ca268b1b17722ea42ea8ec680eb030c3eb93270a7e01ec0f1944d0eee01d44468375016e059c46192ed1179059e05b80090c9e17740c983c70a7e0cec03d816700ea030c3eb932703c6513400386391a460ab496288a50012194401284fd0b7105c606187d700121b3c9c788c882cf07cc03d4159aad2312a0a8c58b0c06183ca01413f8c7204fa005c00b0539053600586f88293002c9b1411f80160a62043c00b010d00560058014820f002c3a140f180164aca076c00b2825027600593468137002c9d2404b80164d22009cc9916b608c45da40078a7e4a7c327865f071e001c0168397198a193c31c853f00960ec400494dd099605ac4ad855d002603c41c984fc8097001c016864f0c7214fc00483f70cc65374265816b071e0e5c662895b01e20e4c40040078a7e197429f800703fa487c08f809d079215a42168f790096118475d8393080213ac7388663244e243c3aa86b701da026c495891d2002135c40540ed800e487c1e48569023e012c2308ebb1ce2489c487875125a60e5c1c7853f03fa10b47bc83b11cfe18e43278c61020e348a025c53f000e07f4216921f023e103c025840a800f14fc00383f7253d001e04e811f25ca489c0a4922f1cfe193c29f86390b0e1ed43318007055a026c21a890a800f3aec2b483f91ef20f2408f8587000e052491780ed041245941c992350cc614fc10881670efa356435191cf1226399c80093730d5a202a0a4c53f0291047e04e853f0c9e28c439e811f02930fd494f411fa45e0eec29f858d25ca05241fb83f9023d0526913853f111a485435d842f1dfe38bc64c411f8a7e39fc31c866308220e5c38b8d2318c203c608f9547029a025a04ec0f102b214fc03d81fd243e02dc91a929f009710b47bc84010aba48bc025922708ca4e5a025c0ed089601a41e48569121e1d449ea92d302920afc0ee82f5013a473c906804b21c105261c98e7f0a7e18e4327895b1002041e73f8107023e048caa3909f21c2414c0d48151029105661de83bb02b248bc05b83c90a9648d41fb83ff242a3de4a1a803f01da08e491340f18a7e01ec1e4854b0c9e48ec2c68a31085a0ef41dd81591ef248bc22780b7246a0fdc44692150d7650d401f8eff01e2489a0acc3fb02b105b65a9821282b302dc91a411d870607b42e882e30c2618542ac939907e5046e61783b9182d032e2e985068193022427940c19ac6118a05fc79d0bb2077c5a782c70bf5027e0f68ab680d72f547fd8bac8053027c678802918ba01ac614866117b232c46658eb7140d01ae04f8cf10052317405f806b19c902fe005809f19e200a462e893f06aa281c658812f09d202ec36e873b0f32056419f833d018e14d429781af051e1134959832f019a1b6c1998eb70a5101ae035830f1961027e66583e90fae32347fd8cee80532c0c0148cf10b52027c67281ed14ce323204fc02919e201ec581802919e216a404f86590fae4c9c0f180c080534c8c05f8029140e027c0648cb1025e332c23f80cb075617740f18e4506ea09da065cccb1962281c5818b7903d20e32064cc29017e00a45818a070792251464683bf0f321e8499387350d262de41d585dd0f3a078ca128e4503365134a8f861a8053339401480bf817e339458181ed017e)) (q (ReplayFast.packedGroup 6 0x4ac1708c6909da1c92079c0bf01e62e8407ac0910082024434584cf161a248c0db8e2881e702fc048804104560e2c7538725264e1ccc39d958f18d21a2c00084cf105a00a2067c5cb2a1903162e98652815b02b45a38090815b0244062804507160c1c05f8c4517ea13c409780bb0dba1cec0ae833f044e02b2062c141012102b6048838b008202b411540bf81220104115838b0b3602b64918b0d0a9d02a6340867f0ce6024405480bf018a2d340568bfb18da0e2c1858ba6818b02b40628bed018a02fc59e81ef187e076c5cc40c5871602fc418854b03ee02b42e489230d9a1a6c2a7859315260aec97e812705be184c16a87cb019e03142fb851101e6098c21e8437280e45c2079c0bf162d033e1c18375017e20c4056838b25fa0b7c16a854b03ee19fc33985c9012218dc11380f30eb2033c31281b7085e18148ba40f3967e0adc0d740cf817e20c42a581f70cfe12dc0db9179115e3d12062c5c9012203148ab80cf22aa10dc1318b16819f19cc31b864d0f990316235842f0bfe549c8aa40bf8d020244339867f212d02b69918090815352ec1154091812202a4115892301861f5c99386cf015a173403d8b23173102b60a58ba28153024406187d70a96248c61e4087851e03bc043409586ba025a048c09516962e9462d809100be2fe40548a5302ca345c63740a9804e02461158091188102565d28c5b012a009c529816502d231aa04ac455045502462e88ba5152607b41c340818a9a4bd2038c1f90a590106991804080df21940c6404180de01042ec80710d3225cc3708e4529ba0e5c0fa40718082176403886e11c8a14fc10340718c9a01042ec81d300de01c469d9405060a0a8c6d58e73031101c6326930100de010428885d900e2040c76b40718bb2159c2008ed680df433402085d90c0217ec23081d300de10042b38ebb0abe34ec31181d52b225014277830480df0104370891a80830104314806f0c464c0445780810f3a176429f84ef017e0c7417d80910bea0a0c0568b4300e2175caa6828515f501c6048806f08c2010429f80810c52188c2ec831d2b220bec05f85f50506063c98088af0f3a13bc03880d1034a3d5c14a90ef061a4782038c0410c52020417d806f0bb202fc18e80910bea0a0c0568b430c464c04457879d0a7e13bc0388ebf050a2bc455088b515c50246020862326020204314805f063a533c03884fb02660e92040c05f037601043148623260201c428a85dd0b5e01bc04082730ace1004a0d40818492017c0208623260202542ee810900de22bc3ce853f09de175a038c0410c52188c980806f115e1e742ee853f09de017c52a81bb00e2020416785d681030204020862914aa0d5403785dd231e11ec13981d91b19020603880410c522954037805f0c464c040dd88af0f3a177429f84ef04d501c6020862914aa188c040930080df0104314806f00e202442ee85670f3a0c7452a82968123010431180710bba36640d4806f0f3a14fc277930100be06ec1358081850a0202038c5dd00de159c02086230f3a14fc277930100be09242028071037609ac084809480e30d540208623260217740378567080a18a41ba84cf0f3a14fc277805f063a1e2c079826b050a07fc0d58af10fda0de2037cd99059e010431193010a7e15040f9855b00de03149bb406f808218a40378a55283501be020855b0c5236641398d8d0f3a177429f84ef00be07f414d80a90376051c0f8404180de17742b0804104e6223433b8071032e18e4326941b0c6a2e040678cc480e318940f5406f8bba158402082730c0227144464041808201bc2ee8197111a1584326930100e2506c20081fd28ea36642d782a701ea0082020c06f0bba15844468b8106aa52e4020815109b616bc980865f0c5a02449af842b095a0fbc59b812482a3223425490cc82670be4a3a406f8bba1584446805f00e201bc5c08a550856003c5f1811080df017ca6785dd0ac22234038805f06ea078c31c864d28364c041c784170802133c6cc842b056a09d4010863500de04cc35f81af03020cfc39d873f264e1ccc3dd955682671a5c3bf406f80de53dc0d78bc517760f62062c80307f651d2040c0c500be17745c78ab5148e04cc0f1856711f20dd42678081035e0d54000878d137904ce02f8bff183e17345498b8e818b025402f85dd049219b416b80c51c6a078c47c8151021103160b080c510ea04cc0b289f4818b0c94062416194ae1734535415185ae19b43ce805f0bba38d40f194dd0ace13bc0dd8e8904d50426267866d050a07fc57b8ad510fa17346d487c1045211b423883230642027204ac075000e4c4c04a8109279a017c2ee81510b9a2e4c5548a3f0fda058421d846f12a22e8c1aa82d282a3017c5c58a9d1472054423581618a6a0f9c3cc879b264e1b7c421806e82a3017c5c594751b32177c15a833f0e724a6c41f8baa812b01d40038095279a36a204ac05f08d651d46cc85df056a50dc5cb839d171d01d603d81e302a201ec0f180c30fbe1ccc3ea929b0012058403a80b70e9e2524084809526b2071a084d561176d025604a9359179502562e68b730fdd001e02f800703be064c0ee8109012a1c82003c00702120824549809583c6167404a420997d62f34482839c83272f9c2e68bb48213017c003810882c34c4c061807b0fae078c99386cf0012) (q (ReplayFast.packedGroup 6 0x27c27d85132a9a03a204fc04509ee027a077c0ef00521c845e340ef815a0394014806b01ba551428d80f3000213ec28980ee81e7011427b818081df01ac18e8045079203a61d2880d0c350396866804481bb00a45b48439163d02b6014804f015a266c0f780d1056e24940d240b58d8e0002056c24913ba266c014806b140617340d283250f6502a61928186809f00a4022804f008a10e4054404580520374056804501ca02b406187d7264e51340f1807b0169039606e80ad0cce117206ec0e519c202b406187d70cce0372072c0ad01861f5c03d81e3264e51345ea40dd8852322205ac0ad00123384a3087d7190e17346ef40ad815a338c13680b4817f174433387cb083e2c7205acced015a338c29d80290cce322c2e8806b0b261d8c3e58127195e0dd44bb84cf108e38a2056cc8b015a173467640ad97ae02b4035805f184e1ecc1928028815b0af45eb80ad0fd2203ca6e40ad96ee2f5c15e802906ca33b2045c3810001020625387e080ff50c4061407d87020e6c82b40718082308a035c06b008201c45388a2103da00a4333807d0b26172c539407d80e225c40358a21008229c4014866703620c3c03e800080e300a4333806b008201fc50080d103da020416d830f0002169c03840818cce164c2e58a0280ff01ac04580290256080c056807f00022a8c09581ed27e623c203fc06b011600a403f80ad0256199c32681bb26624c0404f81810276133c0f6950d010240f2056c12b040602a204fc041053e2bc2045c07f137e01fc0358041184600a43338c250b962924095809f0b2501ae03f806b184e01fc61280c30fae3fec600406b80d6022c5eb406b8116030c03587d68117022c0f18167152633b42e68c8a811708cc0148439199101fe045932300fe030c3eb80290cce02b428d805f198610a463d40ad81164c8c03f80c30fbe1ccc0148009268a177c6b0846b2a3614ca045d32300fe030c3ef87330052002405b808b081214240a940a980822f42048c0bb0f3101fe03f8ce317ae0b5ca65809703ae1744645407f80be2f5c5bb8b0103d20af4549407d94b2169c46e407191ba2772027c04119850116004938f0b9a2eb201fc0ef0a6900ee224842f06b61082011c22d1035001601f80050c7219f433c8023009e07dc69681d11561008e01d8005015219e401184070c01008e0a28023000a02a431c867d0c6e19e4702861906c20a1a01dc03b00460014054867b0c7219f431b863b0cf2509404480e9050e22b40ab804480773a8c002402382a2001401180f9015218e433e86370cf214ac24f83088047008c31d80050cf619f40564023800a008c0ab814b080e0ff401d80711daa3b4475a84b9025901c631d863704b900ee31d86390c6e360c13c80f3232211a2011c63b0002137c01188771bca3b12011c00501fa118423d400588ea00140a786390c760e6c000810901e9001631b863b09fa0014011814f081a02a431b863b024a1df405f8df5044e3822011c023000a0f240a8814f00c602a431c863b1d9e398c7468eb101d60a3c0d98457020e1ab42068ed102ea089c157807f029a389c01d84c52a960bbc6b2403f815219e42fd40238c76052c23b8479015218dc33c803f1da2094c011403f80e2052a011c0230bf500160a580a90cf217ec002803f056201f46fe915c80fb0c7c05486790bf6177c31c86370c7601c47688ed51b4a03cc06e84bb0706329c3b5846880e302a433c85fb08ee11e40168022807f053c05486370c7600fc7298e8d01223a4a01fc0a902960fd40a786370c7600fc8ae8e5701223a7a01fc14f000a02d40d983c900c602a431c86370c7600fc0388ed11b4a39a425d815501e60374075828f070601f465486ad0a3e041a038c14f000a02d405486390c6e18ec0388d931cc612ec07980dd070600246534071829e00fc05a81b3079218e431d80eb044e0a3c695894f023e1ad412484530dca0734038883d1bfe154440240b58c7602a431b8e651d9e3b54048c2270ef90016054814b07ea11e40a8814f05da00147328ea11daa3a3c0758227051e34ac35a93a105820ce40de8de6800b052c0a7847901520fd423b80051d06394c6ea8e9301d6089c69581b9005a1ad40de81b527420ce414482c0800b052c0a78479015219e42fd8143079206cc0b0803f0122398c76880eb044e0a3c41b8005023d02460548679029617ec23c814f0cf619f431d80911bd639a40dc8bef037a389472583390cca1e0c7164091829e00fc0548679029617ec23c83c9005a05946e68bef0cca02447198e11016a04cc07287e482cb00fc0d980eb044e0a3c08f86370c76147c17e416187ea02a48ae8e571bb200b45f78665037a38ec70d83390f05055e31d813a82a305143b7414f8c6e18ec0a284fd1a65051631b863b0289052e0548dd081cb02a407580e51a9d04ce054821f043a3482048c0a90c6e35d40ab8090824b017431c863b098504261f683e31d4903d674f83e51da103ce9cf8b66817f18e431b863b0efa201c0f6939f19a102b61b081a6815318dc05f8d6f015a02a205fc0a9001237aa056c0091cf902a631b86390152202430c40a9901218dc31c863b03ee051427e8e048123002404b40458c3235b2000c0bf012203cc07a8bf5060e00040a78e7a800302fc07a80f317ea2e8416b80ad0002011405483ad14a2) (ReplayFast.packedGroup 6 0x25c000805f069e00a40fa8f8300f202bc0a9870d01290036025809b03e600a402f8319059a176c00680c50192000404b85010d52021c03c8f9e801b0c6402f85db0c3600343c9408782b223cc0d8404ba66a021c16685db0c020c6416685db08ee56442ca804b03160e42025c319009603140cc8bef1d0d021e2ed82d1266a17bc6f6823f08ee0382040c3110001011e33486cf0ff21b5439986710e6a06240da81b7037220fc36493c50a360cfc2f2832909b2021c2984025812a001c00485cb0cd200940568e3503da068a012c095000e002404d85db0b9600940238081087205aa040c095000e002404d85db0b960094023839d0bbe1322023c53b0b9619a40e8818d036e0724323851b073a4e6c16b8a930f1e179c2f28047255e079c19693170912121c2388148804b0c7404a86690302009405481ca800f017c003831d0101025604a81a90186069c21c8170801300240a640ad801202b2003c009000d004e0048012845b0024abd40978012025a026c009009908ae0048552845300242e0420d80121a92104c0090fd1081e004861883ff002414841fd801256020fcc0090d6507d6004837c83e7002442341f1801224120f5c009122d077e00488ac83bb002447a41db801255ca0ecc0092ab9075e00494ca83ab0024a6141d3801216ca0e8c00911d907360048968839700245e641c980122e520e0c00918ed06f60048b5a8373002464141b7801230220dac009120d06c60048a268357002452f41a9801230d20d3c00919b5068e0048b1483430024447419f8012222a0cbc00916c9064e0048b3a831f00245c3418d801230e20c4c0091939060e0048bea8303002466f4175801233020b8c00917cd05ae0048bb482d30024593416780122f0a0b2c00911ad05860048a4082b30024555415780122a0a0a9c00915bd05460048b6c829f002457c40c780122a5a061c0091a0502de0048abe8163002453640af80122bb204ac0090156017c0a680af14fe012c34e8cbd19320c4c1c18094815f002401480af17cd02ae0048b83015605340f7891715262f9a055c00919b602c4681896301ce176405594c304d102c60048be70012025c53f82d702560b8439287331a062a4466d40af801223cc04b407b8b32000203ac00906250036044868704190026006800900be030c3eb932700f6078ca2693130ee61b3a004c00d00ea0034328817101861f5c9938009015e0c74040807b16460b4a057c8a101ce2d8a004c4950ca200243134081a99e039a01dc0d502b1003601d800d01020024667851b06a5020600494610fbe1ccc3eb80b726b200347fd8c7c80cf33e45bf8bdf061630ba01dc00d01861f5ca818cf91d5e324a006c0c30fb200345328028801b003401d8067010202bc04d800918162ffc60294610faa4a6c28d87ef180d026e025869c8103002411981e301861f5c3d1925301022eca006c00d0012321432186550fb200a44318a3a810308cc2aa80c2801b0024a3087d525361f5c3d1803b0102172c92981e3046600346ef8bab27ba35ca040cc8108b22eca01dc09b01861f5c3bb803b000200a420181af09be020463c84e517510206061860b0fad00ee1e480c30fae4c9c3ec802902e229942e5803b15c23a9c5db403b81861f6404d8a650fc21cd43ef87330fae00240408ba9153a2e2c440930907ba031c01d40818136030c004854b10760204212409b833e030c3eb81e300121e8c929809b18ea08ec214409b83c6002406187d71a1a0e0c3d19253257a04bc4f040678942070406187f700ce05c42e58b8501022c92033d3130ae21b3a01dc03b1b4d012e04d867306360b341438361013619cc18d82cd04fe289414380b10492149c0b584bf00ce0a34a11811106720d1437e800f0846501ca048e37088e012a04dc09b0cea0b2c1b093ac813705ac19c814f0836003c04d867506360d3413a945d0345026e209869f00d20924293828f2812501c22381cb0135053e1a28110829b33dc0148cd114ba05320a5c14b04b6524a0a6c485256232420a5c25903061bcc37a92fd0e7e0b9412b833e828f12040d041459e3e14147bf41438bb6031203fc1470001005600a874c8073307c03f8c1b17fe19a40a18ab5007223720a1c53b0cd21744012864b028a050c3e5414587060dfc0d79331000101fe0208025984226f4012814518350096012807f11ca19440734025804a257c32881af137604bc2d593ba828b002460f80c30fae1e8c929814383da2ad203fca470466078c03f4005800a08ba099c0051b0904b60028548824b00141da411f800a0722084c0050711041e002858481fb001418140f5800a2502079c0050f7d03be002954681d3001462c40e5800a263a06ec00506d103160028684816b001431a40ad85ae2faa04fd0f72192141487a407185ce2212027c4dd2789011622f81be80530114991804f008a01c4014804f00022adc61285a70f0a2e42014c04f008a00a499189be805300a404f851b009e02b4022409f809e011404f80ada646306204fc04f008a027c056830f035d02b626e8d9d1d29027e991804480d710cc231404f809e027c056806b0052199c02280c50ba607bc39080dd15461a4c39d851d0b4e02d206ec66728722b9204fc06b009e00a40f7872117a6170c551406b80d6037418e8029008a039402780ef03da)))) (q (q (ReplayFast.packedGroup 6 0x4532009c09d00ae003400980510136017c10381f70132020406982d108f20414121867f010602e400b807121e502661b9802904aa43da02fc09d0102013402b800d013a081c0048513012a05ec040805b067202640eb80570152072c0c1822d0c8e0e74a84878f0b26017c2f393e2815355d416b82310e4636c4072871b086e351204cc159013200a2028c057001a027400480510452032c04e800900ae00340288229031602fa04ec01300ae0034030408180ae00340ea405b80ae0034009818f00b6018697586e080b7015c00680090cce06f458e8727040e51340b4404b8316450a009c04b0025014606381a3029e054c0fe85d50101004e028805b0bb219742a192db0025014602d805726260144030839926ca004e02d931300a2015c2ec8b81002600a2030c0570bb22e04a548029021a004e04a842b04aa49fc00991e080a3082402b802d01ce027403094a9253e00a40f1862f016612cc06b81d5012e01442c9406180ae0dd41c98060813b015c01680e70c561d7ca54859d06ea0186117809c80b7015c0eb800d03d602541048009033208242cd81f90686053a02bc05b00c2012c054805702cd02a6054812f012d02a60eb805b00960184115407183ae4b3202dc06100b601c41ae809680e3075c030817503b6032202dc05b00e2064c0c68667035e01840db87e70e0e02b2038c05b031a199c03081c9259a55d405b405b80b601c40b3817505ae0c9405780a9032d02be0ba832500c21eca054c835015d01c602d81d700c201c42ed831d0fce1c1c05480ad8bb60dd41c180091d76159c104880f012a07c41a580288153075c0c480a902d501c603081d706ea01c471a8a93015a03fc0e5407183c652a4103405b80c201c4098812b00b602c42c9814b03d206c2058c6670c1e05240d1815709a21c2a02dc06100b6199c058412b831e08349e48150816304ac05880ff02ad05263338180826301c40cb806102ea199c367873b0d2602ba038c06103ae01c40ba802b02cd01c60eb80610d361de4098807110a6072a098c0612736075c2ed806100b604c419281dd030d0186014814900c205aa0a4c14900c207020a4c2d71bee025a095c1310295015e02b8a9281cb55d40f4826081b7145c0e3405b80b605d205fc009224e0252055d0ed250a141493b40a59df6418c11b9058813b07f404e40a39f2614147cd4051812a01440a4947280f744c4896850521a501c60b0813102cd01862e68094809b054c0b5804d1525004e20c801280bf11f4133802880b704c40ab4057832e07a40574051825606aa013cfa310463c8a012c025224a44cc11b8f30804b009411f824b1e6900967978239225100862da824b0b7900060108041004200043258025004e144c9918e2f266224841d8807103f617ac0289505073e1e5424680dc80a30e9431e848b0205009e01080010c964cc4014802711b205da013c0210002192c99e84270eca24847178025073e01c406e402580420004325801b072a0174028805b00ae1db471789212972109c014932300e21e5401381770eca009405a856300be09f415a80610452286450f8a290872285a030ca69147a29ec17f8a4a80bf23dc04f402780364cdc720402591be08dc474402186ea0004010802508020e541fa8027009a00240eb809500ea097a026c1ed0011009e004846b005a068c0a98667009a012c0638e43004e06c2026c153034611ac01680b7009a009e1d88060804b00840048229004a00240a985d10fe602dc0d1866708d60dd402680bf088a05ec28981e3040e028c0ee87290bb6039414340258042012c103800904520dd402580c70ba6068c33387cb0a7602aa010c00125d6009c3ed85d9267a109c0108300800300041048025034607e41178393001100960008209004a01ec0b1822f014a017c05b40a582c6009c104822f0cce11ac1ba809d82a6031c72181b080f7199c000820906ea0e4c004853900f607ac0a6407b8726009400082090012166c02580b6804b0004104866708d60dd40128163045e054c01381b11c86001c0634025800208242358375072600242cd8153017e01340128206809b17440cf83390cce06c40268e4306520c9c2228429262e029439d851f013a0cfa000c25708d60dd4020864d061e4c0403d822f099e2bcc58580d10c4206e428d85330f321e6c99387570eb600042668f1501b5095e99181c704ae2aec5878439154d095e0e390cd09ee4c8c114804119ea30ac21c8bda84ab146428b8180819706f40c486670195074e1e481d284a70f241d7400187e20002125c3d300010926239800084830f3c000423f87aa000211dc3e1000108e61f58000846f0f6c000423387ae000203cc079000108be2d080008453169c00041f587be00020f9c3cd0001077e1f2800083a3138400041b9875200020dac0f704f5014e3408052835320a465c40c388ee030a073c04101cd069e27f800080a719fc02941a183061b8411681f1126608a20ccc0090a72081c9de418b86fe00020b8c27100010596511898511e62a920a6c2070f95026e0168165012a026c0044149883200a2070c46f000103263e081ae818717b42fc409b8f0a068203ec5db0861012e006804b0002017c0048319012e140c96383470136077c09d8efd00f201f4057409b8632176c006804b258e140c1a385e3018a) (ReplayFast.packedGroup 6 0x20c07280990006001c01d83c3128e394401883630052014699b80268077394400894f50015004602f805a80173e049288237248d001e003808100ea026c00584e901a1002e003800b012a0342003c0750006001ca3792e7027621741b081151e661802003c0070006002c00484d5010e3d0a003c003000e1ebc97380d3007601d442e94ed0232045c02e8212800f000c00580750022020c02882a10b7a0b9c107813b01f2001c93581070566102a003d4850b7a001a07cc0b71e61014615094ed042500ee028803a80cf014403340f780a21e5207ac05102350126028804881d70144a0c40e780a20d7a072c051066d037e0288be281af0144a3e40cb80a24f42064c0511a7d031e0288570800f0e9400340c380a206a205fc051038502f60288896817301446b540b780a24c0a059c0510a2102c60288e74815f193400340ad8c96001a055c4f7000d02a60288c0a814f014461640a580a22ae2051c051035d02460288c04811f0144601408580a206ea032c0511371018e02889c080b301444e1404380a22af2020c051185500f60288990805b0144617401b80a230da00cc051186500460048d351e863dac1118f9c8017000c03980110016006400d8051000e020c19b800909aa03d427b82b30821006e0439141043e45ea00cc007002e13dc04184cf01a2020404d8091014a3a52005c0070036004400180830016006417782eb005a47ac27b910b027606540c88185069205ec0628d311ff2436c51291c50086455c69a85dd10650066003801100e6000c041864d05ce006401e82b301ba256c0848356807b001c041800300e6004400c864d05ce104420584f70776160408480ef0925006600382a10079002e003801b002201cc001808300320a84005803d81fa084c15994ed09ee1042005c00700a215a4001801b0032193404182eb0542018c0398041266234d49d78357017a17e42ed889f00ca038c8b3917d001645e200cc00723fe004403980d1044a455c69a81cf10660a4c1aa85dd00323914047840a805b47f40aa90928037006c01680750036086c146807300064ebc00484d522f617a48b5840b1a561ab49b9820b0ad215b4401917c805b086c075803d0202078200dc075000653b400d8059000600b400d80eb0146450401e88b70d5e4fd409d817b010a3fbc0c8910081470ad44ae8003056a004404182b305ce017608385fe805b006c15a8073005a0164205805d24d617fa047c17901be084a02ed1a7228246d469585510d6a1b940e94059844e08848bd402da9da000a00dc0030036135402c801100e61044205813b29da04f43af811525ca0bec0ca807b0051006e0038003056a004400c91b50526010402c83a28033001c0e78d35106617742ad838f0036192c09f80ef063a0064630401b800e073c02c816d0c9a03ba001c00720c601740018041010200b477d8225003500b600380510006418c02e8081011e412c2888041005a03ec9ec90450432006e0fb903e8007001c051801b1b02020c02085db0bf2029c061800308ce418482c84b920be196c09640a7838a418a02ec051000e028c02e8083013611fc19b9301099e126c052c7770f325282001c0a30bb617e423380028147017404180a3012301440038ae301a20cdc98084cf012214d2051d063011e0144825947d2071023e10e82270446411477d842d207d0176003830f0037418c05280a32096006c82a81df06563bea00dc0a50146412c004808f1df61f1c00d805d207e089402887f5280a034473a8746814b4164052823303e6417c74490548147028c82a81df06ee3bea051cdbb1cd5027626780988137014404b81af0a6a4ee43d085c90e6a1a9a04cd301000d025e9e680068073014401c40958dc614d2023c051008d021e04391b5044a088c7aa92e7098d021e10c8217042a3e7497391fe810705040034081800e020c57780d10c9a010499880811615020e0048b0b15c20e0c2e8835d01a1020657085d115f6074407085891b5101d6187800680e3001c0208ae680c3022c162402f800e3ccc07b802e80bf077c0f98f8880b749941208f9c804300841e34027804e015c02d805f03be028c790405fa4961414871405b847207d40a2405780ae08e40fa8f8480af3e6c0ef924e804f009c496823b015501469918006809f07b41c6404d825e02ec2d8404b8a32553a023c1850375005e866800680271a2c003400d8ba2172c56e40098082001e0068009000e015a006c00d002606dc0068013032617540c680170051004e01481d50025005e0068017008e025200bc01704aa0824a5f8094802f002403080568027004c0048057030607340c0825501ce121428581568027002402b80130396191c29187b103b24bac0d040138cd600aa004c075012e002433380170096013c009400983ae00240c4818108521e6404b84dd105a00a2025c7c1002d00762e8804a802f003401c818d0a3606dc0e480090ba2191c3338b1d0f1e1c9ca2681ed03fd004e0c083250395003604e8057001a081c02f808100b6004c15a809503ae013405392a504620582009c057001a017c04e820703ee016c04c80970026005c07c801c802f005c04b401380ae003402f809d040e07dc02d8099012e004c00bc017003b00a412a918122b63d141138086802f4afc00e8029048a09547f4915b049a)) (q (ReplayFast.packedGroup 6 0x88c9c240238012003c05f801500c604bc17287250e5e02bc04e80219c0200a200fc001001e01c200ac00f002a00040078009026d005600080a3003a191459880091779003e000800f002a172c2e88c74802b005400f859b0cce153a00fc001001e005456980010ba200741ce8ae2802b003c00a800115dd0056000859b03da005463c400f801e04bc01089e5003e07b42cd80148043003c097801f03da166c3338a2b277e278200ac5d10141003e00f802103da151c2cd81ed257a14e43378a2f001e0b941bd83850e3a1c94397801510a627fa00ac7f90f5a191400e868f0aee008c00a847f0a6d008e16c84830c2d008600f80af013a00842cd81ed257a047429c80230aae0dec1c28e4d05ca1c943978e950936120c64280158ff21eb400e868f0aee15e422b80690402005412940238f521eac3978727282900862cd85390116081200fc0d1015e0274040801f070617446bf9256803f0344040954515a9005e05282031549004601e81ef0939003e1148060800f14640144003a72218343078df8800301d401080170052000c0008007001e145c28c804b179e23cc537400fa26244e40fa911e800f133c057846b112a04440b8845f10d20114099801f06de19fc34180070abe06d408185d700fa020408993b8800300840148c47001e000479a91390a32012c03c8080801f005c2548c470946008401480030022009425881bf01b2111c024846726be003c39e803b033615ac135808102ca146403d809f2206446c86a824903ce3462008c6890022311c213802480231a24008802716d6023400f80d528690046344889502e1000e00195510006005c00880290042008c9a5802f00620004453804b227100c62488c8e805f04d499b40238042144c0018029002e00443b2802f063a008c018819d2a0a05c2018c017095a00c2017c02f018900c600b8011004205c4011c00308d6005c0088513005219ac26780211082248443480330062123c1b78719266e014c3b2855f1a0e017c01d8211019616fc04081130a321e9a001c017002200a40108023024e12b400180e10112015c89c4023806a008c28980210e320f0c96c8049001e00dc11a8046806f4d2c99b811f05ba41b201ac017002200840124023802e0044344949d004d008607b8085000a02c41e28ea301d6008400291a50d3a02da00ec5e10cce177c02180af0132133c00e8023063e00d42ed85f908d6093a01ac009160e2a542e987c080471784021801d00122c1c3338023056a2aa41288735163a2b72011c5df0bc2010c00e802300122c1c2fd8d490ce6176c02a861f006a0c945544035a2d215b489f402380122c1c01a80230bf6176c30f87211551008e2b48009160e14e40118aa9056a19142b48667064a0b5c128841b0e761f4401b401d815e026426780090bc2199c02c822f00b601e4504801d13c1016e2ef85e1008615a40578099099e016402e822f00b63e3c03781b9006a3dec1928bca80bb0234195889522b10166004807500b2166c02e8a0880b3016450489ef13c208f44fd405980b2017665a9545199d0166333854f0ba23204aa28c7480ab00240fb85db035a050a021c0550bc2010a02ac5e100b2015401c81b9045e15a42ef8079002e016c7c788af065617fa02dc967078a17f42ff85db016501562f080af001201d404c80a30072133c02a8e950ef61ddc38494550b92224405340558012199c03180650b36237201dc05d010500de07e8082806b0bac041400785ce020a002c013000a11ac00484cf000e2d649898da8800f004c002861d01d60ec4123800901ee02ac042846b099e0c742ed8055056a17d408780f300521e2c0f18007262600dc01a804b1d7a05ca01bc0a3049e50dc2e880c2806b1204097945b29ee1c3c3f680f4800f016c04485330f324c9c3bb94e102e50016041800501d6021c6e1887a800b020c07580871b860ecc04180eb010e370c3008083017a02b43398005000e0b9c07480dd004f102c03f40078a8a004c05880ad0b220eec69c836d06d613ec25a80270051001604185c90026021405e80b9010e00240fb80eb1b8602b400283a101a200d400380ab0db252ca01ac0bd000a17240418013010e00240fb80eb1b86021405e83a101a202c406f80070156032496c92fe800f020433386cf0e7600ec19e950d10550016041820f0ce6021405c80eb010e370c0568005006a17fc2bf8006800b020c1738673010e004c0758dc3016202b401b80ab024a01fc2518004806f020c04380eb1b8617fc04180870d760b9c17782eb0ce6161c0838f0b0b92021c00980b101d6021400484cf0ad250d40d38083262611f401b8dc308160dd44ec815f12d6038c03387e71bae4f14a068b5f17720c5c6524067a62607dc040810b00ce1fc42578821036656ac07880cd06622d4409c4005800a17fa044c5191609021e2ed80d70c01016e051882f18f101463339391025e03fc4ed404781660d9a013c04725ae009a003c0ef000e1f2201dc0a3017e542a008c0891d123a8c728843e80173a541c6804d0efe0884a1040078246048405a40038076004c0148083000e00440018e510b7a039401d84ad094a002c02d81171ca2002c344805080bf024c2b5405b8d12049405a80d900521b640bf80268023001c27d805a80170044005405d85ce042202dc0130077) (q (ReplayFast.packedGroup 5 0x8400380010026133c018800b006a172c71486cf286e1f0428f85210dba1e64147803f02ba056c09480ec800f00240018023004e006a002c0730012005400780050cce00340038013099e002c01a85cb005600ca00ac005000e004c2678015002e00160068029000a284400e804f01010016004800f001a001433485cb0d9e1cec19f8081044e4f02014c00d13fe006466e84f5019d005e0038013099e00da006c009000e540c00984cf001e003400d8a0b19a6543420e8e94801b001c00680d10012005c013400d800e0034013c009001e004c267800b0071003600480070026133c01b80bb0e760034013838d01cd009e004800f000a088419f400d80120cf400740078006001c00681c72a8a004601884390021003600181c7000e00bc2688036800f000c003800d003e00a464b866b01b617440a3400d801233d2003c007038d001604b8004800f133c00984d1003d0016004800f00120014333803d001600e401a85cb000e38a2005c51b278a14bc1ec85c90f2e0ad494d86a0800b0024013800d000a00b4005801a800b00f400c8003003e00146898041803a172ca778028807b0134013c009006e282c4ff8027092e00ee50880c113c900de0108025001203fc2e4806d10961ddc03b4025801227dc4fd84970ec6276a010c009004a00ec24b8a930349003600480d10102013401b8021001a4f12000c00129b500ee000886680730004650403780022b8a01ac001194900ce0008bb880630004051402f800227b2013c00113e5009600089ea80470004659402180022b9a00fc001197500760008cbe8037000465c4019800232a2008c001177d003e0008039001e028c00180110bb600a400e801b012201ac00c401b800200e40518013099e4bb43ba87772616515494880a90832006a00ec0010072003c051838301ea1344a2a87771d2a0192008c0010072003c05180c700220e0c07a84d100a10046989800101460d74008400f80c600040018041014e028c056809d025e07940474003800200740518003001e00240578063005a176c04e80bb0002028c0368038803b000400f800f015e0024010801d197213a4005401d8c8a007404e82c300510086004800f14162824014816f13bd002e0058cd2803f003c00f80810012034400bc12f002d005601480bb0f321eea001c001001e000c040800916fe282c65c802d021604bc15b85f28007005401080af01a2027409780090226000a010c0090046003c00a8025064a06940978015015e027401382e50e4a1cbc0104027801e07a40148b5502de2dea012c01d0c8a05f434882b70ff21fec4ce93270eba04bc17082e50c26) (ReplayFast.packedGroup 2 0x8009000600145054001800600040028497007627fa001c0af013a000c00286670002009423f80ff278e172c4f04005800a001a001c0050002000c004800113ee03fc4258a08800f0004001c4e9009900060018001003e00440e34001800e004c26780010016010400c400b800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35865 : (runProg 6 (evenMask 217) (s35865,get4 s35865 0) p35865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h46 h48 h64 h76 h79 h84 h90 h91 h93 h102 h107 h109 h112 h116 h117 h120 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u111 := (R (R (R (R (R Z2450 u79 79) u107 107) u109 109) u112 112) u127 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35865 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3931 u102 102),(R (R Z6999 u28 28) u116 116),(R u1 Z4 1)⟩,⟨Z921,(R (R Z4877 u76 76) u109 109),Z7726,Z921⟩,⟨Z1855,(R (R Z5600 u102 102) u109 109),Z1855,Z1855⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6380,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z166,(R Z4168 u84 84),Z7223,Z166⟩,⟨Z1125,(R (R Z5053 u117 117) u127 127),(R Z7844 u116 116),Z1125⟩,⟨(R u57 Z2089 57),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z6568 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4531 u102 102),(R Z7418 u16 16),(R u71 Z369 71)⟩,⟨(R u91 Z1391 91),(R (R Z5170 u84 84) u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z5868 u127 127),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3505,Z6748,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4758 u76 76) u84 84),(R (R Z7564 u111 111) u116 116),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1726,Z5305,Z1726,Z1726⟩,⟨Z2655,Z6152,Z2655,Z2655⟩,⟨Z3716,Z6858,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4008 u76 76) u102 102),Z7059,(R u65 Z24 65)⟩,⟨Z982,(R (R Z4913 u84 84) u109 109),(R Z7753 u28 28),Z982⟩,⟨Z1894,(R Z5623 u107 107),Z1894,Z1894⟩,⟨(R u121 Z2954 121),Z6428,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4212 u102 102),Z7266,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5755 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R Z6618 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4590 u107 107) u109 109),(R (R Z7466 u16 16) u116 116),(R u65 Z430 65)⟩,⟨Z1555,(R Z5229 u93 93),Z1555,Z1555⟩,⟨(R u48 Z2411 48),Z5986,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3566,Z6774,Z3566,Z3566⟩⟩,⟨⟨Z701,(R Z4782 u76 76),(R (R Z7595 u28 28) u116 116),Z701⟩,⟨Z1762,(R Z5527 u93 93),Z1762,Z1762⟩,⟨Z2676,Z6216,Z2676,Z2676⟩,⟨Z3764,(R Z6879 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4068 u93 93),Z7091,(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),(R Z4977 u93 93),(R Z7780 u116 116),(R Z1072 u117 117)⟩,⟨(R Z1948 u46 46),(R Z5661 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3020 57),Z6468,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4387 u93 93) u107 107),(R Z7287 u111 111),(R u7 Z308 7)⟩,⟨(R Z1207 u56 56),(R (R Z5126 u84 84) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2204,(R Z5788 u127 127),Z2204,Z2204⟩,⟨Z3378,Z6670,Z3378,Z3378⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4646 u109 109) u127 127),Z7496,(R (R Z492 u76 76) u90 90)⟩,⟨Z1635,(R Z5249 u107 107),Z1635,Z1635⟩,⟨(R u121 Z2541 121),Z6032,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z6799,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),(R Z4832 u76 76),(R Z7631 u111 111),(R u1 Z814 1)⟩,⟨Z1814,(R (R Z5547 u93 93) u117 117),Z1814,Z1814⟩,⟨Z2741,(R Z6284 u111 111),Z2741,Z2741⟩,⟨Z3817,Z6897,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z88,(R Z4121 u84 84),(R Z7164 u111 111),Z88⟩,⟨(R Z1101 u30 30),(R (R Z5011 u102 102) u127 127),Z7823,(R Z1101 u30 30)⟩,⟨(R u71 Z2013 71),(R Z5694 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3120 u128 128),Z6516,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4432,(R (R Z7360 u28 28) u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5147 u84 84) u102 102) u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2251,(R (R Z5824 u109 109) u117 117),Z2251,Z2251⟩,⟨Z3437,(R Z6716 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z603,(R Z4715 u117 117),(R Z7526 u28 28),Z603⟩,⟨(R u1 Z1678 1),Z5271,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2608 u116 116),(R Z6096 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3665,Z6823,Z3665,Z3665⟩⟩,⟨⟨Z859,(R (R (R Z4855 u76 76) u102 102) u117 117),(R (R Z7685 u111 111) u116 116),Z859⟩,⟨Z1831,(R (R Z5577 u93 93) u117 117),Z1831,Z1831⟩,⟨Z2836,(R Z6330 u16 16),Z2836,Z2836⟩,⟨Z3864,(R Z6940 u16 16),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u76 76),Z7018,(R u1 Z12 1)⟩,⟨(R Z941 u27 27),(R (R Z4890 u76 76) u117 117),(R Z7732 u116 116),(R Z941 u27 27)⟩,⟨(R Z1865 u116 116),(R Z5606 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2941 57),(R Z6394 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4176 u84 84) u117 117),Z7232,(R Z190 u84 84)⟩,⟨Z1129,(R Z5061 u84 84),(R (R Z7849 u111 111) u116 116),Z1129⟩,⟨(R u57 Z2099 57),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3229,Z6580,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z389 1),(R Z4547 u102 102),(R Z7437 u16 16),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5181 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2316 u46 46),Z5960,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3521,Z6756,Z3521,Z3521⟩⟩,⟨⟨Z682,(R (R (R Z4764 u76 76) u84 84) u117 117),Z7579,Z682⟩,⟨Z1736,(R Z5509 u93 93),Z1736,Z1736⟩,⟨Z2659,Z6172,Z2659,Z2659⟩,⟨Z3735,Z6864,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4016 u76 76) u107 107),(R Z7068 u16 16),(R u65 Z28 65)⟩,⟨(R Z991 u28 28),(R (R Z4920 u84 84) u127 127),(R Z7758 u28 28),(R Z991 u28 28)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5631 u109 109) u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2958 121),Z6436,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4239 u117 117),Z7274,Z268⟩,⟨(R u71 Z1169 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,(R (R Z5760 u107 107) u127 127),Z2173,Z2173⟩,⟨Z3337,Z6630,Z3337,Z3337⟩⟩,⟨⟨(R u26 Z443 26),(R Z4615 u107 107),(R (R Z7472 u16 16) u116 116),(R u26 Z443 26)⟩,⟨Z1563,(R (R Z5234 u93 93) u127 127),Z1563,Z1563⟩,⟨Z2427,Z5994,Z2427,Z2427⟩,⟨Z3589,(R Z6782 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4817 u76 76) u93 93) u107 107),Z7613,(R u7 Z716 7)⟩,⟨Z1773,(R (R Z5532 u93 93) u102 102),Z1773,Z1773⟩,⟨Z2686,Z6232,Z2686,Z2686⟩,⟨Z3782,Z6885,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,Z7114,(R u1 Z45 1)⟩,⟨Z1076,(R Z4983 u109 109),(R Z7801 u116 116),Z1076⟩,⟨(R u7 Z1981 7),Z5670,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z6484 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4392 u93 93) u109 109),(R Z7293 u16 16),(R u7 Z315 7)⟩,⟨(R u120 Z1217 120),(R Z5132 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2212,(R (R Z5794 u107 107) u109 109),Z2212,Z2212⟩,⟨Z3385,(R Z6682 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z514 u27 27),Z4688,Z7503,(R Z514 u27 27)⟩,⟨Z1644,(R Z5254 u117 117),Z1644,Z1644⟩,⟨(R Z2556 u117 117),Z6048,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3635,Z6805,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z827 1),(R Z4839 u76 76),(R Z7645 u28 28),(R u1 Z827 1)⟩,⟨Z1818,(R (R Z5553 u93 93) u107 107),Z1818,Z1818⟩,⟨Z2772,(R Z6300 u16 16),Z2772,Z2772⟩,⟨Z3824,Z6910,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4133 u84 84) u93 93),(R Z7195 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R Z5023 u107 107),(R Z7827 u111 111),Z1106⟩,⟨(R Z2024 u111 111),(R Z5701 u127 127),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6526 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4448,Z7378,(R u7 Z338 7)⟩,⟨(R u91 Z1370 91),(R Z5152 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u48 Z2255 48),(R Z5830 u109 109),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3446,Z6731,Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z4732 u127 127),(R Z7537 u116 116),Z615⟩,⟨(R u65 Z1695 65),(R (R Z5277 u107 107) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6111 u16 16),Z2613,Z2613⟩,⟨Z3675,Z6832,Z3675,Z3675⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4860 u76 76) u109 109),(R (R Z7695 u28 28) u116 116),(R u26 Z875 26)⟩,⟨Z1836,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1836,Z1836⟩,⟨(R Z2848 u56 56),(R (R Z6340 u16 16) u111 111),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3874,(R Z6956 u111 111),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3994 u76 76) u93 93),Z7026,(R u1 Z16 1)⟩,⟨(R u91 Z961 91),(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z7743 u28 28),(R u91 Z961 91)⟩,⟨(R Z1870 u116 116),Z5612,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2945 57),Z6406,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z194,(R (R Z4186 u84 84) u127 127),Z7242,Z194⟩,⟨(R u7 Z1139 7),(R Z5067 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z5741 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3233 u64 64),(R Z6592 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4551 u102 102) u127 127),(R (R Z7447 u16 16) u28 28),(R u1 Z405 1)⟩,⟨(R Z1469 u30 30),(R (R Z5188 u84 84) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,(R Z5970 u16 16),Z2321,Z2321⟩,⟨Z3528,Z6760,Z3528,Z3528⟩⟩,⟨⟨Z689,(R Z4771 u76 76),(R Z7586 u116 116),Z689⟩,⟨Z1746,(R (R Z5513 u93 93) u109 109),Z1746,Z1746⟩,⟨(R Z2663 u116 116),Z6188,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3741,Z6868,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4033 u76 76) u117 117),(R (R Z7072 u16 16) u28 28),(R u65 Z32 65)⟩,⟨Z1032,Z4931,(R Z7762 u28 28),Z1032⟩,⟨Z1927,Z5645,Z1927,Z1927⟩,⟨(R u121 Z2962 121),Z6448,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R Z4251 u127 127),Z7278,Z290⟩,⟨(R u71 Z1175 71),(R (R Z5116 u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,(R (R Z5767 u109 109) u127 127),Z2185,Z2185⟩,⟨Z3353,Z6638,Z3353,Z3353⟩⟩,⟨⟨(R u26 Z459 26),(R Z4630 u109 109),(R (R Z7480 u16 16) u111 111),(R u26 Z459 26)⟩,⟨(R Z1578 u27 27),(R Z5238 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z6012,(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3609,(R Z6788 u16 16),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4822 u76 76) u93 93) u117 117),Z7618,(R u7 Z723 7)⟩,⟨Z1788,(R (R Z5537 u93 93) u102 102),Z1788,Z1788⟩,⟨(R Z2691 u56 56),Z6248,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3789,Z6889,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R (R Z7134 u28 28) u111 111),(R u65 Z65 65)⟩,⟨Z1083,Z4997,(R Z7810 u116 116),Z1083⟩,⟨(R u7 Z1990 7),(R Z5675 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R Z6496 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4406 u93 93) u117 117),(R Z7301 u16 16),(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),(R (R Z5137 u84 84) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2243 48),(R Z5805 u107 107),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3413,(R Z6694 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z548,(R Z4695 u117 117),Z7513,Z548⟩,⟨(R Z1655 u128 128),(R (R Z5259 u102 102) u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2576,Z6060,Z2576,Z2576⟩,⟨Z3647,Z6809,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),(R Z4844 u76 76),Z7667,(R u65 Z843 65)⟩,⟨Z1823,(R (R Z5560 u93 93) u109 109),Z1823,Z1823⟩,⟨(R u62 Z2789 62),(R (R Z6310 u16 16) u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,Z6920,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4139 u84 84),Z7204,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5030 u109 109),(R Z7832 u116 116),Z1112⟩,⟨(R u48 Z2045 48),(R (R Z5708 u102 102) u107 107),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6544 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4466 u127 127),(R Z7398 u16 16),(R u71 Z361 71)⟩,⟨(R u91 Z1376 91),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u48 Z2260 48),(R (R Z5837 u109 109) u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3452,Z6736,Z3452,Z3452⟩⟩,⟨⟨Z623,(R (R Z4743 u76 76) u109 109),Z7552,Z623⟩,⟨(R u65 Z1703 65),(R Z5286 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,Z6120,Z2625,Z2625⟩,⟨Z3691,(R Z6841 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z897,(R Z4866 u76 76),Z7713,Z897⟩,⟨Z1840,(R Z5589 u107 107),Z1840,Z1840⟩,⟨(R (R Z2877 u117 117) u127 127),Z6352,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3878,Z6976,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4000 u76 76),Z7048,(R u65 Z20 65)⟩,⟨Z974,(R Z4908 u84 84),(R Z7749 u28 28),Z974⟩,⟨Z1879,(R (R Z5617 u107 107) u109 109),Z1879,Z1879⟩,⟨(R u121 Z2949 121),Z6416,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4199 u93 93),(R Z7246 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5072 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5748 u102 102) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,Z6604,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),Z4570,(R Z7454 u16 16),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R (R Z5224 u93 93) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2404 48),Z5976,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3547,(R Z6764 u16 16),Z3547,Z3547⟩⟩,⟨⟨Z693,(R (R Z4775 u76 76) u107 107),(R Z7591 u28 28),Z693⟩,⟨Z1758,(R (R Z5521 u93 93) u102 102),Z1758,Z1758⟩,⟨Z2669,Z6200,Z2669,Z2669⟩,⟨Z3759,Z6874,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4043 u76 76),(R Z7077 u16 16),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z4968 u93 93) u102 102),(R (R (R Z7766 u28 28) u111 111) u116 116),Z1046⟩,⟨Z1934,(R Z5652 u127 127),Z1934,Z1934⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6460,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4380 u93 93) u102 102),Z7282,(R Z297 u102 102)⟩,⟨Z1199,(R Z5121 u84 84),Z1199,Z1199⟩,⟨Z2194,(R Z5778 u127 127),Z2194,Z2194⟩,⟨Z3372,Z6654,Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4636 u109 109) u117 117),(R (R (R Z7486 u16 16) u111 111) u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨Z1606,(R Z5243 u117 117),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z6024 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,Z6794,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z4827 u76 76) u102 102),(R Z7627 u111 111),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1792,(R (R Z5542 u93 93) u107 107),Z1792,Z1792⟩,⟨Z2731,Z6264,Z2731,Z2731⟩,⟨Z3801,Z6893,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4108 u117 117),Z7153,(R u65 Z69 65)⟩,⟨Z1092,(R (R Z5004 u102 102) u109 109),Z7819,Z1092⟩,⟨(R u7 Z1996 7),(R Z5682 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6506,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4418 u93 93) u127 127),(R Z7322 u28 28),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5142 u84 84) u102 102),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u48 Z2247 48),(R (R Z5810 u107 107) u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3428,(R Z6708 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4706 u127 127),Z7518,(R (R Z569 u16 16) u28 28)⟩,⟨(R u1 Z1663 1),(R (R Z5264 u102 102) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u58 58),Z6076,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3656,(R Z6816 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4849 u76 76) u102 102),(R Z7675 u111 111),(R u65 Z851 65)⟩,⟨Z1827,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1827,Z1827⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6318 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3860,Z6931,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z161,(R Z4150 u84 84),Z7211,Z161⟩,⟨Z1119,(R Z5043 u117 117),Z7836,Z1119⟩,⟨(R u120 Z2075 120),(R (R Z5716 u102 102) u127 127),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3204 126),(R Z6556 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4495,(R (R Z7409 u16 16) u116 116),(R u71 Z365 71)⟩,⟨(R u91 Z1384 91),(R (R Z5163 u84 84) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z5859 u117 117) u127 127),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3498,Z6742,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4751 u76 76) u84 84),(R Z7558 u111 111),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1714,(R (R Z5291 u109 109) u127 127),Z1714,Z1714⟩,⟨Z2635,(R Z6132 u28 28),Z2635,Z2635⟩,⟨Z3710,(R (R Z6846 u28 28) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4871 u76 76) u107 107),Z7719,(R Z913 u84 84)⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z6364 u28 28),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨Z3882,Z6987,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3966,Z7003,(R u1 Z5 1)⟩,⟨Z924,(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z7727 u111 111),Z924⟩,⟨Z1857,(R Z5602 u102 102),Z1857,Z1857⟩,⟨(R u57 Z2938 57),Z6384,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z180,(R Z4171 u84 84),(R Z7224 u111 111),Z180⟩,⟨Z1126,(R Z5056 u127 127),Z7845,Z1126⟩,⟨(R u57 Z2093 57),(R (R Z5723 u102 102) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3209 126),Z6570,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4535 u102 102),(R (R Z7420 u16 16) u111 111),(R u71 Z370 71)⟩,⟨(R u91 Z1392 91),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z5871 u117 117) u127 127),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3506,Z6752,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7566 u116 116),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1729,(R Z5308 u117 117),Z1729,Z1729⟩,⟨Z2656,Z6154,Z2656,Z2656⟩,⟨Z3719,Z6859,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4010 u76 76),Z7061,(R u65 Z25 65)⟩,⟨Z983,(R Z4915 u84 84),(R Z7754 u28 28),Z983⟩,⟨Z1895,(R Z5626 u109 109),Z1895,Z1895⟩,⟨(R u121 Z2955 121),Z6430,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R Z4224 u109 109),Z7267,Z247⟩,⟨(R u71 Z1163 71),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,(R Z5756 u107 107),Z2164,Z2164⟩,⟨Z3326,(R Z6620 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4592 u107 107) u109 109),(R Z7468 u16 16),(R u65 Z431 65)⟩,⟨Z1556,(R Z5230 u93 93),Z1556,Z1556⟩,⟨Z2413,Z5988,Z2413,Z2413⟩,⟨Z3568,(R Z6777 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z702,(R (R Z4814 u76 76) u93 93),(R Z7596 u28 28),Z702⟩,⟨(R Z1763 u102 102),(R (R Z5528 u93 93) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2680,(R Z6224 u111 111),Z2680,Z2680⟩,⟨Z3776,(R (R Z6881 u111 111) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4076,(R Z7097 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4978 u93 93) u127 127),Z7787,(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1949 u46 46),(R (R Z5662 u102 102) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3021 57),Z6472,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4388 u93 93) u107 107),(R Z7288 u116 116),(R u7 Z309 7)⟩,⟨(R Z1208 u56 56),(R (R Z5127 u84 84) u102 102),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2206,(R (R Z5790 u107 107) u109 109),Z2206,Z2206⟩,⟨Z3380,Z6672,Z3380,Z3380⟩⟩,⟨⟨Z493,(R (R Z4647 u109 109) u127 127),(R Z7499 u116 116),Z493⟩,⟨Z1637,(R Z5250 u109 109),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6036,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z6801,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4834 u76 76) u117 117),(R Z7632 u116 116),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R Z5549 u93 93),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2743,(R Z6288 u116 116),Z2743,Z2743⟩,⟨Z3818,(R Z6898 u111 111),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4122 u84 84),(R Z7165 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5013 u109 109),(R Z7824 u111 111),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),Z5696,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3121 u116 116),Z6518,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z334,(R Z4435 u107 107),Z7372,Z334⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5148 u84 84) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2252,(R Z5826 u109 109),Z2252,Z2252⟩,⟨Z3439,Z6722,Z3439,Z3439⟩⟩,⟨⟨Z606,(R Z4716 u117 117),(R Z7527 u28 28),Z606⟩,⟨(R u65 Z1689 65),(R Z5273 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),Z6100,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3666,(R Z6826 u111 111),Z3666,Z3666⟩⟩,⟨⟨Z864,(R (R Z4857 u76 76) u102 102),(R Z7690 u28 28),Z864⟩,⟨Z1833,(R Z5579 u93 93),Z1833,Z1833⟩,⟨Z2837,(R Z6332 u16 16),Z2837,Z2837⟩,⟨Z3866,Z6948,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3978 u76 76) u84 84),Z7023,(R u1 Z13 1)⟩,⟨(R Z942 u27 27),(R (R Z4893 u76 76) u127 127),(R Z7737 u28 28),(R Z942 u27 27)⟩,⟨(R Z1867 u116 116),(R (R Z5607 u102 102) u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2942 57),(R Z6396 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4181 u84 84),Z7233,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5062 u84 84) u102 102),(R Z7851 u116 116),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R (R Z5730 u102 102) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3230,Z6584,Z3230,Z3230⟩⟩,⟨⟨(R u1 Z392 1),(R Z4548 u102 102),(R Z7439 u16 16),(R u1 Z392 1)⟩,⟨Z1459,(R (R Z5182 u84 84) u127 127),Z1459,Z1459⟩,⟨(R Z2318 u46 46),Z5964,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3522,Z6757,Z3522,Z3522⟩⟩,⟨⟨Z683,(R (R Z4766 u76 76) u84 84),Z7583,Z683⟩,⟨Z1738,(R (R Z5510 u93 93) u102 102),Z1738,Z1738⟩,⟨(R Z2660 u116 116),(R Z6176 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3737,Z6865,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4020 u76 76) u109 109),(R Z7069 u16 16),(R u65 Z29 65)⟩,⟨Z1023,(R Z4923 u93 93),(R Z7759 u28 28),Z1023⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5638,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2959 121),(R Z6440 u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,(R Z4240 u117 117),(R Z7275 u111 111),Z269⟩,⟨(R u71 Z1171 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2175,(R Z5762 u109 109),Z2175,Z2175⟩,⟨Z3341,Z6632,Z3341,Z3341⟩⟩,⟨⟨(R u26 Z452 26),(R Z4616 u107 107),(R Z7473 u16 16),(R u26 Z452 26)⟩,⟨Z1568,Z5235,Z1568,Z1568⟩,⟨(R u48 Z2459 48),Z5996,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3591,(R Z6784 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z7615 u111 111),(R u7 Z719 7)⟩,⟨Z1779,(R (R (R Z5533 u93 93) u102 102) u107 107),Z1779,Z1779⟩,⟨(R Z2687 u56 56),(R Z6236 u16 16),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3783,(R Z6886 u16 16),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4088 u107 107),Z7123,(R u65 Z62 65)⟩,⟨Z1077,Z4985,Z7803,Z1077⟩,⟨(R u7 Z1984 7),(R Z5671 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),(R Z6486 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4397 u93 93),(R Z7294 u16 16),(R u7 Z316 7)⟩,⟨Z1222,(R Z5133 u84 84),Z1222,Z1222⟩,⟨Z2213,(R (R (R Z5795 u107 107) u109 109) u127 127),Z2213,Z2213⟩,⟨Z3386,(R Z6684 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z515,(R Z4690 u127 127),Z7508,Z515⟩,⟨Z1646,Z5256,Z1646,Z1646⟩,⟨Z2560,Z6052,Z2560,Z2560⟩,⟨Z3642,Z6806,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4840 u76 76) u107 107),(R Z7647 u28 28),(R u1 Z828 1)⟩,⟨Z1819,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1819,Z1819⟩,⟨(R u62 Z2777 62),(R Z6304 u16 16),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,Z6911,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4134 u84 84) u93 93),(R Z7197 u16 16),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R (R Z5025 u107 107) u117 117),(R Z7828 u116 116),Z1107⟩,⟨Z2030,(R Z5703 u117 117),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6528 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4452,Z7388,(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),(R (R Z5153 u84 84) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2256,(R (R Z5831 u109 109) u127 127),Z2256,Z2256⟩,⟨Z3447,Z6732,Z3447,Z3447⟩⟩,⟨⟨Z618,(R Z4734 u76 76),Z7541,Z618⟩,⟨(R u65 Z1698 65),(R Z5280 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z6112 u16 16),Z2619,Z2619⟩,⟨Z3677,Z6834,Z3677,Z3677⟩⟩,⟨⟨Z877,(R Z4862 u76 76),Z7700,Z877⟩,⟨Z1837,(R (R Z5586 u93 93) u127 127),Z1837,Z1837⟩,⟨(R Z2850 u56 56),(R (R Z6342 u16 16) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3875,(R Z6961 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3995 u76 76) u93 93),(R Z7032 u116 116),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z4903 u76 76) u127 127),(R Z7744 u28 28),(R Z966 u84 84)⟩,⟨Z1871,(R Z5613 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6408,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4187 u84 84) u127 127),Z7243,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5068 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5742 u102 102) u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3234 u64 64),(R Z6594 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4552 u102 102) u127 127),(R (R Z7449 u16 16) u28 28),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2393 126),(R Z5971 u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,(R Z6761 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z690,(R Z4772 u76 76),(R Z7588 u28 28),Z690⟩,⟨Z1752,(R (R Z5517 u93 93) u117 117),Z1752,Z1752⟩,⟨(R Z2664 u116 116),Z6190,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3754,Z6869,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4035 u76 76) u117 117),(R Z7073 u16 16),(R u65 Z33 65)⟩,⟨Z1038,Z4932,(R (R Z7763 u28 28) u111 111),Z1038⟩,⟨Z1928,(R Z5646 u127 127),Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z6450,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R Z4371 u93 93),Z7279,Z294⟩,⟨Z1177,(R Z5117 u84 84),Z1177,Z1177⟩,⟨Z2186,Z5774,Z2186,Z2186⟩,⟨Z3355,(R Z6644 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z462,(R Z4631 u109 109),(R (R Z7481 u16 16) u116 116),Z462⟩,⟨(R Z1579 u27 27),(R Z5239 u109 109),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),Z6014,(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3610,(R (R Z6790 u16 16) u111 111),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4824 u76 76) u93 93),Z7623,(R u7 Z725 7)⟩,⟨Z1789,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1789,Z1789⟩,⟨(R Z2692 u56 56),Z6252,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3795,Z6890,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,(R (R Z7135 u28 28) u116 116),(R u65 Z66 65)⟩,⟨Z1086,Z5000,(R Z7813 u116 116),Z1086⟩,⟨(R u7 Z1992 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6498,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4408 u93 93) u117 117),(R Z7302 u16 16),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R (R Z5138 u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2244,(R (R Z5806 u107 107) u127 127),Z2244,Z2244⟩,⟨Z3422,Z6700,Z3422,Z3422⟩⟩,⟨⟨Z550,Z4702,Z7515,Z550⟩,⟨(R Z1656 u128 128),(R (R Z5260 u102 102) u109 109),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2581 u58 58),(R Z6064 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3649,Z6811,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4845 u76 76) u117 117),Z7668,(R u65 Z845 65)⟩,⟨Z1824,(R (R Z5561 u93 93) u109 109),Z1824,Z1824⟩,⟨(R u62 Z2790 62),(R (R Z6312 u16 16) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,Z6923,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4140 u84 84),Z7208,Z141⟩,⟨Z1113,(R (R Z5032 u109 109) u117 117),Z7833,Z1113⟩,⟨(R u48 Z2048 48),(R (R Z5709 u102 102) u109 109),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u126 Z3197 126),(R Z6548 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u107 107),(R Z7404 u16 16),(R u71 Z362 71)⟩,⟨(R u91 Z1377 91),(R (R Z5159 u84 84) u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u48 Z2261 48),Z5855,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3454,(R Z6738 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z625,(R Z4745 u76 76),Z7553,Z625⟩,⟨(R u65 Z1704 65),(R Z5287 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z6124,Z2629,Z2629⟩,⟨Z3696,(R Z6843 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z909,(R (R Z4867 u76 76) u127 127),Z7714,Z909⟩,⟨Z1842,Z5592,Z1842,Z1842⟩,⟨(R u120 Z2908 120),Z6356,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3879,Z6978,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u76 76),Z7049,(R u65 Z21 65)⟩,⟨Z976,(R Z4909 u84 84),(R Z7750 u28 28),Z976⟩,⟨Z1885,(R Z5619 u107 107),Z1885,Z1885⟩,⟨(R u121 Z2950 121),Z6418,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4200 u93 93),(R Z7253 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5103 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,Z6608,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),Z4571,(R (R Z7458 u16 16) u111 111),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),(R Z5225 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u48 Z2407 48),Z5980,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3550,Z6765,Z3550,Z3550⟩⟩,⟨⟨Z696,(R (R Z4776 u76 76) u109 109),(R Z7592 u28 28),Z696⟩,⟨(R Z1759 u102 102),(R Z5522 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2670,Z6208,Z2670,Z2670⟩,⟨Z3760,(R Z6875 u111 111),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4044 u76 76),(R (R Z7079 u16 16) u111 111),(R u1 Z37 1)⟩,⟨Z1047,(R (R Z4971 u93 93) u109 109),(R (R Z7768 u28 28) u116 116),Z1047⟩,⟨Z1936,(R (R Z5654 u102 102) u107 107),Z1936,Z1936⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6462,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4383 u93 93),Z7283,(R u7 Z304 7)⟩,⟨Z1203,(R Z5122 u84 84),Z1203,Z1203⟩,⟨Z2196,(R Z5782 u127 127),Z2196,Z2196⟩,⟨Z3373,Z6656,Z3373,Z3373⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4643 u109 109),Z7490,(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5245,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6028,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,Z6795,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z4828 u76 76),(R Z7628 u116 116),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1794,(R (R Z5543 u93 93) u109 109),Z1794,Z1794⟩,⟨Z2735,Z6268,Z2735,Z2735⟩,⟨Z3803,Z6894,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R Z7155 u111 111),(R u65 Z70 65)⟩,⟨Z1095,(R Z5006 u102 102),(R Z7820 u111 111),Z1095⟩,⟨(R u7 Z1997 7),(R Z5685 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3107,Z6508,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4419 u93 93) u127 127),Z7348,(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5143 u84 84) u102 102),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u48 Z2248 48),(R (R Z5812 u107 107) u117 117),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3430,(R Z6712 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4707 u127 127),(R Z7519 u111 111),(R (R Z571 u16 16) u28 28)⟩,⟨(R u1 Z1666 1),(R Z5266 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6080,Z2596,Z2596⟩,⟨Z3658,Z6817,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z7676 u116 116),(R u65 Z853 65)⟩,⟨Z1828,(R Z5572 u93 93),Z1828,Z1828⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6324 u16 16),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3861,(R Z6933 u16 16),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z162,(R Z4152 u84 84),Z7216,Z162⟩,⟨Z1121,(R Z5046 u127 127),(R Z7837 u111 111),Z1121⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R (R Z5717 u102 102) u107 107) u109 109),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u126 Z3205 126),(R (R Z6560 u28 28) u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4510 u127 127),(R Z7412 u16 16),(R u71 Z366 71)⟩,⟨(R u91 Z1388 91),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z5862 u127 127),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3500,Z6743,Z3500,Z3500⟩⟩,⟨⟨Z652,(R (R Z4755 u76 76) u84 84),(R Z7559 u116 116),Z652⟩,⟨Z1720,(R Z5299 u117 117),Z1720,Z1720⟩,⟨Z2637,Z6136,Z2637,Z2637⟩,⟨Z3712,(R Z6854 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4872 u76 76) u107 107) u117 117),Z7722,(R (R Z914 u84 84) u90 90)⟩,⟨Z1849,(R Z5597 u127 127),Z1849,Z1849⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6368,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3883,Z6988,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3967,Z7010,(R u1 Z6 1)⟩,⟨(R Z938 u27 27),(R (R Z4881 u76 76) u109 109),(R Z7728 u116 116),(R Z938 u27 27)⟩,⟨Z1859,(R Z5603 u102 102),Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z6386,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4172 u84 84),Z7226,(R (R Z188 u76 76) u84 84)⟩,⟨Z1127,(R (R Z5059 u84 84) u93 93),(R (R Z7846 u111 111) u116 116),Z1127⟩,⟨(R u57 Z2095 57),(R (R (R Z5724 u102 102) u107 107) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6572,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4540 u102 102) u117 117),(R (R Z7421 u16 16) u116 116),Z386⟩,⟨(R u91 Z1393 91),(R Z5178 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2310,Z5954,Z2310,Z2310⟩,⟨Z3509,Z6753,Z3509,Z3509⟩⟩,⟨⟨Z679,(R (R Z4762 u76 76) u84 84),(R Z7568 u28 28),Z679⟩,⟨Z1732,(R (R Z5309 u117 117) u127 127),Z1732,Z1732⟩,⟨Z2657,(R Z6160 u111 111),Z2657,Z2657⟩,⟨Z3722,(R Z6860 u111 111),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4012 u76 76),Z7062,(R u65 Z26 65)⟩,⟨Z986,(R (R Z4917 u84 84) u117 117),(R Z7755 u28 28),Z986⟩,⟨Z1897,(R (R Z5628 u109 109) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z6432,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z262,Z4232,Z7272,Z262⟩,⟨(R u71 Z1165 71),(R (R Z5109 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2166,(R (R Z5757 u107 107) u117 117),Z2166,Z2166⟩,⟨Z3328,(R Z6622 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z436,(R Z4603 u107 107),(R Z7469 u16 16),Z436⟩,⟨Z1557,(R (R Z5231 u93 93) u117 117),Z1557,Z1557⟩,⟨Z2415,(R Z5990 u28 28),Z2415,Z2415⟩,⟨Z3569,(R Z6779 u16 16),Z3569,Z3569⟩⟩,⟨⟨Z703,(R (R (R Z4815 u76 76) u93 93) u102 102),(R Z7603 u116 116),Z703⟩,⟨(R Z1764 u102 102),(R Z5530 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2681,(R Z6226 u116 116),Z2681,Z2681⟩,⟨Z3778,(R Z6883 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4079 u102 102),Z7102,(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4980 u102 102),Z7797,(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1950 u46 46),Z5667,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3029 57),Z6476,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4390 u93 93) u109 109),Z7289,(R u7 Z311 7)⟩,⟨Z1210,(R Z5128 u84 84),Z1210,Z1210⟩,⟨Z2207,(R (R Z5791 u107 107) u109 109),Z2207,Z2207⟩,⟨Z3382,Z6674,Z3382,Z3382⟩⟩,⟨⟨Z497,(R (R Z4648 u109 109) u127 127),Z7500,Z497⟩,⟨Z1638,Z5252,Z1638,Z1638⟩,⟨(R u121 Z2547 121),Z6040,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z6803 u111 111),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),(R Z4836 u76 76),Z7638,(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R (R Z5550 u93 93) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2744,Z6292,Z2744,Z2744⟩,⟨Z3821,(R Z6899 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4123 u84 84),(R Z7167 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5017 u117 117),(R Z7825 u116 116),Z1103⟩,⟨(R u71 Z2019 71),(R Z5697 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3124,(R Z6522 u111 111),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z335 7),(R Z4436 u107 107),(R Z7375 u116 116),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5149 u84 84) u109 109),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2253 48),(R (R Z5827 u109 109) u127 127),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3443,Z6724,Z3443,Z3443⟩⟩,⟨⟨Z609,(R (R Z4719 u117 117) u127 127),(R (R Z7529 u28 28) u116 116),Z609⟩,⟨(R u65 Z1692 65),Z5275,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6102,Z2611,Z2611⟩,⟨Z3670,(R Z6829 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u26 Z866 26),(R (R (R Z4858 u76 76) u102 102) u127 127),(R Z7691 u28 28),(R u26 Z866 26)⟩,⟨Z1834,(R (R Z5580 u93 93) u127 127),Z1834,Z1834⟩,⟨Z2839,(R Z6334 u16 16),Z2839,Z2839⟩,⟨Z3868,Z6953,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3980 u76 76) u84 84),(R Z7024 u111 111),(R u1 Z14 1)⟩,⟨(R Z943 u27 27),(R (R Z4894 u76 76) u117 117),(R (R Z7739 u28 28) u116 116),(R Z943 u27 27)⟩,⟨(R Z1868 u116 116),(R Z5608 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2943 57),Z6400,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4182 u84 84),Z7234,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5064 u84 84) u107 107),(R (R Z7852 u111 111) u116 116),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,Z6586,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4549 u102 102) u127 127),(R (R Z7442 u16 16) u116 116),(R u1 Z398 1)⟩,⟨Z1461,(R Z5185 u84 84),Z1461,Z1461⟩,⟨(R Z2319 u46 46),Z5966,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3524,Z6758,Z3524,Z3524⟩⟩,⟨⟨Z685,(R (R (R Z4767 u76 76) u84 84) u127 127),Z7584,Z685⟩,⟨Z1740,(R Z5511 u93 93),Z1740,Z1740⟩,⟨(R Z2661 u116 116),Z6180,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3738,(R Z6866 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4030 u76 76),(R Z7070 u16 16),(R u65 Z30 65)⟩,⟨Z1027,(R Z4926 u102 102),(R (R Z7760 u28 28) u111 111),Z1027⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5639 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),(R Z6442 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,Z4248,(R Z7276 u116 116),Z270⟩,⟨(R u71 Z1172 71),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,(R (R Z5764 u109 109) u117 117),Z2177,Z2177⟩,⟨Z3351,Z6634,Z3351,Z3351⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4618 u107 107) u127 127),(R Z7474 u16 16),(R u26 Z454 26)⟩,⟨Z1569,(R Z5236 u102 102),Z1569,Z1569⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6004,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3596,(R Z6785 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4820 u76 76) u93 93),(R Z7616 u116 116),(R u7 Z720 7)⟩,⟨Z1782,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1782,Z1782⟩,⟨(R Z2689 u56 56),Z6240,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3786,Z6887,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4091 u109 109),Z7124,(R u65 Z63 65)⟩,⟨Z1079,Z4989,(R Z7806 u116 116),Z1079⟩,⟨(R u7 Z1986 7),(R (R Z5672 u107 107) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6488 u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4400 u93 93),(R Z7295 u16 16),(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),(R (R Z5134 u84 84) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2214,(R Z5802 u107 107),Z2214,Z2214⟩,⟨Z3388,Z6688,Z3388,Z3388⟩⟩,⟨⟨(R Z519 u27 27),(R Z4691 u127 127),(R Z7509 u111 111),(R Z519 u27 27)⟩,⟨Z1649,(R Z5257 u127 127),Z1649,Z1649⟩,⟨Z2572,Z6056,Z2572,Z2572⟩,⟨Z3644,Z6807,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4841 u76 76) u109 109),(R Z7648 u28 28),(R u1 Z830 1)⟩,⟨Z1821,(R (R Z5557 u93 93) u107 107),Z1821,Z1821⟩,⟨(R u62 Z2780 62),(R Z6306 u16 16),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,Z6913,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4135 u84 84) u93 93),(R (R Z7199 u16 16) u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5027 u107 107),(R (R Z7830 u111 111) u116 116),Z1108⟩,⟨(R u48 Z2032 48),(R (R Z5704 u117 117) u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6532,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4461,(R Z7390 u116 116),(R u7 Z341 7)⟩,⟨(R u91 Z1373 91),(R Z5155 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2258,(R (R Z5833 u109 109) u117 117),Z2258,Z2258⟩,⟨Z3449,(R Z6733 u16 16),Z3449,Z3449⟩⟩,⟨⟨Z620,(R Z4739 u76 76),Z7548,Z620⟩,⟨(R u65 Z1700 65),(R Z5283 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6114,Z2620,Z2620⟩,⟨Z3689,(R Z6836 u111 111),Z3689,Z3689⟩⟩,⟨⟨(R u26 Z879 26),(R Z4863 u76 76),(R Z7703 u116 116),(R u26 Z879 26)⟩,⟨Z1838,(R Z5587 u102 102),Z1838,Z1838⟩,⟨(R u120 Z2857 120),(R (R Z6344 u16 16) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3876,Z6965,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3996 u76 76) u93 93),Z7037,(R u1 Z18 1)⟩,⟨Z971,(R Z4904 u84 84),(R (R Z7746 u28 28) u116 116),Z971⟩,⟨Z1874,Z5615,Z1874,Z1874⟩,⟨(R u57 Z2947 57),(R Z6410 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4188 u84 84) u127 127),Z7244,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z5745 u102 102),Z2136,Z2136⟩,⟨(R Z3235 u64 64),(R Z6596 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4554 u107 107),(R (R (R Z7450 u16 16) u28 28) u111 111),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R (R Z5192 u84 84) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),(R Z5972 u16 16),(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3545,(R Z6762 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z691,(R (R Z4773 u76 76) u102 102),(R Z7589 u28 28),Z691⟩,⟨Z1753,(R Z5519 u93 93),Z1753,Z1753⟩,⟨Z2665,Z6192,Z2665,Z2665⟩,⟨Z3756,(R Z6871 u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4036 u76 76) u117 117),(R Z7075 u16 16),(R u65 Z34 65)⟩,⟨Z1041,(R Z4933 u117 117),(R (R Z7764 u28 28) u116 116),Z1041⟩,⟨Z1930,(R Z5648 u117 117),Z1930,Z1930⟩,⟨(R u121 Z2964 121),Z6452,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4372 u93 93),(R Z7280 u111 111),(R Z295 u102 102)⟩,⟨Z1182,(R (R Z5118 u84 84) u107 107),Z1182,Z1182⟩,⟨Z2187,(R Z5775 u117 117),Z2187,Z2187⟩,⟨Z3357,(R Z6646 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z473,(R Z4632 u109 109),(R (R Z7483 u16 16) u111 111),Z473⟩,⟨(R u91 Z1584 91),Z5241,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),Z6016,(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3611,(R (R Z6791 u16 16) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z798,(R (R (R Z4825 u76 76) u93 93) u127 127),(R Z7625 u116 116),Z798⟩,⟨Z1790,(R (R Z5540 u93 93) u102 102),Z1790,Z1790⟩,⟨Z2722,(R Z6256 u28 28),Z2722,Z2722⟩,⟨Z3799,(R Z6891 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,Z7147,(R u65 Z67 65)⟩,⟨Z1088,(R Z5001 u127 127),(R (R Z7815 u111 111) u116 116),Z1088⟩,⟨(R u7 Z1993 7),(R Z5678 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6500,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4414 u93 93),(R (R Z7304 u16 16) u111 111),(R u71 Z322 71)⟩,⟨Z1235,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1235,Z1235⟩,⟨Z2245,(R (R Z5807 u107 107) u117 117),Z2245,Z2245⟩,⟨Z3425,(R (R Z6702 u111 111) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z555,Z4703,Z7516,Z555⟩,⟨(R Z1658 u128 128),(R Z5262 u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2582 u58 58),Z6068,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3651,Z6813,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),(R Z4847 u76 76),Z7669,(R u65 Z847 65)⟩,⟨Z1825,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1825,Z1825⟩,⟨(R u62 Z2792 62),(R Z6314 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,Z6926,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z155,(R Z4142 u84 84),Z7209,Z155⟩,⟨Z1114,(R Z5034 u109 109),(R Z7834 u111 111),Z1114⟩,⟨(R Z2053 u56 56),(R (R Z5713 u102 102) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3198 126),(R Z6552 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4484 u109 109),(R Z7405 u16 16),(R u71 Z363 71)⟩,⟨(R u91 Z1378 91),(R (R Z5160 u84 84) u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2262,(R Z5856 u127 127),Z2262,Z2262⟩,⟨Z3456,Z6739,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4747 u76 76) u117 117),(R Z7554 u111 111),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1712,(R (R Z5288 u109 109) u117 117),Z1712,Z1712⟩,⟨Z2632,Z6126,Z2632,Z2632⟩,⟨Z3707,(R Z6844 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z7716 u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,Z5593,Z1845,Z1845⟩,⟨(R u120 Z2914 120),Z6358,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3880,(R Z6979 u111 111),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4004 u76 76),(R Z7050 u111 111),(R u65 Z22 65)⟩,⟨Z977,(R (R Z4910 u84 84) u102 102),(R (R Z7751 u28 28) u111 111),Z977⟩,⟨Z1888,(R Z5620 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2951 121),Z6420,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4203,(R (R Z7254 u28 28) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5104 u84 84) u93 93) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2160 u58 58),(R (R Z5752 u102 102) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3320,Z6610,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z427 65),Z4584,(R Z7461 u16 16),(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R (R Z5226 u93 93) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 Z2408 48),Z5982,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3563,Z6767,Z3563,Z3563⟩⟩,⟨⟨Z699,(R Z4778 u76 76),(R Z7593 u28 28),Z699⟩,⟨(R Z1760 u102 102),(R (R Z5523 u93 93) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2674,Z6212,Z2674,Z2674⟩,⟨Z3762,(R Z6876 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4046 u76 76) u127 127),(R (R Z7080 u16 16) u116 116),(R u1 Z38 1)⟩,⟨Z1049,(R Z4973 u93 93),Z7776,Z1049⟩,⟨Z1937,(R Z5657 u102 102),Z1937,Z1937⟩,⟨Z3018,Z6464,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),(R Z4384 u93 93),(R Z7285 u116 116),(R u7 Z305 7)⟩,⟨(R Z1205 u56 56),(R (R Z5123 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,(R Z5784 u117 117),Z2198,Z2198⟩,⟨Z3375,(R Z6664 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4644 u109 109),(R Z7491 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5247 u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6030,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z6796 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R Z4829 u76 76) u107 107),Z7629,(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨Z1797,(R Z5545 u93 93),Z1797,Z1797⟩,⟨Z2738,Z6272,Z2738,Z2738⟩,⟨Z3805,Z6895,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4118 u127 127),(R Z7156 u116 116),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R Z5007 u102 102),(R Z7821 u116 116),(R Z1097 u30 30)⟩,⟨(R u71 Z2007 71),(R (R Z5686 u109 109) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6510,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4420 u93 93) u127 127),(R Z7355 u28 28),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u48 Z2249 48),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3433,Z6713,Z3433,Z3433⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4708 u127 127),(R Z7520 u116 116),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1672 1),(R (R Z5267 u102 102) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,Z6084,Z2605,Z2605⟩,⟨Z3661,Z6820,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4851 u76 76) u102 102) u109 109),Z7678,(R u65 Z854 65)⟩,⟨Z1829,(R (R Z5573 u93 93) u117 117),Z1829,Z1829⟩,⟨(R u126 Z2816 126),(R Z6326 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,(R Z6934 u16 16),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4153 u84 84) u107 107),(R Z7217 u28 28),Z163⟩,⟨Z1123,(R Z5050 u127 127),Z7839,Z1123⟩,⟨Z2083,(R (R Z5719 u102 102) u107 107),Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R (R Z6562 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4523 u102 102) u109 109),(R (R Z7413 u16 16) u28 28),(R u71 Z367 71)⟩,⟨(R u91 Z1389 91),(R (R Z5167 u84 84) u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z5864 u117 117),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3501,Z6744,Z3501,Z3501⟩⟩,⟨⟨Z657,(R (R Z4756 u76 76) u84 84),Z7560,Z657⟩,⟨Z1723,Z5301,Z1723,Z1723⟩,⟨Z2651,Z6144,Z2651,Z2651⟩,⟨Z3713,Z6856,Z3713,Z3713⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4874 u76 76) u107 107),Z7723,(R (R Z916 u84 84) u90 90)⟩,⟨Z1851,(R Z5598 u102 102),Z1851,Z1851⟩,⟨(R (R u120 Z2928 120) u128 128),Z6376,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3885,(R Z6994 u28 28),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3971 u127 127),Z7016,(R u1 Z7 1)⟩,⟨Z940,(R (R (R Z4882 u76 76) u109 109) u127 127),Z7729,Z940⟩,⟨Z1862,(R (R Z5604 u102 102) u117 117),Z1862,Z1862⟩,⟨(R u57 Z2940 57),(R Z6392 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4174 u84 84) u117 117),Z7231,(R Z189 u76 76)⟩,⟨Z1128,(R Z5060 u84 84),(R Z7848 u116 116),Z1128⟩,⟨(R u57 Z2097 57),(R (R Z5726 u102 102) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3228,Z6576,Z3228,Z3228⟩⟩,⟨⟨Z387,(R Z4545 u102 102),(R Z7427 u16 16),Z387⟩,⟨(R u91 Z1427 91),(R (R Z5179 u84 84) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2313,Z5956,Z2313,Z2313⟩,⟨Z3519,(R Z6754 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z680,(R (R Z4763 u76 76) u84 84),(R Z7578 u28 28),Z680⟩,⟨Z1735,(R Z5312 u127 127),Z1735,Z1735⟩,⟨Z2658,Z6168,Z2658,Z2658⟩,⟨Z3733,(R Z6861 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4014 u76 76) u107 107),Z7063,(R u65 Z27 65)⟩,⟨Z989,(R Z4919 u84 84),(R (R Z7757 u28 28) u116 116),Z989⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5630 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2957 121),Z6434,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,Z4236,Z7273,Z267⟩,⟨(R u71 Z1167 71),(R (R Z5110 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z5759 u107 107),Z2171,Z2171⟩,⟨Z3333,Z6628,Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4614 u107 107),(R (R Z7471 u16 16) u111 111),Z440⟩,⟨Z1562,(R Z5233 u93 93),Z1562,Z1562⟩,⟨Z2417,(R Z5992 u28 28),Z2417,Z2417⟩,⟨Z3570,(R Z6780 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z704,(R (R Z4816 u76 76) u93 93),Z7607,Z704⟩,⟨Z1765,(R (R Z5531 u93 93) u127 127),Z1765,Z1765⟩,⟨Z2682,(R Z6228 u116 116),Z2682,Z2682⟩,⟨Z3780,Z6884,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4080 u102 102),(R Z7104 u111 111),(R u1 Z43 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4982 u107 107),Z7798,(R (R Z1075 u93 93) u117 117)⟩,⟨Z1977,(R Z5668 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z6480,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4391 u93 93) u109 109),(R Z7292 u116 116),(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),(R (R Z5129 u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2210,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2210,Z2210⟩,⟨Z3384,(R Z6680 u111 111),Z3384,Z3384⟩⟩,⟨⟨Z500,Z4675,Z7501,Z500⟩,⟨Z1640,Z5253,Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R Z6044 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z6804 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4838 u76 76) u102 102),Z7639,(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R (R (R Z5551 u93 93) u107 107) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2745,(R Z6296 u16 16),Z2745,Z2745⟩,⟨Z3823,Z6900,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4124 u84 84),(R Z7168 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5019,Z7826,Z1105⟩,⟨(R u71 Z2022 71),Z5700,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6524 u111 111),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4439 u109 109),Z7377,(R u7 Z337 7)⟩,⟨(R u91 Z1369 91),(R Z5151 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u48 Z2254 48),(R (R Z5828 u109 109) u117 117),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3445,Z6725,Z3445,Z3445⟩⟩,⟨⟨Z612,(R Z4730 u127 127),Z7534,Z612⟩,⟨(R u65 Z1694 65),(R Z5276 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),Z6108,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3672,Z6830,Z3672,Z3672⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4859 u76 76) u107 107),(R Z7693 u28 28),(R u26 Z873 26)⟩,⟨Z1835,(R (R Z5582 u93 93) u117 117),Z1835,Z1835⟩,⟨Z2840,(R (R Z6338 u16 16) u111 111),Z2840,Z2840⟩,⟨Z3873,Z6955,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3982 u76 76),(R Z7025 u116 116),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),(R (R Z4899 u76 76) u117 117),(R Z7742 u28 28),(R u91 Z958 91)⟩,⟨(R Z1869 u116 116),Z5611,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2944 57),Z6404,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4184 u84 84),Z7241,(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5065 u84 84) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R (R Z5739 u102 102) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3232 u64 64),(R Z6590 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4550 u102 102) u127 127),(R (R Z7446 u16 16) u28 28),(R u1 Z404 1)⟩,⟨Z1464,(R (R Z5186 u84 84) u127 127),Z1464,Z1464⟩,⟨(R Z2320 u46 46),Z5968,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3525,Z6759,Z3525,Z3525⟩⟩,⟨⟨Z687,(R (R Z4770 u76 76) u93 93),(R Z7585 u111 111),Z687⟩,⟨Z1741,(R (R Z5512 u93 93) u107 107),Z1741,Z1741⟩,⟨(R Z2662 u116 116),Z6184,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3739,(R Z6867 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4032 u76 76),(R Z7071 u16 16),(R u65 Z31 65)⟩,⟨Z1030,Z4927,(R (R Z7761 u28 28) u116 116),Z1030⟩,⟨Z1925,(R Z5642 u127 127),Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R Z6444 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,(R Z4250 u127 127),Z7277,Z287⟩,⟨(R u71 Z1174 71),(R Z5115 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,(R Z5766 u109 109),Z2183,Z2183⟩,⟨Z3352,Z6636,Z3352,Z3352⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4619 u107 107) u127 127),(R Z7475 u16 16),(R u26 Z456 26)⟩,⟨(R Z1574 u27 27),Z5237,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z6008,(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3608,(R Z6786 u16 16),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4821 u76 76) u93 93),Z7617,(R u7 Z722 7)⟩,⟨Z1787,(R (R Z5536 u93 93) u102 102),Z1787,Z1787⟩,⟨Z2690,Z6244,Z2690,Z2690⟩,⟨Z3787,Z6888,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u109 109),(R Z7133 u28 28),(R u65 Z64 65)⟩,⟨Z1082,Z4996,(R Z7809 u111 111),Z1082⟩,⟨(R u7 Z1987 7),(R Z5674 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6492,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4404 u93 93),(R Z7300 u16 16),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),(R Z5136 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,(R (R Z5803 u107 107) u117 117),Z2242,Z2242⟩,⟨Z3390,(R Z6690 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4692 u127 127),(R Z7512 u28 28),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1654 u128 128),(R Z5258 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2573,Z6058,Z2573,Z2573⟩,⟨Z3645,(R Z6808 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R Z4843 u76 76),(R (R Z7650 u28 28) u116 116),(R u65 Z840 65)⟩,⟨Z1822,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1822,Z1822⟩,⟨(R u62 Z2781 62),(R Z6308 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,(R Z6917 u16 16),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4136 u84 84) u93 93),(R (R Z7200 u16 16) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R (R Z5028 u107 107) u127 127),(R Z7831 u111 111),Z1109⟩,⟨(R u48 Z2041 48),(R Z5707 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 Z3181 62),(R Z6536 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4464,(R (R Z7395 u111 111) u116 116),(R u7 Z344 7)⟩,⟨(R u91 Z1375 91),(R (R Z5156 u84 84) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 Z2259 48),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3451,Z6735,Z3451,Z3451⟩⟩,⟨⟨Z621,(R (R Z4740 u76 76) u102 102),(R Z7549 u111 111),Z621⟩,⟨(R u65 Z1701 65),(R (R Z5284 u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z6116,Z2623,Z2623⟩,⟨Z3690,(R Z6837 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4864 u76 76) u117 117),Z7712,(R u26 Z882 26)⟩,⟨Z1839,Z5588,Z1839,Z1839⟩,⟨(R u120 Z2858 120),(R Z6348 u16 16),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3877,Z6966,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3998 u76 76),(R Z7043 u28 28),(R u65 Z19 65)⟩,⟨Z973,(R (R Z4907 u84 84) u93 93),(R Z7748 u28 28),Z973⟩,⟨Z1876,(R Z5616 u127 127),Z1876,Z1876⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6412 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4197 u93 93),(R Z7245 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,(R (R Z5746 u102 102) u127 127),Z2151,Z2151⟩,⟨Z3317,Z6600,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R Z4556 u107 107),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R Z5223 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2402 48),Z5974,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3546,Z6763,Z3546,Z3546⟩⟩,⟨⟨Z692,(R Z4774 u76 76),(R Z7590 u28 28),Z692⟩,⟨Z1754,(R (R Z5520 u93 93) u127 127),Z1754,Z1754⟩,⟨Z2668,(R Z6196 u28 28),Z2668,Z2668⟩,⟨Z3758,(R Z6872 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R Z4042 u76 76),(R Z7076 u16 16),Z35⟩,⟨Z1044,Z4935,(R Z7765 u28 28),Z1044⟩,⟨Z1931,(R (R Z5649 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4376 u93 93),(R Z7281 u116 116),(R Z296 u102 102)⟩,⟨Z1193,(R (R Z5119 u84 84) u109 109),Z1193,Z1193⟩,⟨Z2188,Z5777,Z2188,Z2188⟩,⟨Z3359,Z6652,Z3359,Z3359⟩⟩,⟨⟨Z484,(R (R Z4635 u109 109) u117 117),(R Z7485 u16 16),Z484⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5242,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2507,(R Z6020 u111 111),Z2507,Z2507⟩,⟨Z3613,Z6793,Z3613,Z3613⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4826 u76 76),Z7626,(R (R Z805 u76 76) u79 79)⟩,⟨Z1791,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1791,Z1791⟩,⟨Z2729,Z6260,Z2729,Z2729⟩,⟨Z3800,Z6892,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4107 u117 117),Z7148,(R u65 Z68 65)⟩,⟨Z1089,(R (R Z5003 u102 102) u107 107),Z7818,Z1089⟩,⟨(R u7 Z1995 7),(R (R Z5679 u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6502,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u93 93),Z7309,(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5140 u84 84) u102 102) u109 109),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2246,(R Z5809 u107 107),Z2246,Z2246⟩,⟨Z3427,(R (R Z6704 u111 111) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z561,Z4704,Z7517,Z561⟩,⟨Z1659,(R Z5263 u102 102),Z1659,Z1659⟩,⟨(R Z2584 u58 58),Z6074,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3654,(R Z6815 u111 111),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4848 u76 76) u127 127),Z7674,(R u65 Z849 65)⟩,⟨Z1826,(R (R Z5564 u93 93) u109 109),Z1826,Z1826⟩,⟨(R Z2795 u56 56),(R Z6316 u16 16),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3859,(R Z6929 u111 111),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4146 u84 84) u102 102),Z7210,Z158⟩,⟨Z1118,(R (R Z5035 u109 109) u127 127),(R Z7835 u116 116),Z1118⟩,⟨(R u120 Z2062 120),(R Z5715 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3199 126),(R Z6554 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4490,(R (R Z7408 u16 16) u111 111),(R u71 Z364 71)⟩,⟨(R u91 Z1381 91),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2282,(R Z5858 u117 117),Z2282,Z2282⟩,⟨Z3458,Z6741,Z3458,Z3458⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4749 u76 76),Z7557,(R (R Z650 u93 93) u109 109)⟩,⟨Z1713,(R Z5290 u109 109),Z1713,Z1713⟩,⟨Z2634,Z6128,Z2634,Z2634⟩,⟨Z3708,(R (R Z6845 u28 28) u111 111),Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4870 u76 76) u107 107),Z7717,(R (R Z912 u84 84) u90 90)⟩,⟨Z1846,(R Z5594 u117 117),Z1846,Z1846⟩,⟨(R u120 Z2920 120),Z6360,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3881,Z6986,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4006 u76 76) u102 102),(R Z7053 u16 16),(R u65 Z23 65)⟩,⟨Z980,(R (R Z4912 u84 84) u107 107),(R (R Z7752 u28 28) u116 116),Z980⟩,⟨Z1893,(R (R Z5621 u107 107) u117 117),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z6424,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4206,(R (R Z7255 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5105 u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5753 u107 107) u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z6614,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R Z4587 u127 127),(R (R Z7465 u16 16) u111 111),(R u65 Z428 65)⟩,⟨Z1553,(R (R Z5227 u93 93) u109 109),Z1553,Z1553⟩,⟨(R u48 Z2409 48),Z5984,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3564,Z6771,Z3564,Z3564⟩⟩,⟨⟨Z700,(R (R Z4780 u76 76) u117 117),(R (R Z7594 u28 28) u111 111),Z700⟩,⟨(R Z1761 u102 102),(R Z5526 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2675,Z6214,Z2675,Z2675⟩,⟨Z3763,(R Z6878 u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4052 u84 84),Z7090,(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R (R Z4975 u93 93) u117 117),Z7777,(R Z1070 u93 93)⟩,⟨(R Z1945 u46 46),(R (R Z5659 u102 102) u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3019 57),Z6466,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4386 u93 93) u107 107),Z7286,(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z5125 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2200,(R (R Z5785 u117 117) u127 127),Z2200,Z2200⟩,⟨Z3376,(R Z6668 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4645 u109 109) u127 127),Z7492,(R Z491 u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5248,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6031,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,Z6797,Z3618,Z3618⟩⟩,⟨⟨Z811,(R (R Z4830 u76 76) u109 109),(R (R Z7630 u111 111) u116 116),Z811⟩,⟨(R Z1813 u107 107),(R Z5546 u93 93),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2740,Z6276,Z2740,Z2740⟩,⟨Z3806,Z6896,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z87,(R Z4119 u127 127),Z7163,Z87⟩,⟨(R Z1098 u30 30),(R Z5010 u102 102),Z7822,(R Z1098 u30 30)⟩,⟨(R u71 Z2010 71),Z5693,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6512,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4422,(R Z7358 u28 28),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5146 u84 84) u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,(R (R Z5816 u107 107) u127 127),Z2250,Z2250⟩,⟨Z3434,Z6714,Z3434,Z3434⟩⟩,⟨⟨Z599,(R Z4714 u117 117),(R Z7524 u28 28),Z599⟩,⟨(R u1 Z1677 1),(R Z5268 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2607 u116 116),(R Z6092 u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3663,Z6822,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4853 u76 76) u102 102),(R Z7682 u111 111),(R u65 Z856 65)⟩,⟨Z1830,(R (R Z5576 u93 93) u127 127),Z1830,Z1830⟩,⟨Z2825,(R Z6328 u16 16),Z2825,Z2825⟩,⟨Z3863,(R Z6939 u16 16),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4160 u84 84) u109 109),Z7222,Z164⟩,⟨Z1124,(R Z5052 u117 117),(R (R Z7840 u111 111) u116 116),Z1124⟩,⟨(R u57 Z2086 57),(R (R Z5720 u102 102) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),(R (R Z6564 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4524 u102 102) u109 109),(R Z7416 u16 16),(R u71 Z368 71)⟩,⟨(R u91 Z1390 91),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5865 u117 117) u127 127),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3503,(R Z6746 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z4757 u76 76) u84 84) u102 102),(R Z7562 u116 116),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1724,(R Z5302 u127 127),Z1724,Z1724⟩,⟨Z2652,Z6148,Z2652,Z2652⟩,⟨Z3715,Z6857,Z3715,Z3715⟩⟩,⟨⟨Z917,(R (R (R Z4875 u76 76) u107 107) u127 127),(R Z7725 u116 116),Z917⟩,⟨Z1853,(R (R Z5599 u102 102) u107 107),Z1853,Z1853⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6378,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3886,(R Z6997 u28 28),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35865 ok35865)
