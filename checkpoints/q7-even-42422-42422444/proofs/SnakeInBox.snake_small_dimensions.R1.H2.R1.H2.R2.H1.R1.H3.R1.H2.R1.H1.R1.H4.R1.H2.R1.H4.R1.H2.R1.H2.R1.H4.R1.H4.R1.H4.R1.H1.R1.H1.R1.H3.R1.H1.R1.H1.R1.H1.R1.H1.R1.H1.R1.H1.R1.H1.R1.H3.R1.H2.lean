import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s22824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265006121918684200988) (lf 57349) (lf 57349)) (node (lf 12416491657) (lf 8486457146985404858440) (lf 12416491657) (lf 12416491657)) (node (lf 6375989319) (lf 1103490773510832196) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 130849266532432) (lf 3211535) (lf 3211535))) (node (node (lf 352267) (lf 1008900882987483180) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 8855473095452583051340) (lf 11879702701) (lf 11879702701)) (node (lf 123160269275294) (lf 7453223273088327909388) (lf 123160269275294) (lf 123160269275294)) (lf 3187075)) (node (node (lf 10403111059) (lf 1026919679543509044) (lf 10403111059) (lf 10403111059)) (node (lf 106115624272048) (lf 123152416637018) (lf 106115624272048) (lf 106115624272048)) (node (lf 66528037642343) (lf 882806692772347936) (lf 66528037642343) (lf 66528037642343)) (lf 112159246762060)) (node (node (lf 14966841503) (lf 1117019159478976566) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 1103472078054785036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 64877763379250) (lf 999892582744703018) (lf 64877763379250) (lf 64877763379250)) (lf 12885426200))) (node (node (node (lf 1597573) (lf 9150611967044938924060) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1080973869248626760) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298454544) (lf 6272523563778688778248) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326241)) (node (node (lf 112711552966797) (lf 105565196386356) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 1008922871206723668) (lf 3691421747) (lf 3691421747)) (node (lf 123709958062240) (lf 101164465651724) (lf 123709958062240) (lf 123709958062240)) (lf 94566456066059)) (node (node (lf 10256524826167014998022) (lf 13422362678) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161633475) (lf 136347898544218) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 87967910199328) (lf 16175177957) (lf 16175177957)) (lf 16107233392)) (node (node (lf 1008894837821505680) (lf 8412634137495366893632) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729259970569) (lf 1103500666028621846) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523817079) (lf 909834889216999492) (lf 8523817079) (lf 8523817079)) (lf 1080976068271767576))) (node (node (node (lf 2483134469) (lf 94565113970732) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 1080973869248757832) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 891813890416492552) (lf 1777753) (lf 1777753)) (lf 3309873)) (node (node (lf 1433739) (lf 8265060178308352278580) (lf 1433739) (lf 1433739)) (node (lf 30239992635415) (lf 116556689129556) (lf 30239992635415) (lf 30239992635415)) (node (lf 57181383442500) (lf 882806692101259286) (lf 57181383442500) (lf 57181383442500)) (lf 1035926879670681652)) (node (node (lf 711654513434574986) (lf 116554273030198) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571876035) (lf 125352782151780) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324271) (lf 882795692287361060) (lf 69826438324271) (lf 69826438324271)) (lf 1080987065200279648)) (node (node (lf 55528357404677) (lf 136352327729216) (lf 55528357404677) (lf 55528357404677)) (node (lf 99739700883462732043010058) (lf 1103500666968145956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905708437688) (lf 1071961172301643838) (lf 136905708437688) (lf 136905708437688)) (lf 1032216))) (node (node (node (lf 581639) (lf 954857685043019820) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 125358016593996) (lf 11879702695) (lf 11879702695)) (node (lf 123159866671304) (lf 972852292208951304) (lf 123159866671304) (lf 123159866671304)) (lf 3178833)) (node (node (lf 5435957257) (lf 12080463924) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956087) (lf 15033417824) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526599) (lf 882790196339834906) (lf 131407143526599) (lf 131407143526599)) (lf 1026926277485690944)) (node (node (lf 6375612447) (lf 123151745499190) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 1103469878763061256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129789796432) (lf 891803991053746214) (lf 62129789796432) (lf 62129789796432)) (lf 85769020735512)) (node (node (lf 8412526040113556504708) (lf 1026926276613275712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43985633050636) (lf 1103489672657010736) (lf 43985633050636) (lf 43985633050636)) (node (lf 3318163) (lf 1071965570347958342) (lf 3318163) (lf 3318163)) (lf 8456585240)))) (node (node (node (node (lf 548869) (lf 864776898818342940) (lf 548869) (lf 548869)) (node (lf 101166211170440) (lf 954873080621727816) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966972619) (lf 134703462613062) (lf 14966972619) (lf 14966972619)) (node (lf 3162391) (lf 1071978764487688286) (lf 3162391) (lf 3162391))) (node (node (lf 1400971) (lf 1035922480751755308) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 112158642618444) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966964382) (lf 7453232280287582666764) (lf 14966964382) (lf 14966964382)) (lf 125353654517784)) (node (node (lf 14295670931) (lf 98964503085108) (lf 14295670931) (lf 14295670931)) (node (lf 1597507) (lf 1035953265466703962) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 1071957877122252832) (lf 62129454227529) (lf 62129454227529)) (lf 1008922873824018516)) (node (node (lf 53330676293661) (lf 8456585270) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 1103486371706159116) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023651) (lf 1071957878195994672) (lf 2023651) (lf 2023651)) (lf 1116998268757737496))) (node (node (node (lf 1597575) (lf 7084360466799689891884) (lf 1597575) (lf 1597575)) (node (lf 24741830492172) (lf 8855446071655795523656) (lf 24741830492172) (lf 24741830492172)) (node (lf 14295916739) (lf 828744803935240200) (lf 14295916739) (lf 14295916739)) (lf 3162407)) (node (node (lf 139275) (lf 7527172400960118521908) (lf 139275) (lf 139275)) (node (lf 12148170899) (lf 8412724220483030745172) (lf 12148170899) (lf 12148170899)) (node (lf 1859683) (lf 7453367388276404027404) (lf 1859683) (lf 1859683)) (lf 900818890580885556)) (node (node (lf 10134634630) (lf 109958276907062) (lf 10134634630) (lf 10134634630)) (node (lf 55530505150531) (lf 1026943868799320160) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676909) (lf 999887085186564128) (lf 15906676909) (lf 15906676909)) (lf 16643981323)) (node (node (lf 2617548835) (lf 116561118134336) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745161) (lf 1103473178908606496) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523800631) (lf 108864000032838) (lf 8523800631) (lf 8523800631)) (lf 116554273030168))) (node (node (node (lf 1122437) (lf 864785692495446060) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 1080973870188331080) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 1071957875511640072) (lf 66526426865737) (lf 66526426865737)) (lf 3178821)) (node (node (lf 1695879) (lf 918833288486420532) (lf 1695879) (lf 1695879)) (node (lf 136902151184565) (lf 15033172058) (lf 136902151184565) (lf 136902151184565)) (node (lf 125909316706469) (lf 101165136936982) (lf 125909316706469) (lf 125909316706469)) (lf 1116991672695062580)) (node (node (lf 17594132414476) (lf 116555346772022) (lf 17594132414476) (lf 17594132414476)) (node (lf 117111747322053) (lf 1117019159479009382) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507192058031) (lf 1071946878650482724) (lf 132507192058031) (lf 132507192058031)) (lf 1080989262411497483)) (node (node (lf 12148056227) (lf 1035933474257322048) (lf 12148056227) (lf 12148056227)) (node (lf 927853687049044106) (lf 1103486373450989606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1999084) (lf 7969903274725300846660) (lf 1999084) (lf 1999084)) (lf 1026943867054456856))) (node (node (node (lf 1630343) (lf 954857687458938924) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 13691240524) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454554312) (lf 972852293282758664) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3342673)) (node (node (lf 9731940489) (lf 1008905279020679220) (lf 9731940489) (lf 9731940489)) (node (lf 12953575583) (lf 136354743648356) (lf 12953575583) (lf 12953575583)) (node (lf 135805726941351) (lf 738678306798600224) (lf 135805726941351) (lf 135805726941351)) (lf 13422878792)) (node (node (lf 4228112407) (lf 131948912263222) (lf 4228112407) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 1103478674856214536) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132507192107185) (lf 8191327237512327004198) (lf 132507192107185) (lf 132507192107185)) (lf 12080021528)) (node (node (lf 11745419427) (lf 9150666030031676768320) (lf 11745419427) (lf 11745419427)) (node (lf 112713499443340) (lf 1103500667773452336) (lf 112713499443340) (lf 112713499443340)) (node (lf 3211529) (lf 8781650087062056714310) (lf 3211529) (lf 3211529)) (lf 810733698457960476)))) (node (node (node (node (lf 286739) (lf 123155772080156) (lf 286739) (lf 286739)) (node (lf 10994466657705893576714) (lf 126457259802696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 134703731048522) (lf 16040845519) (lf 16040845519)) (lf 3326231)) (node (node (lf 80999653353768227677749252) (lf 1116987274044571692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 14227816532) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332689952801) (lf 765688907835981836) (lf 53332689952801) (lf 53332689952801)) (lf 864785695783780396)) (node (node (lf 14295670917) (lf 900825483422728246) (lf 14295670917) (lf 14295670917)) (node (lf 5570617411) (lf 1080990361923141722) (lf 5570617411) (lf 5570617411)) (node (lf 13282196222757368004680) (lf 882793494874718240) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1106010)) (node (node (lf 87046201075363972919820304) (lf 7822320312737077985344) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745223) (lf 134699570495500) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859763) (lf 8781650074967428808752) (lf 1859763) (lf 1859763)) (lf 1008916274136809496))) (node (node (node (lf 1335443) (lf 810742496966901804) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 1026930673317609544) (lf 130304007577771) (lf 130304007577771)) (node (lf 48384216547396) (lf 828750301493461000) (lf 48384216547396) (lf 48384216547396)) (lf 3309863)) (node (node (lf 647215) (lf 8265042163909842763828) (lf 647215) (lf 647215)) (node (lf 3557179428) (lf 9150611997831264501844) (lf 3557179428) (lf 3557179428)) (node (lf 7181492323) (lf 8191264172823892541452) (lf 7181492323) (lf 7181492323)) (lf 12080021515)) (node (node (lf 48929945346057) (lf 954875276826345526) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 9150666047623862812768) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929895) (lf 7231889378995314442276) (lf 62129856929895) (lf 62129856929895)) (lf 123154362794074)) (node (node (lf 11476967587) (lf 9150539929242110165056) (lf 11476967587) (lf 11476967587)) (node (lf 119310502109321) (lf 134700912476192) (lf 119310502109321) (lf 119310502109321)) (node (lf 2039929) (lf 118759604551760) (lf 2039929) (lf 2039929)) (lf 1117009263874179096))) (node (node (node (lf 11074117765) (lf 900814489514475564) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 8265096220299510841420) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 7969876220142187741192) (lf 53332287234073) (lf 53332287234073)) (lf 3162439)) (node (node (lf 7600842271574581133446) (lf 8486457135990288580660) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819259547) (lf 16107044954) (lf 12819259547) (lf 12819259547)) (node (lf 9003074083391570215076) (lf 909809593470238742) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9060433974)) (node (node (lf 88521223397517) (lf 737334) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853765) (lf 1117019159881777254) (lf 117111478853765) (lf 117111478853765)) (node (lf 131957436039342) (lf 882806693175001126) (lf 131957436039342) (lf 131957436039342)) (lf 9060728938)) (node (node (lf 12148121765) (lf 105561572720704) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 1103500667102363686) (lf 1679437) (lf 1679437)) (node (lf 69826908110910) (lf 107759119499332) (lf 69826908110910) (lf 69826908110910)) (lf 123153758814232))) (node (node (node (lf 9740205138888510980100) (lf 136350985551916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 1117004865827717196) (lf 16040583343) (lf 16040583343)) (node (lf 51683154083866) (lf 7453160222693544607756) (lf 51683154083866) (lf 51683154083866)) (lf 3178857)) (node (node (lf 11879456905) (lf 1116991671688183860) (lf 11879456905) (lf 11879456905)) (node (lf 4362584112) (lf 15436071014) (lf 4362584112) (lf 4362584112)) (node (lf 1108016365720846502) (lf 747685506053357600) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035937874786959432)) (node (node (lf 10805829783) (lf 1035951066443415606) (lf 10805829783) (lf 10805829783)) (node (lf 113812943986883) (lf 1103490769484300296) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175186096) (lf 828759099868315690) (lf 16175186096) (lf 16175186096)) (lf 112155286749208)) (node (node (lf 11879637157) (lf 918844281186779208) (lf 11879637157) (lf 11879637157)) (node (lf 1695823) (lf 134703463465030) (lf 1695823) (lf 1695823)) (node (lf 3326217) (lf 8781623067663315697738) (lf 3326217) (lf 3326217)) (lf 864776894657511452)))) (node (node (node (node (lf 1106053) (lf 8412724189696705167388) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 13422805064) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192777) (lf 134706147213392) (lf 62128917192777) (lf 62128917192777)) (lf 3326235)) (node (node (lf 95118293082253) (lf 98964502659124) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686353) (lf 14227947604) (lf 16174686353) (lf 16174686353)) (node (lf 53332622835744) (lf 7453277316283856453644) (lf 53332622835744) (lf 53332622835744)) (lf 94565113888779)) (node (node (lf 116560313335940) (lf 1026926274868150326) (lf 116560313335940) (lf 116560313335940)) (node (lf 15235326147) (lf 136347495776346) (lf 15235326147) (lf 15235326147)) (node (lf 60480320979018) (lf 891800694129475616) (lf 60480320979018) (lf 60480320979018)) (lf 15436144742)) (node (node (lf 123705863938193) (lf 7822338327135587500096) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729796874309) (lf 1103478675795738646) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007269) (lf 104465953325118) (lf 2007269) (lf 2007269)) (lf 1117002666804314136))) (node (node (node (lf 1089541) (lf 954857684640120876) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 1035937872572366920) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564368595) (lf 828753600028393480) (lf 14564368595) (lf 14564368595)) (lf 3178801)) (node (node (lf 1302673) (lf 900818889976905780) (lf 1302673) (lf 1302673)) (node (lf 12416622771) (lf 9150621005030519259220) (lf 12416622771) (lf 12416622771)) (node (lf 15504007363) (lf 1071933684510949388) (lf 15504007363) (lf 15504007363)) (lf 1008905281637974068)) (node (node (lf 10404098780955983101962) (lf 112157300195382) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 97926681115941660810297348) (lf 8855473108646722584676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856897071) (lf 792723701350400036) (lf 62129856897071) (lf 62129856897071)) (lf 1026943867054456843)) (node (node (lf 8338730055520019054755) (lf 125357211287616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760746287240) (lf 1103478676735262756) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121139288) (lf 1071975470918910040) (lf 8121139288) (lf 8121139288)) (lf 15301640216))) (node (node (node (lf 13221798021) (lf 112161729380396) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 9150539935839179931724) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 7969885227341442498568) (lf 123709622493385) (lf 123709622493385)) (lf 3293511)) (node (node (lf 3288473613) (lf 12080332852) (lf 3288473613) (lf 3288473613)) (node (lf 12752142490) (lf 126458870415456) (lf 12752142490) (lf 12752142490)) (node (lf 61029942616135) (lf 828753601236353050) (lf 61029942616135) (lf 61029942616135)) (lf 12886040640)) (node (node (lf 1302559) (lf 868406) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1117024657439916144) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856913489) (lf 972878685722574886) (lf 62129856913489) (lf 62129856913489)) (lf 864776894657298456)) (node (node (lf 15369281669) (lf 9150593972437638709312) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 1103478677137915946) (lf 44535388872717) (lf 44535388872717)) (node (lf 3187075) (lf 909835981749305414) (lf 3187075) (lf 3187075)) (lf 1117018059967332376))) (node (node (node (lf 900799099506311300) (lf 1080958476085837868) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446929) (lf 1008918475173527628) (lf 62126769446929) (lf 62126769446929)) (node (lf 69825498701915) (lf 7453205258689818394636) (lf 69825498701915) (lf 69825498701915)) (lf 3342697)) (node (node (lf 1237139) (lf 1008905279691817012) (lf 1237139) (lf 1237139)) (node (lf 106115691389105) (lf 136355548954736) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 792721500716531744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026932871938015243)) (node (node (lf 12819095707) (lf 125351439925302) (lf 12819095707) (lf 12819095707)) (node (lf 927851487757353094) (lf 1103503963624030216) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974899) (lf 7453367404769078444074) (lf 974899) (lf 974899)) (lf 126450682740760)) (node (node (lf 11879637129) (lf 918844283602698312) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 134705074077790) (lf 7449747535) (lf 7449747535)) (node (lf 3260685) (lf 118754235842640) (lf 3260685) (lf 3260685)) (lf 1035913683047727132))))) (node (node (node (node (node (lf 90117) (lf 8412580074508629049372) (lf 90117) (lf 90117)) (node (lf 12416589961) (lf 954873079279550536) (lf 12416589961) (lf 12416589961)) (node (lf 7449731143) (lf 134703328395332) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 999917871512141912) (lf 3244303) (lf 3244303))) (node (node (lf 614411) (lf 8486529189186280128556) (lf 614411) (lf 614411)) (node (lf 106114751783085) (lf 9150621000632472748108) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034212510) (lf 8191093036038052151308) (lf 15034212510) (lf 15034212510)) (lf 3219847)) (node (node (lf 14161240211) (lf 1035926878798266420) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272032) (lf 1080987063388209242) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129454243913) (lf 101165807829024) (lf 62129454243913) (lf 62129454243913)) (lf 112158642372619)) (node (node (lf 1318945) (lf 126452293746742) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1103473177566429196) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 101166881570864) (lf 2023669) (lf 2023669)) (lf 1026926274868150296))) (node (node (node (lf 1138823) (lf 9150620974244193681436) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 1117002666804461640) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461164236816) (lf 7231754255613330292744) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3178789)) (node (node (lf 6346382602072256233604) (lf 864790090541957172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187603) (lf 116555346821204) (lf 3557187603) (lf 3557187603)) (node (lf 15101313184) (lf 101164465848332) (lf 15101313184) (lf 15101313184)) (lf 98959670804487)) (node (node (lf 10256632915856606773254) (lf 109957203165238) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 8486529217773582450784) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 1071944679627030560) (lf 16175177933) (lf 16175177933)) (lf 16107044875)) (node (node (lf 1008911880453079196) (lf 8486421113790339317824) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57730333810761) (lf 134700241584150) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121147495) (lf 107764488208452) (lf 8121147495) (lf 8121147495)) (lf 1117004865827602456))) (node (node (node (lf 4630618117) (lf 1116987273641377836) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 1117002666804592712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287332425) (lf 101164197216264) (lf 53332287332425) (lf 53332287332425)) (lf 3326257)) (node (node (lf 1695883) (lf 918833287144243252) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 9150666041026793046100) (lf 34638307581975) (lf 34638307581975)) (node (lf 57181383442468) (lf 909828289865531414) (lf 57181383442468) (lf 57181383442468)) (lf 98965107064884)) (node (node (lf 1286173) (lf 1008922871206674486) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 9150666049822886068324) (lf 117111747289283) (lf 117111747289283)) (node (lf 110620845065368920025317422) (lf 8781532974780047196196) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1117015861950873696)) (node (node (lf 10773132750418740527108) (lf 12885934144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 134701181108260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1121531563521802424) (lf 891820483728162884) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7114276888))) (node (node (node (lf 1122439) (lf 954857686116761644) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 13691076684) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007636) (lf 999873890375827464) (lf 136354476007636) (lf 136354476007636)) (lf 3211601)) (node (node (lf 3288604689) (lf 131953475846196) (lf 3288604689) (lf 3288604689)) (node (lf 69823216672815) (lf 126459138850916) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143526567) (lf 84669375315994) (lf 131407143526567) (lf 131407143526567)) (lf 105562445267008)) (node (node (lf 2080595991) (lf 125351037190198) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 1103472077786349576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129789796400) (lf 8191246172719034187814) (lf 62129789796400) (lf 62129789796400)) (lf 85770362912792)) (node (node (lf 1368103) (lf 9150620994035402981440) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1103490772168654896) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326211) (lf 972886378143219782) (lf 3326211) (lf 3326211)) (lf 1117024657037197336)))) (node (node (node (node (lf 155659) (lf 9150485866255372320796) (lf 155659) (lf 155659)) (node (lf 101166882275464) (lf 13422510152) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714443) (lf 1103500669249847366) (lf 16040714443) (lf 16040714443)) (lf 3227927)) (node (node (lf 1663115) (lf 1116987273641803820) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 9150666036628746534988) (lf 12953460909) (lf 12953460909)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 131950724382744)) (node (node (lf 12147990661) (lf 9150666023434607001652) (lf 12147990661) (lf 12147990661)) (node (lf 4765294659) (lf 125351439925338) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 7305793446681575456800) (lf 66527500738633) (lf 66527500738633)) (lf 116557293109332)) (node (node (lf 53330676293657) (lf 1117024657037197366) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933703852103) (lf 1103489670241091596) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023635) (lf 972874282441506864) (lf 2023635) (lf 2023635)) (lf 105561572507672))) (node (node (node (lf 1204363) (lf 7379508371979579588652) (lf 1204363) (lf 1204363)) (node (lf 26391299260428) (lf 9150593976835685220424) (lf 26391299260428) (lf 26391299260428)) (node (lf 14295916691) (lf 7231817306008113594376) (lf 14295916691) (lf 14295916691)) (lf 3211559)) (node (node (lf 253963) (lf 7822320306140008218676) (lf 253963) (lf 253963)) (node (lf 1466531) (lf 8855446078252865290324) (lf 1466531) (lf 1466531)) (node (lf 6913040483) (lf 7969876222341210996748) (lf 6913040483) (lf 6913040483)) (lf 918833289090400308)) (node (node (lf 10604437638) (lf 1080973869248479286) (lf 10604437638) (lf 10604437638)) (node (lf 46734412161093) (lf 9150621011627589025888) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906480301) (lf 1071944679627227168) (lf 15906480301) (lf 15906480301)) (lf 16644137080)) (node (node (lf 2885984291) (lf 954868680159297600) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 1103478676466827296) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798647) (lf 1071965575314260038) (lf 7986798647) (lf 7986798647)) (lf 1008922871206674456))) (node (node (node (lf 11074084997) (lf 8265006130714777223212) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 1117002667207360584) (lf 3288719403) (lf 3288719403)) (node (lf 48933972287513) (lf 7305793433487435923464) (lf 48933972287513) (lf 48933972287513)) (lf 3195205)) (node (node (lf 1433759) (lf 116560312827956) (lf 1433759) (lf 1433759)) (node (lf 16711622837) (lf 15301640282) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260036) (lf 1071957876451164182) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 98965107228724)) (node (node (lf 1946370060) (lf 1080980466318344246) (lf 1946370060) (lf 1946370060)) (node (lf 125907840344261) (lf 126452293779558) (lf 125907840344261) (lf 125907840344261)) (node (lf 131957436235982) (lf 828755801064947750) (lf 131957436235982) (lf 131957436235982)) (lf 1117018060974129252)) (node (node (lf 15369281699) (lf 105560230543424) (lf 15369281699) (lf 15369281699)) (node (lf 113263389532298) (lf 1103489671985922086) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826975227999) (lf 909834883848290372) (lf 69826975227999) (lf 69826975227999)) (lf 1035951066443415576))) (node (node (node (lf 1122313) (lf 11543461932) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 1035940071327088716) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905995) (lf 999873891047030792) (lf 52232909905995) (lf 52232909905995)) (lf 3178841)) (node (node (lf 10805715085) (lf 1035926877187555380) (lf 10805715085) (lf 10805715085)) (node (lf 105565935485086) (lf 15301853284) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407143297191) (lf 828753601639006240) (lf 131407143297191) (lf 131407143297191)) (lf 109960491647048)) (node (node (lf 6375596055) (lf 136347495645238) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 134702523547656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175186156) (lf 999890383721447462) (lf 16175186156) (lf 16175186156)) (lf 1026919677798285336)) (node (node (lf 15503515811) (lf 1116998269160849472) (lf 15503515811) (lf 15503515811)) (node (lf 129756131049612) (lf 134701986414640) (lf 129756131049612) (lf 129756131049612)) (node (lf 3227913) (lf 999910174259544138) (lf 3227913) (lf 3227913)) (lf 7084360458003596869660)))) (node (node (node (node (lf 548883) (lf 125354795368476) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 13422641224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 134703731245130) (lf 53331750395977) (lf 53331750395977)) (lf 3195163)) (node (node (lf 81000833945388945089052676) (lf 918833285130797108) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607917) (lf 123159530176596) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287299617) (lf 765688909446594572) (lf 53332287299617) (lf 53332287299617)) (lf 11543085067)) (node (node (lf 98966516678788) (lf 12885426230) (lf 98966516678788) (lf 98966516678788)) (node (lf 13356277955) (lf 1117019159478976602) (lf 13356277955) (lf 13356277955)) (node (lf 13282196226605860044872) (lf 7453376406470775062560) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 15033491552)) (node (node (lf 106113677910173) (lf 109964048269376) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964745) (lf 1103466581167652886) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 1071953475720249392) (lf 1728691) (lf 1728691)) (lf 1026930672914726936))) (node (node (node (lf 1597587) (lf 8264952087519248678956) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 8855464086054305038408) (lf 95119232770189) (lf 95119232770189)) (node (lf 5906276434) (lf 7305631303900850290696) (lf 5906276434) (lf 5906276434)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 8486403092794760036404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 434226) (lf 1026937271729553492) (lf 434226) (lf 434226)) (node (lf 15504023779) (lf 909804097522712588) (lf 15504023779) (lf 15504023779)) (lf 12080734260)) (node (node (lf 48930482233353) (lf 13690830902) (lf 48930482233353) (lf 48930482233353)) (node (lf 46734412128261) (lf 1080987064327864416) (lf 46734412128261) (lf 46734412128261)) (node (lf 69826572574827) (lf 7453250307880231714852) (lf 69826572574827) (lf 69826572574827)) (lf 131948912263179)) (node (node (lf 12013838499) (lf 954868682575216704) (lf 12013838499) (lf 12013838499)) (node (lf 118760746303684) (lf 134700912672800) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528440295513) (lf 122058139484240) (lf 66528440295513) (lf 66528440295513)) (lf 116556688949272))) (node (node (node (lf 13221601413) (lf 900814490588217388) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8486457149184428113996) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 8191237149027105013768) (lf 66526963769369) (lf 66526963769369)) (lf 3211591)) (node (node (lf 1187857) (lf 954862084163272756) (lf 1187857) (lf 1187857)) (node (lf 12819194011) (lf 16643981402) (lf 12819194011) (lf 12819194011)) (node (lf 1099008066820014244) (lf 8191327228716233981974) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 131950724382774)) (node (node (lf 10537361549) (lf 15033172022) (lf 10537361549) (lf 10537361549)) (node (lf 125907571875973) (lf 1117024657037197418) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080995317645164718) (lf 891813892429758502) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 136348502573176)) (node (node (lf 15369347237) (lf 8412724209487914467392) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 1103503965637296166) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826907979838) (lf 972885278631592004) (lf 69826907979838) (lf 69826907979838)) (lf 1035953265466703896))) (node (node (node (lf 9740205143287027277830) (lf 11543756844) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450033) (lf 112158642487372) (lf 1450033) (lf 1450033)) (node (lf 51683154018330) (lf 675616915288408076) (lf 51683154018330) (lf 51683154018330)) (lf 3211625)) (node (node (lf 11879587985) (lf 98964502954036) (lf 11879587985) (lf 11879587985)) (node (lf 4362584096) (lf 16107044970) (lf 4362584096) (lf 4362584096)) (node (lf 1071983720075411622) (lf 7305676353091263610912) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1117002667811340360)) (node (node (lf 12819112095) (lf 123152416636982) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 1103492968507588616) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175169712) (lf 792726999885283370) (lf 16175169712) (lf 16175169712)) (lf 442392)) (node (node (lf 12416508069) (lf 8265060189303468556360) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 134703731900490) (lf 5436465227) (lf 5436465227)) (node (lf 3178765) (lf 999910174930747466) (lf 3178765) (lf 3178765)) (lf 900805692213346332)))) (node (node (node (node (lf 1138821) (lf 8486511165991677591580) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1008916274136957000) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 134704670769240) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178785)) (node (node (lf 112711552868493) (lf 7379562419573154644020) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 131955623329876) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332220182560) (lf 792710507210866700) (lf 53332220182560) (lf 53332220182560)) (lf 94567328989228)) (node (node (lf 954862087519223940) (lf 1035933474257109046) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 13624729795) (lf 8456585306) (lf 13624729795) (lf 13624729795)) (node (lf 60480320978986) (lf 8781541979780278698016) (lf 60480320978986) (lf 60480320978986)) (lf 15435874315)) (node (node (lf 123708011454621) (lf 112163071557696) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120437257) (lf 134702523662358) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007253) (lf 972881985465417790) (lf 2007253) (lf 2007253)) (lf 109959619084312))) (node (node (node (lf 872488965) (lf 11543167020) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 8855473093253559795784) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916741) (lf 7453250292487068925960) (lf 14295916741) (lf 14295916741)) (lf 3211569)) (node (node (lf 1433745) (lf 7822338320538517733428) (lf 1433745) (lf 1433745)) (node (lf 12148170917) (lf 1035944470984310868) (lf 12148170917) (lf 12148170917)) (node (lf 15504007331) (lf 828750302432985110) (lf 15504007331) (lf 15504007331)) (lf 1008905281906409524)) (node (node (lf 85232590831888008332066826) (lf 1117004865827602486) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115943860034904068) (lf 9150621013826612281444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69826438324327) (lf 101166076264484) (lf 69826438324327) (lf 69826438324327)) (lf 1026943869671735392)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 134702523777060) (lf 1663051) (lf 1663051)) (node (lf 8121024600) (lf 130854232637544) (lf 8121024600) (lf 8121024600)) (lf 15435874328))) (node (node (node (lf 73735) (lf 9150503889449974857772) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 954875279644983372) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 891787499989942280) (lf 136904298930389) (lf 136904298930389)) (lf 3342663)) (node (node (lf 5435957261) (lf 123157382692916) (lf 5435957261) (lf 5435957261)) (node (lf 12752076954) (lf 15033253984) (lf 12752076954) (lf 12752076954)) (node (lf 61029942616103) (lf 7453250302382673575962) (lf 61029942616103) (lf 61029942616103)) (lf 105559156588551)) (node (node (lf 2214846491) (lf 16107044918) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167502018) (lf 1103458883646619656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856913457) (lf 999900283486847014) (lf 62129856913457) (lf 62129856913457)) (lf 10469212184)) (node (node (lf 125906229502117) (lf 1008911878103760960) (lf 125906229502117) (lf 125906229502117)) (node (lf 43985633099844) (lf 134701583564842) (lf 43985633099844) (lf 43985633099844)) (node (lf 3195139) (lf 8191264204709729747014) (lf 3195139) (lf 3195139)) (lf 125352782102552))) (node (node (node (lf 1138699) (lf 1116987273641672748) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681342992) (lf 8486529206778466173004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701903) (lf 720652911562194956) (lf 69825498701903) (lf 69825498701903)) (lf 3285391)) (node (node (lf 1269907) (lf 8855446060660679245876) (lf 1269907) (lf 1269907)) (node (lf 106115691389089) (lf 16107159664) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129454243941) (lf 792721502327144480) (lf 62129454243941) (lf 62129454243941)) (lf 1026932874555457612)) (node (node (lf 14966579355) (lf 1117018059967332406) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 134699302060040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 909820588586516522) (lf 811091) (lf 811091)) (lf 131948911968280)) (node (node (lf 12416508041) (lf 116561655005256) (lf 12416508041) (lf 12416508041)) (node (lf 5302214727) (lf 16443179112) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 1071975465952673872) (lf 3293453) (lf 3293453)) (lf 1116978477548355612))))) (node (node (node (node (node (lf 155653) (lf 8486367050803601473564) (lf 155653) (lf 155653)) (node (lf 101166882275492) (lf 8855392028460266979400) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 8781650096957661364312) (lf 3293455) (lf 3293455))) (node (node (lf 1155211) (lf 9150611975841031946284) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 1035940072937799756) (lf 12953460911) (lf 12953460911)) (node (lf 123160269275294) (lf 738667311682322444) (lf 123160269275294) (lf 123160269275294)) (lf 109960491499544)) (node (node (lf 12147990675) (lf 1080962874132480052) (lf 12147990675) (lf 12147990675)) (node (lf 106115624206496) (lf 1117015860944044122) (lf 106115624206496) (lf 106115624206496)) (node (lf 66527500755017) (lf 972878685319921696) (lf 66527500755017) (lf 66527500755017)) (lf 14228185172)) (node (node (lf 35736342732825) (lf 131948912394294) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 1103475376589717516) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 972878686393663536) (lf 2007267) (lf 2007267)) (lf 1035933474257109016))) (node (node (node (lf 1204359) (lf 1116978477951549468) (lf 1204359) (lf 1204359)) (node (lf 26391299309604) (lf 109959619231816) (lf 26391299309604) (lf 26391299309604)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (lf 3195173)) (node (node (lf 7526974222789667537028) (lf 8265006135112823734324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482931) (lf 1080980466318393428) (lf 1482931) (lf 1482931)) (node (lf 123709958062240) (lf 7453340366678639755276) (lf 123709958062240) (lf 123709958062240)) (lf 98959670804491)) (node (node (lf 86871553228934) (lf 1008916274136809526) (lf 86871553228934) (lf 86871553228934)) (node (lf 8338874188302428700867) (lf 1026943867457142880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 8191327234213792120864) (lf 16175177901) (lf 16175177901)) (lf 16107266160)) (node (node (lf 1008911880453079184) (lf 9150503900445091135552) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933703852041) (lf 134700510019610) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 107764488405060) (lf 8121147447) (lf 8121147447)) (lf 112158642372632))) (node (node (node (lf 4630814725) (lf 7379562415175108132908) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 109959619362888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769429) (lf 972878683709308936) (lf 66526963769429) (lf 66526963769429)) (lf 3277119)) (node (node (lf 1302663) (lf 8855355988668131672116) (lf 1302663) (lf 1302663)) (node (lf 531458844581576742) (lf 1080980467258097748) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 55531914428452) (lf 101165136740374) (lf 55531914428452) (lf 55531914428452)) (lf 98965375500340)) (node (node (lf 18143888236557) (lf 1026937269984591926) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 1080989263351119972) (lf 125907840311491) (lf 125907840311491)) (node (lf 110621361578709332299202606) (lf 999889283538616356) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 123153758814215)) (node (node (lf 10773348923200854310916) (lf 1008911876090445888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 1103512761596231716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905573990584) (lf 891820485338775620) (lf 136905573990584) (lf 136905573990584)) (lf 136347495645208))) (node (node (node (lf 1237127) (lf 8855392013067104190508) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 131955086458956) (lf 16040468655) (lf 16040468655)) (node (lf 136354006204616) (lf 74773770665992) (lf 136354006204616) (lf 136354006204616)) (lf 3244369)) (node (node (lf 5436088337) (lf 136351522422836) (lf 5436088337) (lf 5436088337)) (node (lf 11732696719070564040734) (lf 15301689444) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 127008828350631) (lf 7305649331493499338784) (lf 127008828350631) (lf 127008828350631)) (lf 918844284475113544)) (node (node (lf 4228112411) (lf 126450683035702) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167501956) (lf 1103473177297993736) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129789599792) (lf 91266445082662) (lf 62129789599792) (lf 62129789599792)) (lf 94561624227864)) (node (node (lf 10846928735012479320070) (lf 1116998268758081600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886822541) (lf 1103492971191943216) (lf 130305886822541) (lf 130305886822541)) (node (lf 3350935) (lf 8781623065464292442182) (lf 3350935) (lf 3350935)) (lf 131949851967512)))) (node (node (node (node (lf 286731) (lf 900805695837372444) (lf 286731) (lf 286731)) (node (lf 101166882259080) (lf 123158724870216) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972615) (lf 134703462809670) (lf 14966972615) (lf 14966972615)) (lf 3277079)) (node (node (lf 1155085) (lf 94566456573996) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 1080976069211586636) (lf 11879686289) (lf 11879686289)) (node (lf 53332690018385) (lf 7305676342096147333132) (lf 53332690018385) (lf 53332690018385)) (lf 810742500255236140)) (node (node (lf 14295474309) (lf 1080962875072053300) (lf 14295474309) (lf 14295474309)) (node (lf 5033730115) (lf 1117018059967332442) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642313) (lf 882793493264105504) (lf 66528037642313) (lf 66528037642313)) (lf 1117009264881107028)) (node (node (lf 53330676293649) (lf 131949851967542) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729796874311) (lf 1103490769752735756) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023603) (lf 972874283515314224) (lf 2023603) (lf 2023603)) (lf 918844280247222296))) (node (node (node (lf 1335435) (lf 7822230229749414133804) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1008916276150272072) (lf 97318390292645) (lf 97318390292645)) (node (lf 116562394103954) (lf 693629114774667272) (lf 116562394103954) (lf 116562394103954)) (lf 3227943)) (node (node (lf 385035) (lf 109963242962996) (lf 385035) (lf 385035)) (node (lf 1466515) (lf 1008922873220038740) (lf 1466515) (lf 1466515)) (node (lf 7181475939) (lf 7453376395475658784780) (lf 7181475939) (lf 7181475939)) (lf 918833289358835764)) (node (node (lf 18143619768329) (lf 1117002666804314166) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530505183301) (lf 1117015860944126048) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080994217999302828) (lf 828753601907441700) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1106046)) (node (node (lf 2886000675) (lf 8486457142587358347328) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 134702523744288) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712130791) (lf 111063023091786) (lf 16712130791) (lf 16712130791)) (lf 1026937269984591896))) (node (node (node (lf 13221568645) (lf 9150449846254446313516) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 116561923440716) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 7453367386077380771848) (lf 66526426865689) (lf 66526426865689)) (lf 3227973)) (node (node (lf 1695903) (lf 954862083089530932) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 15435874394) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260004) (lf 7453367393773962166294) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 109960223064118)) (node (node (lf 2147721228) (lf 1117009263874179126) (lf 2147721228) (lf 2147721228)) (node (lf 112713432342661) (lf 9150666050922397696102) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957436235950) (lf 828759099599880230) (lf 131957436235950) (lf 131957436235950)) (lf 125352782102539)) (node (node (lf 125905692565667) (lf 1080969471202115648) (lf 125905692565667) (lf 125905692565667)) (node (lf 112163810721930) (lf 1103490771497566246) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826438225983) (lf 972885277557784644) (lf 69826438225983) (lf 69826438225983)) (lf 123152416636952))) (node (node (node (lf 9739988966106397196292) (lf 123156845821996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 112157300310092) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1071931485487693832) (lf 52232909840411) (lf 52232909840411)) (lf 3342681)) (node (node (lf 11879456909) (lf 98963160776756) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 131956831289446) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 7305658338692754096160) (lf 135805189808295) (lf 135805189808295)) (lf 1026930672914726923)) (node (node (lf 6375858207) (lf 8456454198) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347334) (lf 1103486371437723656) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132507124990128) (lf 8781650069469870669862) (lf 132507124990128) (lf 132507124990128)) (lf 1035926877187244056)) (node (node (lf 15503581351) (lf 7822338331533634011208) (lf 15503581351) (lf 15503581351)) (node (lf 1062962225558880396) (lf 1103512762401538096) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3260681) (lf 111057654382666) (lf 3260681) (lf 3260681)) (lf 8264952078723155656732)))) (node (node (node (node (lf 548899) (lf 131951865233436) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 131954818023496) (lf 11611234467) (lf 11611234467)) (node (lf 62127843418185) (lf 134704670638160) (lf 62127843418185) (lf 62127843418185)) (lf 3277083)) (node (node (lf 81000834017446539126980612) (lf 12080037940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460881) (lf 125358553464916) (lf 12953460881) (lf 12953460881)) (node (lf 53332622901328) (lf 8781415867995595816972) (lf 53332622901328) (lf 53332622901328)) (lf 94567328858156)) (node (node (lf 116558702723204) (lf 105559156588598) (lf 116558702723204) (lf 116558702723204)) (node (lf 13624713411) (lf 126452293746778) (lf 13624713411) (lf 13624713411)) (node (lf 13282196226605860028488) (lf 891800692518862880) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 15301927012)) (node (node (lf 123705863954589) (lf 900825484630753344) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259986953) (lf 1103469879702585366) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108019663920054450) (lf 891817192172601406) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1035937872303685656))) (node (node (node (lf 1597603) (lf 8855247897879028072492) (lf 1597603) (lf 1597603)) (node (lf 130303739125925) (lf 9150611991234194735176) (lf 130303739125925) (lf 130303739125925)) (node (lf 5704925252) (lf 720650712538939400) (lf 5704925252) (lf 5704925252)) (lf 3244331)) (node (node (lf 1187979) (lf 900818888634728500) (lf 1187979) (lf 1187979)) (node (lf 3557179428) (lf 1035944469642133588) (lf 3557179428) (lf 3557179428)) (node (lf 15369789635) (lf 8781559983183671934988) (lf 15369789635) (lf 15369789635)) (lf 98965106933812)) (node (node (lf 48380659310600) (lf 112156226453558) (lf 48380659310600) (lf 48380659310600)) (node (lf 97926090784102505085681668) (lf 1117015861346893920) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856929839) (lf 765702103586127908) (lf 62129856929839) (lf 62129856929839)) (lf 136348502523994)) (node (node (lf 11476983971) (lf 12885639232) (lf 11476983971) (lf 11476983971)) (node (lf 110514207752328) (lf 1103473179177041956) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528373178456) (lf 12348883024) (lf 66528373178456) (lf 66528373178456)) (lf 737304))) (node (node (node (lf 1351813) (lf 9150485875051465343020) (lf 1351813) (lf 1351813)) (node (lf 4228243499) (lf 954875278302806092) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 882780300735184904) (lf 66526426767385) (lf 66526426767385)) (lf 3227975)) (node (node (lf 1140957193) (lf 8855392017465150701620) (lf 1140957193) (lf 1140957193)) (node (lf 12013887643) (lf 1032282) (lf 12013887643) (lf 12013887643)) (node (lf 1892455) (lf 999881587628425238) (lf 1892455) (lf 1892455)) (lf 918839886428602432)) (node (node (lf 10805813389) (lf 15301640246) (lf 10805813389) (lf 10805813389)) (node (lf 125908377247941) (lf 131949851967594) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407076245678) (lf 909828290939273254) (lf 131407076245678) (lf 131407076245678)) (lf 136348771008632)) (node (node (lf 12148056197) (lf 8486511185782886891584) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921869) (lf 134701315325990) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826371108926) (lf 999906876395864132) (lf 69826371108926) (lf 69826371108926)) (lf 125351439925272))) (node (node (node (lf 13490004101) (lf 1035922479141044268) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446957) (lf 1008918473831350348) (lf 62126769446957) (lf 62126769446957)) (node (lf 50033282596890) (lf 7453178237092054122508) (lf 50033282596890) (lf 50033282596890)) (lf 3228009)) (node (node (lf 1204243) (lf 8412724202890844700724) (lf 1204243) (lf 1204243)) (node (lf 35738289045536) (lf 16643981418) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108012517094375590) (lf 7453250305681208459296) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 109960223506504)) (node (node (lf 14966595743) (lf 1080987063388209206) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 134699301863432) (lf 127007486189767) (lf 127007486189767)) (node (lf 974947) (lf 101166478917674) (lf 974947) (lf 974947)) (lf 123151745204248)) (node (node (lf 11208532105) (lf 918844282260521032) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 16443179088) (lf 5436465223) (lf 5436465223)) (node (lf 3195149) (lf 8781650089261079969866) (lf 3195149) (lf 3195149)) (lf 1008892084880850972)))) (node (node (node (node (lf 1204357) (lf 1008892085552283676) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 1035937872303833160) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 134705073422430) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244321)) (node (node (lf 112710479093893) (lf 7527136372163099492404) (lf 112710479093893) (lf 112710479093893)) (node (lf 8855301943827497320592) (lf 136353669906516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123710025179297) (lf 882806691430170636) (lf 123710025179297) (lf 123710025179297)) (lf 1080958476085461003)) (node (node (lf 116560313417860) (lf 105561572507702) (lf 116560313417860) (lf 116560313417860)) (node (lf 14161600707) (lf 1117024657037197402) (lf 14161600707) (lf 14161600707)) (node (lf 60480320782378) (lf 909815091028377632) (lf 60480320782378) (lf 60480320782378)) (lf 1106026)) (node (node (lf 123708011454609) (lf 918839883140268096) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745221) (lf 1103489670912180246) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007221) (lf 104465953521726) (lf 2007221) (lf 2007221)) (lf 954875276826345496))) (node (node (node (lf 2483101701) (lf 94564040228908) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 9150620998433449492552) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368581) (lf 855785093397463048) (lf 14564368581) (lf 14564368581)) (lf 3244337)) (node (node (lf 1695889) (lf 112162266251316) (lf 1695889) (lf 1695889)) (node (lf 12416622757) (lf 1080980466318524500) (lf 12416622757) (lf 12416622757)) (node (lf 1876069) (lf 828753600967917590) (lf 1876069) (lf 1876069)) (lf 1026919680415924276)) (node (node (lf 10671595675) (lf 112158642372662) (lf 10671595675) (lf 10671595675)) (node (lf 112713432342723) (lf 1035953267077333092) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076833839) (lf 972878685588357156) (lf 61030076833839) (lf 61030076833839)) (lf 1035951068658057312)) (node (node (lf 29140078338083) (lf 12885770304) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829040083011) (lf 1103490771363348516) (lf 58829040083011) (lf 58829040083011)) (node (lf 136905775325369) (lf 882809987549134910) (lf 136905775325369) (lf 136905775325369)) (lf 16107044888))) (node (node (node (lf 188423) (lf 918828890439909420) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 13690945612) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026697) (lf 909801896888844296) (lf 136903762026697) (lf 136903762026697)) (lf 3195211)) (node (node (lf 2214731785) (lf 125356405981236) (lf 2214731785) (lf 2214731785)) (node (lf 11946770586) (lf 131956428636256) (lf 11946770586) (lf 11946770586)) (node (lf 57731273252903) (lf 101165405175834) (lf 57731273252903) (lf 57731273252903)) (lf 105562445135936)) (node (node (lf 2214846487) (lf 16643981366) (lf 2214846487) (lf 2214846487)) (node (lf 7822338331541218279556) (lf 1103464381204840456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856716849) (lf 101166210678822) (lf 62129856716849) (lf 62129856716849)) (lf 1026906483658555416)) (node (node (lf 125905692565637) (lf 1026926275271098432) (lf 125905692565637) (lf 125905692565637)) (node (lf 43985633099788) (lf 134701583761450) (lf 43985633099788) (lf 43985633099788)) (node (lf 3252619) (lf 972886377069412422) (lf 3252619) (lf 3252619)) (lf 1117019159478976536))) (node (node (node (lf 106507) (lf 94566456442924) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 9150611993433217990732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 69825498701855) (lf 720652913172807692) (lf 69825498701855) (lf 69825498701855)) (lf 3309935)) (node (node (lf 1466515) (lf 9150593965840568942644) (lf 1466515) (lf 1466515)) (node (lf 106115691323553) (lf 16644030584) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 8781442900588476366880) (lf 66527500755045) (lf 66527500755045)) (lf 112157300195339)) (node (node (lf 12819095703) (lf 125352782102582) (lf 12819095703) (lf 12819095703)) (node (lf 1035937878814244998) (lf 1103512759717183496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811059) (lf 8191264189316566958122) (lf 811059) (lf 811059)) (lf 136347495350296)) (node (node (lf 12416589989) (lf 954873078205808712) (lf 12416589989) (lf 12416589989)) (node (lf 6375989323) (lf 134706147819630) (lf 6375989323) (lf 6375989323)) (node (lf 3326221) (lf 122052770775120) (lf 3326221) (lf 3326221)) (lf 85770363125788))))) (node (node (node (node (node (lf 286725) (lf 864776897476165660) (lf 286725) (lf 286725)) (node (lf 96768164659336) (lf 9150539933640156676168) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893198023) (lf 134703328591940) (lf 13893198023) (lf 13893198023)) (node (lf 3326223) (lf 1071975465952804952) (lf 3326223) (lf 3326223))) (node (node (lf 1269899) (lf 9150620983040286703660) (lf 1269899) (lf 1269899)) (node (lf 16174686383) (lf 1117004865827848268) (lf 16174686383) (lf 16174686383)) (node (lf 123160269275294) (lf 828753600296828940) (lf 123160269275294) (lf 123160269275294)) (lf 1105944)) (node (node (lf 14295474323) (lf 1116991671688314932) (lf 14295474323) (lf 14295474323)) (node (lf 106115221553312) (lf 123153758814298) (lf 106115221553312) (lf 106115221553312)) (node (lf 66528037642341) (lf 101165808025632) (lf 66528037642341) (lf 66528037642341)) (lf 116557292978260)) (node (node (lf 53328528777241) (lf 136347495776310) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 1103478675124649996) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007219) (lf 101166881767472) (lf 2007219) (lf 2007219)) (lf 105560230330392))) (node (node (node (lf 1335431) (lf 810742494550982700) (lf 1335431) (lf 1335431)) (node (lf 26391299309580) (lf 1008916274808094792) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107603027) (lf 630578719991365640) (lf 6107603027) (lf 6107603027)) (lf 3227941)) (node (node (lf 7527046280383705464964) (lf 8855301945472603127860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 116556688998484) (lf 12148170915) (lf 12148170915)) (node (lf 15101264032) (lf 855760901994168332) (lf 15101264032) (lf 15101264032)) (lf 864790093830291508)) (node (node (lf 86871553228934) (lf 1035937872303685686) (lf 86871553228934) (lf 86871553228934)) (node (lf 1613893) (lf 9150612004428334268512) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 972865487422292000) (lf 15906676941) (lf 15906676941)) (lf 16644104312)) (node (node (lf 1008911880453062800) (lf 918839885556187200) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729796874249) (lf 1103472079396962336) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523800679) (lf 108863999836230) (lf 8523800679) (lf 8523800679)) (lf 14227767320))) (node (node (node (lf 9463472261) (lf 105564659515436) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 9150666034429723279432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287332377) (lf 101164197412872) (lf 53332287332377) (lf 53332287332377)) (lf 3350935)) (node (node (lf 1433735) (lf 9150503893848021368884) (lf 1433735) (lf 1433735)) (node (lf 12953526453) (lf 1117009264277127252) (lf 12953526453) (lf 12953526453)) (node (lf 57181383196708) (lf 972878684648833046) (lf 57181383196708) (lf 57181383196708)) (lf 1080962875944468532)) (node (node (lf 2147721242) (lf 1035944469373550646) (lf 2147721242) (lf 2147721242)) (node (lf 125908377182403) (lf 1117018060370149476) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192058063) (lf 8191327236412815376420) (lf 132507192058063) (lf 132507192058063)) (lf 125351439925259)) (node (node (lf 11611185315) (lf 1026926274868363328) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 134702523793446) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007277) (lf 909834882237677636) (lf 2007277) (lf 2007277)) (lf 8456454168))) (node (node (node (lf 1368199) (lf 9150539918246993887276) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 136353133035596) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007624) (lf 8191327221019652587528) (lf 136354476007624) (lf 136354476007624)) (lf 3293521)) (node (node (lf 5436219409) (lf 12080627764) (lf 5436219409) (lf 5436219409)) (node (lf 12953575599) (lf 131956697071716) (lf 12953575599) (lf 12953575599)) (node (lf 135805726941383) (lf 738678305187987488) (lf 135805726941383) (lf 135805726941383)) (lf 954873081494143048)) (node (node (lf 6375596059) (lf 7114276918) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1103475376321282056) (lf 1630279) (lf 1630279)) (node (lf 62129386946608) (lf 1071947978161913894) (lf 62129386946608) (lf 62129386946608)) (lf 11543085080)) (node (node (lf 10847144907794593103878) (lf 105561572851776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129756131049668) (lf 134701986218032) (lf 129756131049668) (lf 129756131049668)) (node (lf 3178761) (lf 999907975907491910) (lf 3178761) (lf 3178761)) (lf 136347898544152)))) (node (node (node (node (lf 548875) (lf 9150539909450900865052) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1103512763877933126) (lf 16040714439) (lf 16040714439)) (lf 3293463)) (node (node (lf 42334217805837) (lf 9150666019036560490540) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 1117004866230616140) (lf 16174686381) (lf 16174686381)) (node (lf 53332690018337) (lf 7453250294686092181516) (lf 53332690018337) (lf 53332690018337)) (lf 864785690750451723)) (node (node (lf 14295670941) (lf 1116991672091082804) (lf 14295670941) (lf 14295670941)) (node (lf 5033746499) (lf 126450951569498) (lf 5033746499) (lf 5033746499)) (node (lf 13282160193960349040712) (lf 8191237162221244547104) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 116557293273172)) (node (node (lf 87046200935750735069642768) (lf 136347898544182) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453641) (lf 134699570298892) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859795) (lf 8781623053369664536624) (lf 1859795) (lf 1859795)) (lf 13422362648))) (node (node (node (lf 1597579) (lf 98967589650476) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 8486529204579442917448) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 693629116385280008) (lf 1744981) (lf 1744981)) (lf 3260711)) (node (node (lf 647179) (lf 900818887560986676) (lf 647179) (lf 647179)) (node (lf 1482805) (lf 1026937270387376212) (lf 1482805) (lf 1482805)) (node (lf 6778806339) (lf 909804095912099852) (lf 6778806339) (lf 6778806339)) (lf 12080701492)) (node (node (lf 48930482233367) (lf 109959619084342) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042054213) (lf 123153758896224) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 828755800930730020) (lf 1957999) (lf 1957999)) (lf 1138814)) (node (node (lf 11208532131) (lf 954868681233039424) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125705) (lf 1103486373048336416) (lf 119310502125705) (lf 119310502125705)) (node (lf 16645021926) (lf 972888582535184458) (lf 16645021926) (lf 16645021926)) (lf 116555346771992))) (node (node (node (lf 1155205) (lf 109962706092076) (lf 1155205) (lf 1155205)) (node (lf 4228259887) (lf 954875277229064268) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 882780299124572168) (lf 66526963769417) (lf 66526963769417)) (lf 3342661)) (node (node (lf 1695919) (lf 8265096207105371308084) (lf 1695919) (lf 1695919)) (node (lf 136352328261812) (lf 868442) (lf 136352328261812) (lf 136352328261812)) (node (lf 1099004218327990436) (lf 882787995705966614) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1105974)) (node (node (lf 10805813403) (lf 116556688949302) (lf 10805813403) (lf 10805813403)) (node (lf 125908377215173) (lf 1080990362862747750) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080995317645164718) (lf 855785095410728998) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 131948912394251)) (node (node (lf 125906229436579) (lf 1116998268757950528) (lf 125906229436579) (lf 125906229436579)) (node (lf 113263322349706) (lf 134701315129382) (lf 113263322349706) (lf 113263322349706)) (node (lf 69826908110942) (lf 999906875724660804) (lf 69826908110942) (lf 69826908110942)) (lf 1080987063388209176))) (node (node (node (lf 79791760533807327459983364) (lf 131952938975276) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 1080976068271882316) (lf 16040452263) (lf 16040452263)) (node (lf 51683154083914) (lf 7231799293808627335180) (lf 51683154083914) (lf 51683154083914)) (lf 3318163)) (node (node (lf 10805715081) (lf 1080962874132348980) (lf 10805715081) (lf 10805715081)) (node (lf 35738356162593) (lf 136354877866086) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846534) (lf 747685504442744864) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1035937874518523976)) (node (node (lf 10805829787) (lf 1026943867054456886) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 1103489669972656136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507124990128) (lf 1071947978162110502) (lf 132507124990128) (lf 132507124990128)) (lf 105557411676184)) (node (node (lf 1035923583015338118) (lf 112163608428616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129756131000460) (lf 134703329247300) (lf 129756131000460) (lf 129756131000460)) (node (lf 3293449) (lf 8191327257303536304202) (lf 3293449) (lf 3293449)) (lf 810733703289798684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470015004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 136352864600136) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192781) (lf 16442523728) (lf 62128917192781) (lf 62128917192781)) (lf 3293467)) (node (node (lf 81000834017453136398098442) (lf 98962086740020) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174817457) (lf 126458065109076) (lf 16174817457) (lf 16174817457)) (node (lf 53332622901280) (lf 828759097855049740) (lf 53332622901280) (lf 53332622901280)) (lf 1026915282369413164)) (node (node (lf 116560313417874) (lf 1008911876090232886) (lf 116560313417874) (lf 116560313417874)) (node (lf 14161584323) (lf 131948912394330) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 7969885240535582031904) (lf 61030076604459) (lf 61030076604459)) (lf 15301959780)) (node (node (lf 106113677893777) (lf 9150485886046581620800) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852101) (lf 1103472078725873686) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040053) (lf 909831590682116158) (lf 2040053) (lf 2040053)) (lf 1080973869248479256))) (node (node (node (lf 7158066364012550996100) (lf 900814488306368556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 1026930674659786824) (lf 130303739125901) (lf 130303739125901)) (node (lf 5906276420) (lf 720650714149552136) (lf 5906276420) (lf 5906276420)) (lf 3309867)) (node (node (lf 1187975) (lf 8855337974269622157364) (lf 1187975) (lf 1187975)) (node (lf 434212) (lf 8855473099850629562452) (lf 434212) (lf 434212)) (node (lf 15369789603) (lf 999876090070286348) (lf 15369789603) (lf 15369789603)) (lf 98965375369268)) (node (node (lf 1269787) (lf 1035940071326974006) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1035953265735155812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574823) (lf 7453277329477995986980) (lf 69826572574823) (lf 69826572574823)) (lf 9060728922)) (node (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 118760746303624) (lf 1103475378200330276) (lf 118760746303624) (lf 118760746303624)) (node (lf 8121139304) (lf 130854232637520) (lf 8121139304) (lf 8121139304)) (lf 15033171992))) (node (node (node (lf 1613957) (lf 900814491930394668) (lf 1613957) (lf 1613957)) (node (lf 7449468971) (lf 8855392030659290234956) (lf 7449468971) (lf 7449468971)) (node (lf 12691792317210304249880) (lf 891787498379329544) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3260743)) (node (node (lf 2214731789) (lf 954862085505450036) (lf 2214731789) (lf 2214731789)) (node (lf 12752142506) (lf 125359358771296) (lf 12752142506) (lf 12752142506)) (node (lf 61029942616163) (lf 1071939182069088278) (lf 61029942616163) (lf 61029942616163)) (lf 12886007872)) (node (node (lf 87971467575436) (lf 15435874358) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907840311429) (lf 136347898544234) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974385) (lf 101166210482214) (lf 1974385) (lf 1974385)) (lf 85765531074584)) (node (node (lf 15369412773) (lf 1008911876761583680) (lf 15369412773) (lf 15369412773)) (node (lf 42336231399437) (lf 1103512761730449446) (lf 42336231399437) (lf 42336231399437)) (node (lf 3162371) (lf 1071964470836527172) (lf 3162371) (lf 3162371)) (lf 1080989262411497496))) (node (node (node (lf 13490069641) (lf 94565114265644) (lf 13490069641) (lf 13490069641)) (node (lf 62125695672337) (lf 9150593979034708475980) (lf 62125695672337) (lf 62125695672337)) (node (lf 1826911) (lf 7305631306099873546252) (lf 1826911) (lf 1826911)) (lf 3309929)) (node (node (lf 1812127763) (lf 8486511179185817124916) (lf 1812127763) (lf 1812127763)) (node (lf 4362469408) (lf 1032298) (lf 4362469408) (lf 4362469408)) (node (lf 1108016365720617126) (lf 7305703374689027883040) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1008918475777507404)) (node (node (lf 10671579287) (lf 123153758814262) (lf 10671579287) (lf 10671579287)) (node (lf 127007486173379) (lf 1103500665089097736) (lf 127007486173379) (lf 127007486173379)) (node (lf 974931) (lf 8781505956480817807402) (lf 974931) (lf 974931)) (lf 125351036895256)) (node (node (lf 12416589991) (lf 9150503904843137646664) (lf 12416589991) (lf 12416589991)) (node (lf 6376005711) (lf 134704671424600) (lf 6376005711) (lf 6376005711)) (node (lf 3244301) (lf 999917870841004112) (lf 3244301) (lf 3244301)) (lf 1026906483658768412)))) (node (node (node (node (lf 1335429) (lf 1008892086894460956) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 109958277054536) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 134706147213416) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3277089)) (node (node (lf 112711552835717) (lf 7822284277342989189172) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 14228111444) (lf 1466419) (lf 1466419)) (node (lf 15101313240) (lf 909828289194442764) (lf 15101313240) (lf 15101313240)) (lf 1116987274648551468)) (node (node (lf 84022336846697872777953286) (lf 918844280247222326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235342531) (lf 131949851967578) (lf 15235342531) (lf 15235342531)) (node (lf 58830449360938) (lf 999887084515360800) (lf 58830449360938) (lf 58830449360938)) (lf 868363)) (node (node (lf 864779649745649808) (lf 8265060184905422045248) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166948361) (lf 134700241387542) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 891820490707484740) (lf 2023543) (lf 2023543)) (lf 1008918473160097816))) (node (node (node (lf 4630585349) (lf 1035922479140749356) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 1035937873914544200) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070630109380) (lf 882806691161735176) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260721)) (node (node (lf 1302667) (lf 918833286070501428) (lf 1302667) (lf 1302667)) (node (lf 1098979476296319140) (lf 1117009263874359380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 57731139018789) (lf 855785094336987158) (lf 57731139018789) (lf 57731139018789)) (lf 1035926879402246196)) (node (node (lf 10537361555) (lf 14227767350) (lf 10537361555) (lf 10537361555)) (node (lf 117111478853827) (lf 1117018059967381604) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826438324303) (lf 7305793448880598712356) (lf 69826438324303) (lf 69826438324303)) (lf 123154362876000)) (node (node (lf 55528894341157) (lf 131954281152576) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 134701180911652) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905708437720) (lf 104460584615998) (lf 136905708437720) (lf 136905708437720)) (lf 16643981336))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 123158993305676) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930377) (lf 909801898499457032) (lf 136904298930377) (lf 136904298930377)) (lf 3342667)) (node (node (lf 3288473609) (lf 126455917625396) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 882790194729222170) (lf 61029808136231) (lf 61029808136231)) (lf 1026926274868150283)) (node (node (lf 4228128799) (lf 1032246) (lf 4228128799) (lf 4228128799)) (node (lf 8412634141899923931268) (lf 1103466580228128776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454063665) (lf 1071957877524906022) (lf 62129454063665) (lf 62129454063665)) (lf 1035913683047514136)) (node (node (lf 125906229436549) (lf 9150611986836148224064) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336164282380) (lf 134702523875376) (lf 42336164282380) (lf 42336164282380)) (node (lf 3293443) (lf 108858631127110) (lf 3293443) (lf 3293443)) (lf 126452293746712))) (node (node (node (lf 221195) (lf 1008900881645305900) (lf 221195) (lf 221195)) (node (lf 11216124835161333678096) (lf 1035940071595622476) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15034212558) (lf 828752500785184780) (lf 15034212558) (lf 15034212558)) (lf 3252619)) (node (node (lf 1728659) (lf 1008905281033994292) (lf 1728659) (lf 1728659)) (node (lf 106115288670369) (lf 1026943867054456922) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498697) (lf 855785095008075808) (lf 57731273498697) (lf 57731273498697)) (lf 1080976068271767563)) (node (node (lf 14966579351) (lf 126450951569462) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177416278150) (lf 1103464381473275916) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 679987) (lf 909820590197129258) (lf 679987) (lf 679987)) (lf 918839882200645656)) (node (node (lf 11879620745) (lf 8265096218100487585864) (lf 11879620745) (lf 11879620745)) (node (lf 7449731147) (lf 134702925938750) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 1071978764487606352) (lf 3162383) (lf 3162383)) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p22824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106a72ac34b0a4e39542654edf8bd601ca75fc31306c13aee04885fb04253ae60a185e486333ae4038431786320c5c2ca4eb782ce02ca11ec23d0b913abe06c8041044639e274bc4271d230cac2184e7b9d2e0daa73cc07d1d21390602f8e7a8bb301842ec4e2782ba39e2341c0e11d7d183e1fb860e878b020c1e2468181ce389a33fc15d1d5d047e0ae811e8cfb0fd475b467b80fa3aea33cc3a51c8117162cb85c480e3016c038406d80b601b2037c05b00dd04e603f813883cb017c0f2409580fa0252109c081042504ee03f813a86d701841b5409180fa02421e1c08307850da6030836886df01841b7436d80c20db2090c05d02410f0604183c0812701f4049409780fa025a33bc41707b519d633f867481671a0405945d78d02175a323c6470cf119b6323866c8cd3191c334464f8c8e193a337c66f0cf9192e33786768c3f19ec30f45db8d06176a312c6830c95178e3418624802f178c00b45db8bb6005a2ebc5d7002d3b762d685be9caf022472b42678112099a2e1c5970b85029e04280a6899b166426643c981160f221e6c08b079907be03381ee8433022410c437b80d20dea03cc06300f1029604280a481470214051412780ca049a265c5990995134e2cc84d2899f166426744d18b32134221fc59b087d0afe2ce82be8207021c0814141810e05021bec06906f90dfe034837e9db716b472e4e3b8b3a38ea71bc31b1c6d38b60268e2c9c1f019c70746358a4e1722094c0f900ca04a2319c52b0481079e02f863503ce18ca13dc24f01c60bbc13d412b80ca05c40954ed98a560f9a661c175093a06821c0c0690701197e0ba84888c6335541618cc28c5b191c32f462780fa036411180410121079e33f86830c4e18b431d81c503ce13ec13e45df802e177c3184ed780660d8a76ac17101a13b4e01a83629d07103c7414ed184d61552767c05f03cd3b3614380d09d97157420e4ec98ca2179a19ec33d07693b1e329865d8d061972762c08904be03421e5c08b07953b0e07981a0879f022c1e74ec180ce09840684ebf8736106a741c26f1d053af620884889d7700ec04a4eb98bd618d275ac3f300b60c3c75a4eb780b63ad61c7836a9d67198420e42e58b9a0b92758c43d08c13abe02d812d02410f1628b83c49d4b124475245ff8bd61992059c5ff016539ee73d81e69d5b17ac31e4eab81ba01ce02d8072823f04b406e824d023d3a0e27585548c1f1244210411f80b6047c337863103ca00440038e82823f016c2f7860f023d191633d86448c03005c05986010bb518de33786369d5303e40bf4ea784ca15520bfc06502fe049a326c67f0c99196e323865a8c5318a40594e8581663a1409c4e258166389420d4ea581661084712ce250bfd3a8e1a081de9d4317ac2fb4a7b96120efc53d42118102084274fc6690c8e17f22fdc6370cde17ea2f0c5e10cd1177e33785de8c0b18140594e9d85c20bc274dc19b060939de0758e768bcb03a42f2412580ca05f40924e998cfe18b2745c61d0bd719fc2f5412380ba02cc74581229d1b18cc746827c9c7f012471f45f58d0617d231cc63904f93a260cd83068c5317fc34085f28c0f0364111827c8bcb021402380a28bc302cc2f286068bb318a431885d90bc2179c32c8e888c07180c0594e899d1201c232ac67f0ca93a5e318866f0cb13a560be8e9380ca04aa08fc06d000a047a748c09104f63a3e2fa8e8d8d0618ea305c67f0c153a2e305867f0c0519062f086409d1300241b54e77810a055473b46098d02182273cc05d007a0374096806d016639e42f346158cf61852740ce810c513a1e34086288c271a0c30946518d021942742c6130c031a0c30045dd8166180c2ee860b02413a0e08f806d0c123a0634085e69c6b022c71a4e7f8bc218c273ec4ad0a3139ee31880b30bc2181231cc0b30c7239e634085fe9cef013c0514e758b421742739c5a70ba139c60eb8e4a9cdf10342444e6d8b4216da735c59b069210fa2e0c597059a17022dfc59708ba16fa734c5a10ba5399e13982f09ccb165c2e04e638b52174a730c18b05e5397e0c482f29cbb165c2df4e5b8336129a72cc2d905b60aac10c428985360a240684e57836e09ac10c4e558b0a1722133c2670431394e293835507cd0b162d482e10589394600e803306b906ce0d981b105b9393e16c82dd011206c413482189c4f0fd42af8e26878f0c6c1e34e4d8116101c18d83ce9c97167416382be98b3392c630838d18b1392e7208c650722315a724c007000209340f38e4784fa18a434086389c8b02e405e84809c8702f406681a09c830e8c1c58c5a86f301a41bc4e3f80c603bc03c4e3d8012001400083f507160da409086570c1b19ec3064e3b854a0afa71cc0c3019200da71bc069080e0de271ac409079d38ce20880d09c6303fc2164e2f82ea1202713c00900020e341b48e270839170e2d685c29c5b03bc03183b100f1069e07c81148347069c05c81a28b8b117c2e24e2b8b2e1712714c41b1c4f1944712c6810cc10f1e0458407078d120e2ce81d709a511fe24180cd08fd077e0ef81cf006d388e2d284530b7138861df846e9c3f0efc28e4e1d8a56172270dc3bf08e9040e08181409c332b742228a9a9c2f16942dc4e15885210ac01b4e138b7215e41584e1184ea159a707c1b504ce07ba706c2750449382e20a841914ed) (q (ReplayFast.packedGroup 6 0x33c2a6460180fe03dc0b18600a047168c2db502185421602776c4df1dd9407e2138430991301f40418c88a02717cc049500f82d604826e1c27505ed315e6e1839b0742377a2f0c3a1180101b60ae80dd00d900962f0802500d2018c8078c4b18ae0e6462d500f80c6403c7458c54a01f0e1c1c2900ea0230e6462b4e8b871a4042680c2c3023d01b60968e8b00d9178680983a107361784680501d84460252809c5e1004a01a46e1d0131b8540562908fde8bc30e541c783891ba2009680a83830049107e2f0841ea03714dc80bc2e11ce540560348063202e19e480d901518ad406e1c8839318c9405e80d90172029406e034806318b231a280cc393202f0e541c78df8a02b01a432b4de38a4a1722012c43d004a10f46f14c2798ba0f5c6135013874e37126f1c02900320d84293835c9bbb15e415946578cae0e941d38de28caf37741d48dde8017195c32a860d0c06002c0905011870e313a807c06318c9390625984cc831b06347204025804a00647d98118a01b0e246e84d0180d2377a27bc4f70b1213ca660ccc1025a34027ffc5a10b9d1d2e0d48ffe8d930c3c1e0469f8d3e1b240df874a9e4700540038f22a0170a8466750098a42132a803c183092d3c9e79380929d5b14a42e44de980d2018c1db4de79d5a09f26b6c625066931162d385370b9d30a6622812f1851358e6f38d6b1ac613646b64de7a00e379c26d8de8a00f137426f8e08a00b0b84731500380d2019c25984f4a00317b432b838f06d200240374fff849a39022ecc5d91d9d3ff62c7859303713fee0d48eed84b63b3a31bc41b1dda199230bc04701d201e22fdc0cd017a0692108c3150791004610f82110272001400885fa8423185c30a86370bf20844003809085cb097417245fb849617ea7fcc0eb02a2028a7fbc05706be0d8c7fac43d076d3fce130822f036a08627f8c5a512b51d963b2808f0ead1dde3bc84fd0eed0536047814c8b6b168c2da4fef88ba39aa7f6c32f1fd712b42604fe9865a142c2604fe79fb215ec28c4fe58b4216d27f1c1571fc3013c0534fdf8966132a7eec4ff1fb712ac2604fd988f211ba7ebc531096214627eac52b0142090a7e9c34106a600da76bc01d1dad3f4617082f2848b0214044852903b609127e7c34b07d13f3622785b8999f16ac258858098e7088c6454c6f999e31cc1e98c6e999f0f541eb8cce9f9716b47324fc98a4217227e3c2970ae53f162918fba9f87116421f4fc18b4a16da7dfc08501120a4c7da460585420aca2a2c5450cde18127dec02b0036044a7ddc08b010a0faa261c4ad09853d562228f549f73109c22384329f6f021404381569f6b14941214f2587f63c927d9c59d0b913ec623c84709d4300ec0378ea10cf53ebe2228e169f5b109c2194fab80a6029a7d4c53b1ce53e9e2ca81b705b93e9602f81a90bad3e8e04183fd01653e86076822f014d3e7e0b980d09f3b03cc7cdc17501a13e66207837e9f2f012c03c4a3b8a16141c51d4a338a02141427e8a329f2b12b42624f9384ea0bc278fcf1f06d13e4610e82109bd7157428b8dea9f1f00ec1ea80928bf7087c2fd4f8d80aa04622fdc0910bf608427c5c6150bf2024a7c2c0411f093e2675080908bbb01742ee4213849606ac10e82129f0f100c26c836a9f0b0f5411180951f073a3c13e4f818aba09fa7bfc1770202049a1bdc40706f53df628d8f7b85be083c16b423b847603b40534f798956130a7bbc28b060d3dd61668e2a823b074415f4117823a007408b4f738a6617427b8c26905d53dbe16683011cca0b7c2cf85d09edb10442a9437b86360dea1b2c5210ae50d6e1ad802106c93dae15082b09ed30a9416e4f67852e15b27a3c5a11e8d3d96220849e9ec714cc28e4f618b0e17227afc19b06053d7614f82b29eb712dc01b447388f211ca7acc5a10b713d5e14b83069eab10cc7a9c5770b713d460c5849a9e9f12dc25a80369e9b020c040851c9e97128c7a4c199032a03427a3c4410b713d1613a82269e87075c15f4f41852615ba79fc1b104313cf61638e3a9e77020c0408f329e73167c2dc4f3785160c0279ac41707b905260c481489e6712b428f4f31884e11d273fc05f0cb2195473f8603001a3b3a797c08307fe02ca796c31307560de2795c05301493ca61e583cf062a0fba793c5f50ca53c9618783951e470dac76480709e4300fc06f83a100e13c7e764806e9d1b32d426f8cac8a87156426c85429bd708740d58e8c9bb705cc0d24dd9807a01c2273c4e707ee10046ec44e79bd60fd46ed44e1806603f407f838109c2139c2ca4f1d8b36172218fc26305390c7618f831d0b293a1604082551d09365e7408ece8c6318c46cb4f1b875e01e278cc3f701653c5e01d839b07b201bc78acea101253b560328ed49e27032c0cf4f118a461722787c2e901a138ce0c08e329e1b0c2c1b44f0b9d9e00541b54f0988223bca783c40d070138ce1388e329e0b10341bf4f0380e617fc20d4e8b9d16063a780c40d06f13aee01d80d51d753bfe1ec80929dfb13746594efb8bce18247724ef986260de277bc03506bd3bd62cb85c89c8f093426d855b1c8e3b3a759c0b31d653bce13885529de300c40f04eef86260e02776c5eb00e13bae207831306f53ba62ce8597059d3b9e185836a9dcb058c07b81209dc70d241f34e8d84963a341094ee18cc2) (ReplayFast.packedGroup 6 0x409e06682ea8ec306243b050238042044a80ec0fb02251bce01286f2a003111456b4ffb96361f0c2d0844d0b71032601480c89fdb09cc17b4fe79e662d1a7f0cf3316193f7609b8f309f5715fc1584f8192163a2c47e4f798b520b842e84f3b8066008408c4e758b4211242dc40c981920f3a28ec51d0a3d32561918c94994b06dc65248cd919a39d44694f21888a112451345b58a0216d278bc2e1130d32263a68c889dff0d2c7ef4efd864e132a64ac3150995322677a8723041e0eec64a8af315ea32242838e6d15ed32266448b409d1b102c2a84e759cea235a745c8f10c5e243a742c5070b7539fe1a58c749cf304dc16c44ab895613ec2604c3b851630ea73ac8d50c5e233a6cbc4611c5535fe105822d041135f62d684ee9af70ed42304ab78a6614ec55b4d7988f22a4239cc4470e7133d62138fd88e9f1d3c46d4cdb881628f614785708cf328f433c4cb584d23d2a659c0cb034932c62998ffe995f06c42684cad96aa10645224ca988be127a652c1b1099932662998e7499132bd45728c8915e532567998ae71ec62baa648c5371ce5323e0b780d0991b0d5c1f74c8b83760ada644c5071cd931e62be82b298eb074c2694c3b83a6091a610c1870f0528ee2848fec8e9f110c456474d8b3217223a4c0fb02351d1e2218445142d1ce6221878e8e470a3c2b9471f851a091a38dc4330e0715fc15946f984d61542376cfe51c2e226231bc0e10c6d004612780108d63059474246a181b239e234ec4fd20451a6607090008d270cb47ee468f81ce3e022a1c4030a85138620784e08cf7010480e4645872a3a2a317c5331fcd183e27e8a3a8bb3036c77f44f38a4615ca1e2c0db1e2d0b96072860e84770ffc1e2422787e6409a092c17b024902be0bd8140815b13ec7bc407b81aa19ea025c2a505ad00660bd8102801b089c35886f907a21c7c006869d0a521c8a006c01900fe01f4041823b18ea0204647800d19621ac4292852104ce322402580cf043206c41698c81194a02b403d8cb4815b020c03e8547081e32cc38d84dd195901ee2e6874d037e1a82025c01904760034025807d00320204041823b191e1494133852100fe31d435880bb043206c41698c81053213ca025c08300fa32c403e8083195e012c65685250102323c358807b190202ae0d880a9843209ac12f857080f701a403e80810106323c2928267191201fc63a80ab00f632d4659857109b63b147fd817702f218bc6388ca50c8a0b0c172404b80fa02040418c8f0a4a099c64485210d6202a400780af015602b41b385d9190206c410c81e104d6012c7468c251cfe19f22ecc3671912020c03e85d9184a018c03d8e8d09ee1c6a03dc5210a4a01fc03e808318ea0204647807b0ad209ac16980d102de1a3a2ecc0a9015e02b4041807d071e3bf42ec423b8d62089c38f86f907a21c0c34e86b1044e1c0c00c86f907a201f404086930d32102c2038c8d00fa020464a8c91047602a4007800300fa02041c780710bce19447c38c928d331ac437c83d107951a4e1e580cf043200d41e6423b9842322c028c2030ae100663588227001a1c7c37c83d104761d2434e801901d6128c076871f0e92020c040852100a235f46bd8cf509223cec39c40518176099c10c81b100a114762bd847484771ac411386f907a2006405e83ca80331be41e887031fc1003611386b100fa0204006874f0d32148481f8746801b1ac4113807d010240f4821800d003206ec1148692803301fc041808119b605ec03e8c8f0a421be43a483d100f634cc28e80ed047635fc6bd8fab0032011c6bc8c3b073612fc37683b5050e1034068451d8102020c2b8852f0a39003682186b1044e40f43a48267001a02ec10c81b105320146290807f010601f40288c7519020b4c279c68f01de081a028c0e9040d003635882270e92099c821903d0a420034056808300fa014464484f3193231e40d881e1043232cc025805904d630946548cb51e42136c6cb44f380fe01f40418c7502f6099c644856904be32cc65a821909b6009c0db871b1d8a10342794c7980fa020c03f8c7502f601ec10380630ae21b7e208826b01a11a3e041807d194a326463c830505de1b7c347405184ce1be41e880a7003e011c0288219208b097c10350438d621be41e8904188120f2a81ec6f90e920f4434ec69d0a5a020c03e808104520f7c28f81bb064e12a4267503b881a3cb23a4c5290a4a1c8e79d87488d271a4c381c5250e451a663a785250d31089e35882270e3d1b7e0df86de8dff116424f46fd8336128a113c6f9044e020c0408f3b1ec61a84294874c844f020c040851d010601f404082270aba0f7237cc08301021be429085270dfa1bfc7b187028df340ec37c85230e921d1c04180811ec61d3281dd041207a14ac81d5041810201f481fc1bf045140f679d8698a0773cec37e50398b5a170281bc45d087e162c72e50358b2213d2819c2a505b140c6205826b0a9d176679185d8a05f0cc47ca502d8a12140c2868b3aa0330e3c62b4c5998b228fc2988a4498b314dc2998a38947b195c62c46798cae319433c8c688caf406432b4a3389f614242838a3c945f28d45198a2ea05706a412c81e4862f165418b9029897600da813c30d07a60f02133c1b504cd40960228399097e0cda092c4090909040608081248a9b06bc0f7454b8a96))) (q (ReplayFast.packedGroup 6 0x90c0a982da845b2cac1e5840b098a1a741e68033019a033c51e83bb2142083c1168f331fc23f9c53e8b271a7e11e463c422d96560f2c20584c50d3a03341e68033019e4284292831506461344116856e898b2cac51e81e315060f3418a80350192008481f8c950796102c72683bb15d213142bfd07d08cd131658984c50afe41d47b2c1bf05692a0e5958a3d079a00cc1e580cd0282325401a8323081639341dd8f65210a2c4c54184c520ea41fc4128823214711e457f509f92d6273c1708b20931f11e4802457f8afe0a847ec898e96272c4c8368b20a10b2d1c8368b3aa10303b40514fed88f22b7a51ecb2b0796102c84e8b2b0796102c51e8feca09714942654fed9a622cac1e68021006600d41e580cf0192078c10c8fed207e11047fdcf5911cd3fb606680cf21413d967b28f409fd3022c0868037062a054c1f74f4185ba0b6413482189bbb1bf40894d7b8b1a0b62698cb2b1a61350e2d18af09a7f4284107851e9a630f3418a832103c6336e21f84410cdd31e62bd8e209657078c557c59b1e2127fe1f785e50769218e25b81cb099919be6ee85b8839b12dc0e684cc8cb338dc27b44c5966a41b459541e38cb231e42918ef503c510d64ff886283c710d40f18aaf0cde234c55f8ac110c606fc72685a1056215f484084c48cdf19bc63cc3cd18f232562908c9498f310d40f18fd510c6421446949ff837e3dac4a441e383c6148c63c41e393fe078a644c2cd052e0812641cab3215221a25a0c5210ad5078e1e580cf03c603341e682eb0816393418a8035086a336c10c82d70b1a2d0425181831fda26a25a0ce651cba01446bd4ab996820862468c8d720da23420f1c1e3211a078c4ffc3cb081642724c8c3d919051a762928f4083c7196421a89ff03c626cc4d8869d1c9a0eec1e583cd08160c5483089ad133212b42b884f71fd207e41da899083c727fc21a81e30d3a2b1c72683bb07960f3406780cd08160c8c7998e7d041e14ec7fd8ab890730bac16b41e3886a32244ff81e30d3b148c83541e3895a39341dd83cb079a102c18a869d20da078c52988391fd2280234ec1e30d3a2aea4ffc9ff086a2acc84f8ab093ff10d46988a9d15420eec7268d3f095a147c73e820f0a5e350c5568f591cda11044ff8e678ae213dc0fc83b69a872a7c23c84731cd204dc6a0c2df05b52a865508aa71eb2114c3d44d3f8d3a2a5a698c4351529078e2b58e6709ee14940df81e310d1322621a88ca8cdf149464446598a42428a2a1c5231de9131e198901e84af06fc6a18d3f1a8234c4263838d04ae3e1c2a1866f0cb110d621a85231e760f32349c8bf11d61a4c4575001927a402c5424ffb85d60b5c7b2c58d09dd10d677a8434995f0cc419789f492132c2c5368b0f0d26287a21ac435121232bc2138f649ff311042194caf9ff62c62484c4352096428c4844b41896e32ba484c3bb12122d0467a8ada96832c648298b0092132d04484888d16ae42c45974f2990ae2224349885c886b3bd421a4cb5920223244818693117110d6825843509464174064808b079e3ca401080eb0b923fe4051858705ba32d416c4fdd80b20d8221ad0a308692c3683688f695ff14ec2d385ce921f0cac2e5c443203d10d682583bb121e3f7457f8427086a2c342568e7d1e66083c2378f310b9604dc8528580886b10d48008f5895ff0eec57f887b161a06fc7b5896a95ff10d48298afe9fbb42cc7ee8cf511f93f7621385a119ea23d4256851f0b02083c14f8fdca16723a482988f0921f243c8598b47112206fc7b5898ea16710d457550b1888a3ebe0df8e12921f3ebc48750af85d63962825cc891fab336c1e54c89a09632241478fd49ecb3d9421950ad968241c444650ab826e0b6a831c21905ad31e683183bb0ad614bc63c8518961b2c9c67a8b0ca15306fc26150a78b0616142774fdd9fba0b72852c29f05b9418e1dd9063214942860a090a0a14b2374851cc9520ba0f3a850c2eb05b5427e2d0906ea13b0a5c2b8509b83763daa420d0710c0a210284cc52f0ae13d6e26984cd06ae3d6a733c2b10afa0a7c28f8519041e14bc16b857105be399a7e6c5a11f99425e14b830093ff2aa428589fea12b19d43014fed9fda15c2753c56b1d4e15ca849c5911c9d42462248a0ca11f0b7c2e9508d852e13ca7d7c8991f5e23fa14cc2990ae1422e09b8146886b0adc159857f0af210d425f85b6a11318144b7508784d60b5a766c2991d9942164a49069155d420e22f8e5ca1030c9c2dc88391cda0e7450148398b4216e422083b283c7078c41c82a1058941fe04781bf1cfa08ac29782730ae141f62b884f703f20ed283dc4411db541e62c685c0a0ef0cc479983df044240ba83ac89120da221a541ca8f20da2a0a839ce4109ee07c42b85071837e0ada837cf650b7141b6258853b0a3141ae1dd9063a0c639f2834c1bf1ed508a60478228a0cf023c1ef5065856615fc21a50638a5e15aa830c53b1cf9417e220871aa0bb102c2b5505b85be0bc282cc1bb0561415e5a382e112f5415620983daa0a711147ac504ba09603341e780330042046a828cad3209f385c4a848979c2e225a825cc8920963d8416e504ba0960502826c4791cd1412e0198cdb079d0a4e1498572a09302f41e75047831206143e4504380f2081a81fc08b1c2a10fc18a903d820e00da610cc211005) (q (ReplayFast.packedGroup 6 0xf3464c85b50b2610fc23386cb0d6a238c28085910b1a164c46f8d7d0d66242235ac6ed079916d6092822d0e06043c36185b5087e119c35f82df0d691afe086810705b2021c0a78b410d7d1b0e092810f045a1c0c1e68c99021a041c5788d311a8a164c2c68591055610fc23386cb006e377448285011afa1b0a482c8c511de2414212890c9bbb0f3464c86ec9afb0dcc27a84ef064a07b47464d45824a1c0c087822d079a3264578810d020e16d421f84671a8a2d0625b84b509662d0471c838100c60ed26a2c5991e7216526a0c37309ed34fe06382189a633d6447f4c998d56236a35ac3cd11c2238c64c88e68b6b164c2c7858b024a08b4087870311b61ad435584cf1c9e021c2da46bf899e0c0c0fe83048d57114c3b445b591c616d435590030d7d325647488c11c3623e2365c06300d20ed2355c1cb0d551b0e7ac89028d6b242c48388f1118e0efc74546ab83b238521e6c90711e2231c1df8f80845b11fc0928521202a08b426584d30b2212dc25a8e4f079a041c086810f010e00dc71c80c70d6a1b2c35586c30d721afc2aa84790a760efc6fa422d992a043c1164cb585b20b6c0448908988b021c04482da9653114c227878e96270acc150895c95e302d405f81a51f6d2a1e484803714cb04fc7a04a418f6e1154506490985560ab401b472f84be0862396c60512a51c0e2938b130a4e24222bac5330b52173a212c3bf08e90f6e2cc82ab096e1652092c125165215d42128ad5069e0d541938af70e0632241ed835514d11c0e5478a4b077e4152212c57514822b54381810d15ee110421f858f084a29a4396872f1c36385409b81b3099d1c0e5328af70e0629a41df8afd15f63f5c81c8af08e0729a4381849b082e2bea532cc8915f929062ba85271dea2bf2381c9c30d3b062c3e043db877e19dc1ed8413149115d6337831788a61f02092c12516521a74381874d0aea0c5c1a78a0b08a21ed218bca41069e0c5c1acc4170826288218bca4106b20d1c193859907c2126c046818302ae021c09f843b087a2b442998dfb0a962b4c2d69003062d29061aa8a5c8aeb11e423a83bf0aea0d54532471188a23d42381c12516521d34567834f064e11e43888a4107c21264046818302ae04dc38184709483105c2098a408e230d54531469d824a0d3c1aa8b290d3a1c447ac844f141527d6258853b1efa39ca388c475077e3d6422789ee8d3b168434e412593ea32d4594874d024a2b44567853315a6297443584170aca09cc13a8f6f13690496092852707da021404e84cb0e222d024faccb5165204943a684791ca627d423a83bf14ca15d629985cf0baa15d453fc57705be146c238820f215527d65798479188a34c420c841713ea2a1c76e8a7e9a6311e43818471026e1254220843f0b260acc16c8579211d32d65948cb51eb2114c3da4cdb832e0c1265ac4791cd20b7c66d87030b2639e42384c958a422c4a594cb2915c132262908ef496532ca45644c798b1610e472e4b41896e12d481e4b2998f20d5456d874d16522d0263ccadb0e9a049463c8add1653297c28cc533077e387c5948519041e0b7c2bd82db026e386a63cc52716270fb40a989918996424c2694977877e3d8c10782d705be2ca23a6c5210e9925867bc8960890b13d427882b5881e0de2092c08b056a1024092848512eb032c0c08e58856b0abc15a44a99ef225021e5c5271dfd0ad6116899107960ad4191c60512bd0ad61dd906d08ea25d429983230a320f34254857d062a2c4c15a497592d22c44150832309660ac41e681bb062a133a23ac47908e63f6409b857b0aee147c2e9820f1a810f2e1168991079618144bb43cb877618144ba847512c10c8e19183ca88eb14cc7b18b290a32083c16f857b05b604dc23a4b418c0a25d2595c52706aa3f7a594c5330a3215d42e84b27889e14347f24b238a1a159a31ac5990c692c4e0dd84ce87bb105c04783dc961709d42b24b09888a3eb256cc4b3099d2ad65518a8315690c5e01b82ab062d0ade11182b6950711e4622499195b62b3c57b83bb0e063f624b9c877161641a44b3490989960c8e29380c90b2212dc1918f41079e03ec0668fe9028121d60a78140898b013c05143cb86aa095e29384ca845b022c0f1859b098a095c11688e084af2cac7ea8b2b079a008401a83cb081608b40f18c9503c234c484e83cb079a0c841918875006a033c10c80bd0042029c18a830908160334726808b0776095c6be82eb087e396422e8137215a11cc48442579632222c59f8a8716ae06fc12b84791322351243fc4790ba521d643f8b2520d225ca34ec5b9089e284a2b7c5550ae108b60f1822d0ade1a4e22d849e8adf078c1168aaf07960f340108321062a10fc22e803508162d0482e852503c2033c1918e4d1afa07bc64483cb019e0f3401a8219019a022c1dd82eb1cb20b5c09b829f0ade21d434e8cb508e61a4a43aca8315b2418415a8473037e21d256cd06115b12a0e7b28f288adf15bc575906d08e62c2251ec47915951a7658688fe8aff06fc7ca456f965241b4591422d83c6166c045822d098b128c55783cb079a033c066803300423774089814f0b921494857422d947a239451e8b2b079a0c541918021006a0f2c20580c91c9a078c1dd84c5045a1a7481f904b0ade083c2bf8f330a3e12c459d456f8a4a0a3c06680cf05d6) (ReplayFast.packedGroup 6 0x37fc4878a44831b0d5c09282af1542063439682e308e635f42e082cd1eea16347278f4105ba133c0da83b1041111ce31a81370a322a441df84730a7d146609b856085c7049431a82e31542322428c4565859a3d5a28cc137024a0abc550818d0c6a0d5c396856109ae159c28c85651281159e81c90748ac33bfc56a85c10b1a16b44fa8acc86af04941578aa1031a1cb431a83571512295449c8a6d0b5211f623c85d305be37fc09b8d7b0b550d5e31a8357207211f42b09075126215966bc85748ac311f42b0853314ba11e42d5859f0b9d158649e8a73150a0a84213898886af18d48258521010e04dc09f83571fbe39042a085ad00b20d048018d43006d150629085ad202a39042a08e6486af15841ab8a7320f229aa1abc42706ae40022b0ca5b06ae293a26bcac5084a2a9223eca8d14de428c540447b8c0a244a171cf5d1e7108b62208fad153106f64fe87a908261c420c6c72d1fc2049426b86c3037a13542d68567031a08b4302896c845b135425985ad031a2bec11683bf0cee0c9c26781bb04ef3dac4af422d8c0a24f20c6c5b1097a08b4381818d0a663d342bd83830da2212448a899d0db616a42ba84170ba211f423d85610aca0b8c13b8f808da33de441e86d1126915ee2998733109226544ce8e1f088610641f084310aca15ec10f851a8e673de441e893504ea0d642b2418d92d221e439989cd054206347b54703954a12a64d58533095108b623a8479077e16ac52b8575126106f636184d70e5a049411681bd20ea1c0c213888d0c0a260a446c989054222324c4cccf111b26347eb893c837b049444689850b4e14ec25885d10a360b7c10782db026e06f24c2cb1112ca27244a4c5331ef1223623a8479077e2bfc4d19005126d1c0e5398b1f162a21f44e884170a622c2a368c41716150d5e23a84791bfe0efc57f8a52845b1b0c26b872d0a4e02741ab8087027a1b441a5822d099632942c88c8d05ae031c17546d1824a02741ab8137010e0324193888d068a04fc09e85270e06164448484cd21361b42381c527013a329416b82eb018e1c0a446c88d1292109c80f8443125e402c51f4949957626cc4348ac51a8a2822446c4791bfe2bfc55b89471ef226b2064c09d0a4e03246fa46c399123f822a0c05909660d7418981f309e914fe5348eff153d06f63618951136a3de429d8acc831b3de480282c51fa206f42a0853f08fa063238ec58d1cc91b0e23a8dff08f20efc4cc90051261135e3968fe1024a135c361860513111b0e2d689490b5618144b345ab884e3fe472e45679fc216b42598527013a132c7dd86c289af263c092871d156a26144f3888d16aa2a245a58b1b131209d420b85ab084e159c2b284d72041261630289848e3b0494293809d06ae04dc043871d19590d5e293899103660d141ab471d8696132c38e8c8c995b2ad482c8dff16aa29145a585031959416658b8b0f1396287c43b8d458a0641624c7c1251a8a04dc57b89491bfe2b3a4a4caa3135e263c4a4507594b62a9c55d8ac51faf0efc7eb506185b241767b880b902e63f8a7b8c2dd1ee20b6282cc2751c22158c20c8c58a0ab14c4827c2750ac52a0e00f8031023126164b38985150625fa656c88d195a279c7088b54a097148483c86caa06f0efc8364d459afa148436584cd053e41621abc0c5018e0bac6a241b38a4e26441ab8fbb03652a1e2138e1b14bd29e653c8eff160d1cf64fa8275150e12cc39e8c8c950f149c1f584cd011a06ec11547038e062a1a7f4c5330b9d2ae620483c884d30b7416c826915713f9e3968fe7088a19ba7f3c605127d3f96107851a9fc32a844728aa111b6049446584451ff5325645d842511ad1aee47c86b911821aec64a8519026e23ec589c5210d96264415582ad1fa52a865508b129f0342542884cf594ce0efc67a8afc95433e045648aa1088a413a535c9f514d52a860928aa09f0318d47c08b090e593f662908e409fab11dc7ff4f819faa3e040928a99077e11d46eec94f1bba385a7eac12514993ec60c582f69f03049430289429d23110c7484f539ea610c2591c27516453dbe221832b086d3ce66be8e4f1e82007c01a835d099d3ca66ff8f31151e0efc5ab4eff884e386a55ccab904323a2e00f803506b939e602682069c3f2654195899c9bef28b45838df70892407a6ffc4271f6137de53c832b145937d62658c8d896e12d454346c3868a1b0a0d9cd7d0a4e132c266834503662a1a361d0030d86133204ec527013a32326eec4530f652ad655e8ab5158135f62c884b71e81351616c82db00460aac5a04975817e25d2011c087004632d26a1c031085a0f6a69fc90905ad34c601381b9042e03423a3cd310e8e2ca454e4d319526424456f4ca5994a2d0669f8a86921b0de427b4905810e02fc06082eb19691c0e0e58f5a8ddb021c0168f408d87072c54341e383c60f9a35ac5a11a85032606483e6845b12d42654125821e08b41aa834f0d863224092847f11b6238c1e686ed0d6a10f46fb46e9804a1ba2376c417083222a2365cf41194a0b72361c10f024a1b0c47281251ff51b0e64c88e48d7f12c4298851a8d67169444a422d821e08b409288db0d6640dc35ac8ad08a21da2359c22d206e08b40928c8911b60f3447188ad083212521e6c3cd11cd16d62998dff079b11e446c422d824a08b4381810d021e)))) (q (q (ReplayFast.packedGroup 6 0x32c05c80cd053a15442b085671056150441a4567879a238c29982751b211586453889b0a8310642da442da15e02ec03c842d05b6099c822442d84da098c1034357845a0a9414f82b311cd0d36578845d069a0abc06581731cb108b67a082dd0a8610b47b8821701720a74133801f1c9e0d5c1168fef208510b67a08035006231e4216453f9f4e3d0228cc2cd0605135e256851a869b0abc0d2811902aa02f4010834d079e0fa224cc3bf1cf9125e1968f95037e212224ac89b108a41a4488447d9252214c83488b488e70cbc80f444f865e22a221bc331086d0d660df902e86af0b2c71d41bd854a0b240de4345865637346e483d519550abe0ab8269809e04620d9c54113f506362398a0c824b111c3c0409d85be083c02540298c6a00a40c685b11fc20a9404e81250366148413486cb0e121bdc39882af0e7d06ce014818d0b623f8415281b316022c1c58183451ce227121a2c53312c106ce0928029031a16c47f082a503662ab459983451ce2276a1a2c881165e09d453c813720b640ca0d9c02915b600a40c685b11fc20a9409281b314a225dc55541b3805204940c685b11fc206cc2d082a50b7211344bb879e8367168470c85b8805318d40c685b11fc202740928029036609a438590530ea106ce152834503662a8c5368b17088a105c1ab8e7113950d5e7a887c2868b2b045448b55088a105c1a28e7113cd0d167a887e083670a9423c905314aa2af420b8e71135e12640c587ae805304940c685b11fc20a9408586ed013a06cc29082690d96009c01481371682012c16f83450e0e11147ac8736868b41343808eff0e1d06ce092818d0b623f8415281b3068a0d5c5538a73088a105c1ac8e7113a10d667a887c686af0a94299905310c2293c20b8b0b1ce226aa1a2caa520a62c7a0d9c125031a16c47f082a502161bb41a28b0914b61c3c56283bf191a06cc33b4345a0a611e465884d714ad06361a28af5031a0b8c4704345831a0d141ab88e905c62c121abc635068a02741ab8fe114e221ec590873506b209a458e4359854a14cc20b8b0b1ce2273a1abc18d05c623621a2c635068a02741ab8fe114ee1d0c13482a5166a25dc5984357824a02740c682e3119e23fc21386ba868b18d41a283571fc20a947384357868a0634092835711ce0d6464488e286b318bc1df88bc86af0a941648e65057e167c727814f026e0c0c16f887f0a7d0d1631a809d024a0d141ab8fe10eaa27ac3a98891158e3ca409b903316260b7c7c98b5886af0634092835705c6235a1abc18d084e0b8c46483cd1c410d1604e8125068a3f841ab8a590e1a0efc317826915850d5e67a8345831a04941718c95084e11e471088bc85c70a941714269854a1bb40858c8d0a422c4c804826909990b8e1658f4284d304fc75141b3864e03260eb84ce813b02747f082a51ce218d409281b3152606cc04e826905c603245968a75144e3c8474b42e3943639d458242699bee2cd2064c125013a3f8415281b301923ce409b8eff1cea29da064c9f30192148413482af826e3bfa0dece4f057d06ce092809d03660b8c0de82af08f229545018abf0826113c24a41bd935606f452742e394b628244d984130e221eca157c2af05c63f3452c42e388f2104c3a38494855f10944f641b383660abc53989d1144a104c38887c6855f02740d982af08864142157d053144506ce092809d1fc20a940858f39055e148409b86ed1bfe06cc221890f0e02323477e901e855f0a9479c8137055e0b8c58c8a1f16362c9c58b42e39bfe2a2448781b2855f0a9479c8137055e0b8c5398b2113a2289443e8b1f08262c8a171c2a51e7204dc15782e315a22c9c56942e393e221444ca8a2106b21462157cdff0366243c4d38a8f151a217428684191c2106ce15789f88193289c4f98977145102760c6812506ae0b8c04e852719123eec064834508fa125c47f88f9114a233c41986b911d223ec0d98909026e3cc41dd873c892f0d5c171809d0a4e32247dd80c9068a11f40c68125092e20b446988ab11aa235c2b0889e892f0d5c171809d0a4e32247dd80c9068a11f4193818d092e23b4479883111de22bc4518561883214662998b0a892f172c0c686a9117211d40d9447d8a4e3294152804b05ba05e409f84971eb6009c23e4497839e11f2171c2e314be049417183570a32296c52789ed133211e42a084970f3914661718a5d05c60d5c0c685191192227423c9005112514661718125054a3ce409b8dff14d1125e0c5849685c704941718a930a32286c1958473086d14662138a0d065610c4239c44b0f6d0b8e092847305c614642098541092a35e454f454188a21e9a28cca0314120efc3178c8914090b8e09283d1031a0b8c1528f39026e0abc239447d854a1bb401b8b41018e0bac02542af9dfe0aba239c12506ae11cc0de89aa88e73dbc50542e385c623fc45888f9119e23a419583bf203e41ec58642e391b20f441718c9511a50b8e48782e311690d5e0c681250c6a0d5c23988b11182233c474832b0e9e407a239c4731192224c45f88c308f211f42ba88c488fb22ec8258475826e37fa239c8d908e6243c46983bf119a15044684473917222d41df862f20da22dc2a088b286af0b246cb42e3877e109c23a8e91117108b65418f40831b0494550872d031a2a64567822d1cba167c23e8af6855f) (q (ReplayFast.packedGroup 6 0x5d4244840d082210241f8845f07060f4424585431be237ec6f280e7061e106c1e0865d0cc5150e22f8ca90e1605d40cc8489019e104414e8d8e89532c7c43e89d104ea117c654870b02ea066424480cf08220a746c78531162a11c62d6908284ef00a413b847103361c2c254870f153112a6014827708e2066c3858543095106f6014819b037a0aba254c4a90dda17042d6870d142a0cbc7f584ff15d91c3651d884f024a2842384c60511591bb654d853310be27ec28484c2895312a4213870d14762862254ca09158a1c2428485ad19061bb446b447184ee12a40148a9908e21c3e2398a128e1b29241978430895312a413b4471884e32a4385847702ea3dc409b847089533eb42a18a9b095216b442f8125152d1c264348125157512a60148a9f0a66217c26185091cba117c4fd42778052150c25485c10b5a2b3c56882770e1221aa385c45f094d1c2629981250986142416685c5143909de43e812504ed1bde05e84888ddb0b2473244a98a8612a42d686ed0dee2c6c4b38b1720362c3a37bc86b0dee27d40928b1e8def261458a46ed939a272c4248125139112a601485430dda12a443b8b1b12ce2c5c2bbc2e11f2512a625489510052150c37684330aee2b5456882e11ee51bb64e889cd1396212429984c30a12397422f89948953150c5528aa709522a8a355c32f13ed19de5518861149e27f40df832d1f2912b62138a9c824b13ec29884c28053049401484ac8a83114c3dc40298a8200a409289551c461ee22a0c029024a1bb221ac43511a5125614f8f64824b150443681250a8212522bac4b9205111d62918ee2824b15d40928c9908e915d608781250a8211d42c08a9288eb11d47ac812488eb150457041258a82049447e810f08e915062ba867708a6150483887668cef150435d85748a8315d433b85410d5519de2ba85411ff515d609285410cee15d22a0c10f08ea1bdc82985408e0f07240ea80368e07109c80f832703c51c061ba84f48def1bdc23a41e38a46078c1f38477077611ba37bcf551bb91b0e175827104da13da23ac6f708ea0494438447588ea41c42bac12511c911d62ba81250d861c0438382a50e063cf423a8e4e8e0704945694701824a1b0c4ae8703206604dc383870905c21c02384cdff139d1c1e5908fb90fcd1c0e16f87018e0216a438182f30ba6062c23c87c48e071e247dc89ce8e031f9c73089ea8def00a4376c12515d11b6e74f841a8da3385c41e45639f5e225a261c4c30ac6087426b46cba0d60f9a361c12515391aee70981bf1c2e20ea35cc8e50cef257483488708b57232c2d581bf10bd16ae7b5893e8b0311343db4575824a2b7a2b0c4171ea11506092893f0f4e388c54e45358a5a172228fc5090985070666d80d0824b070409284ad80522b5a0e0c1c1024a2b6a235c44b203d0c0e2a08e7c838304940e0851f10d9070618181c10b2e00a416481bd029e172418382970a590c0e092830315c2150c56484ad12a6236c56e85a9054214cc2ba858108d639f2181c5430382049416481bd029e0c0c16f8ae112a62b742d48f728383049443681250382147e46d8495837e3dac4a94425806229920e0c10f024a0a940e08ac9084a04dc82e9032884b2a1c54941c1824a21b40928543136e1254025820f07a212b40a184250a3e135c56e8dc30a6614d47068f4502be1d140e080d71e5e404a24ac54305be10967c98adc845b103427b4125805204945728029024a2bac2b08a3d159610942e7853314c2150c5734125824a08b442084950b56109433b854310b21aa683489328cef21bc834895a892b21ac8348950845b08b40924277a0722c52116c27710e504960928677045a0f3424a854311c21aa457f903911d51aa621288bc892b0d342e788e10a66238a116c1250b2e00a416481bd029e0c0c2e482df092a08b4567467791ce125456a462f88ee174a2eac3bf1e65125e02a8ef0892b04942cb8029059206f4087814f0b920c0c16f85d5092e12522eacaf708f2398c4ac44978a860c0c16f849708f21754731895a8bab11e429985d4892f2a7c7dc87c0845b08b424ac5650a5908b62a18ad10a6625442d485d0824b00a41168125092a2b2c57586bb14c112564ee89e1134210944e34125845a049424a84970c5e1aec43988e704ef06fc13b462f892e1ae453444979386266c21289bc892b049411684950c5e21f447981bf1ed625b224ac8a313a226744e58849037e0d5c57f902f139226ac24b8edd0929049611681250cee1aa435c86bb88f2401421289588d7311e480289328d5329a457b8873077e41dc0878a9e8d3b062c7e84677824a2b54317c62f200a2542317c42d03163f444a84125936a08b44cd8125021e26a2092c125098d16d620b849a8b5711e425685330baa29fc2e7457b888e1c6a2a0c3bb04ea08ac0468f95064e0fa2116c57b045a211c2a09005107508b62bd822d026e150c2d585b50b97172c802895a8b9711e456845b58b6a40142e584710aee173c29989588b9709d47d887b48b6b09d47d8842c8b57150c4df8357136a11c44de85771fd115ee2a1887313862bec34e8dc28acf0b844bc45618b5225522a0c47910d50d362d48894845b0d347ae822c885b11e43da435788f226d21a6c22d0b1a397411682a506ae0ab457882ab0a8600a41a68461021a078421688e108fe) (ReplayFast.packedGroup 6 0x54004862b0bea178c33d81c5095e0ca426048778a4e134a438cd9509ba353a437c0d500e121b622d8e5c90d709c42a8463f8322187c31f4869985204cc0968cc68dfb0efc37e48618062044a42fc2c91c55217618783fb06d5207e01d806e903716e4402c5a512411ffe32785fc8ebf206c3af818b10091e2e077817103491e060248118880f03bc0d2431b880e0c6c1c0475b8f02062c0c4875a8f031e040c387fe8ec71d8c4ed878b030e20223b1c763103e06143e84763831606243b1485b862a2ae2429c5211ecd21462b1804b1d8a0c02424c0df1bce01c2423c0591da60782422c3f30839210602c81e08e3b1c7415f483d8a3a21c241ac173106703bc0d048319c2a10fa416d039059a383c102482b80b21b423f0c4df09b636a23e3c0e71d951f16073827d083a19a432147c387f60c3c1b447b581be01c23d9c34f0a523f7a3d7c1bb04111abe35786050d9d19fe20181a90cfd1ea60338063052e082a3cec59b087216522efc1a90bbe40aa34cc3f50d311a3e128868e89cf11dc27347898a5231d233dc0d90cf5073629481cc83cf09340f3400b80ba002a33fc4df1cf63bb215bc39b007e01ba002c12d0d320e3c306867f0026001478f4291856e0bda141c291050603423b3c0571ca204523aac1d31c811d4e02480788ea307b4278474f80ae0d723a2c2651f391d0e05d80bd0aa11cfe06580cd0aa10fb6042808b07d91cf614385490ae103062908fc6804702fc06082eb00451ce607480a68e6f066c7ab401181b2004239ac441094d1cce27485948e6311dc2504711817632ca387c15701f63e32386c05702311c2e01b813f19691c0e043808905b91bf66408d37043e34ca37bc52109991bce6b88c731a5d1b4604586d08ddb060416c45d980861762368c315006d139e1fe84e68d973fb456946bb81721bda35cc2710aa91aae08281de8d532ca4520469f871a0e9c6204677899a12d425b85cf820a00da2d5c2a7055200da2d4c6b50b7115fe05d80bd0aa914d629a89c0885b10b43db41b38e7206ca07ec0fd01fe16522b2c5a10b51110e209832b088637322b1c2e71e1d14d64d4844d0f01147e20683b6898f2a743df844b142d112622484c6860700ac181451d90be11343b344c788aa1e9a254c489093d113e79f804a824f049c0decf591c2e257a093c127005206f422784a90336129c014845908b62bd450b8871037e3e541968a66895300a4256845b15ea116c438859b1e22116422d8a17037e147c57c444f824e12b401481bd089e12a2256ce5b005112a622d88e4824f12a435d81268953049c2278ffa884b060c253441f869239ac21484a7093e055471a83e8824f113c0de859b0a3a049c78884ad0b261634155843f021a0c9c72e81e1059e34f434f84a9207e36bc20f888b037e241a20fc3bf11e215fc43d4127837a166c227851d098e14d40148565084a0f442458563059e16ac2618489024e033c05e83f108221024175829d1b3636146638d051b5e36c46dc825d02d2038c02e80830aba107a2d5c029094a158e2b185658b2610fc735810d06861bcc48289088ac700a42a1c195029e3dc2263c51d037a00a477a852d095a164c15582ad087e04341a18e39093e130c24444ad8052147425684c68a3b06f4014845b089e1ae228cc0bb01720baa263c0291ee225d40ca84a2895b053c25344a990b606fc463449586260df2239c20b1f2e0812227c10f037910d627f8b4c8863066c0f1c2c71ead06f621881bd086a078c36884c7089e3d6442e444f889e1c0c36841e3837a10c421a844f08e6109c26381e288e706f421884350ac6113e2ce8f11086e16e42d08a68886b06f470b8f59129d078e70b901f064e41c40f18892886306f41ac8e8503790f7e38382be86b33fc42dc427786621aaa0dec277037a0a9414f82b311c906f60de80291dea14b425684310052163477a81bd0a5a420c1ef8359159e32bc80f4359837a00a477a852d08620f7c2c69083054a12541ac43df95320a9415683df026e0abc01482a5055a0654181843487bf00a42c690830cee0a941ef4431854a238401481bd0b1a420c152851d06b2109c2188331089d10d685782870ae209c413582da8607006c08c41bd837a00a4152858d210610d4239830312e511ce15288e08607109c18141bd80520ab4239819b037a0b4428c44738b0e00a478882a50b1a1474254908308e6125624a85aa89532364254856510d512a62a184a88b57407c197884e88e711cc4564565837e3dac491832f0afd147615285aa88fb223c0df890a860710c4197847c84ef09dc181851d04ee0c0c54e451d95a6131c533430380523bd42968303095b066c2b2430386062b3c54c84c714c50c0e830813706060d641ef84c710b21aa445e43df949a217c46581bf1f56386a1acca9110d629741ac88d88607418409b8029060612b42e783df098e11cc4f743df949a26a442f89fb127e0efc19682e10a3a0bc410f83de8b9f0b2c2e244ad952210dc52e430395aa2a7c2638a6884ef00a413b8303033612b425184c3091210442918f66898704f44ba44ad95ea0c0c0148afd15f214cc37e84770b52173a181caf506062b4c2568a9d0a4610c419386ca86072bf454e8ad3095a2be4299887113820c0c21884bf098516a62d4895c8a87150c29d853308e22c422a1cca90e16))) (q (ReplayFast.packedGroup 6 0x59622c841e8023059400846c987f61b22363c3a70d8d25de2958e7e8dc30fd4370471781161c5a40fc0d5103d21be01d886e8df3102c37c48c782aa231a4bac2ab1a61180602e860092e703647c244c78366131a460ce3707d51a9e353820a81af035c460469584d63cfa2e6c0d91f0602422a2c3870d2905b60b685cd0a89201e290854706ea41ca3c3c10d020e15d23b0c761030e062c40347618ec21e1a4b6c4fd147125a62928f1c8b7f387401443659fde162c2df4197852a065c183429b85360d924b3c3b91dde0eda2a8c4110aa1258671b8ed8929f1664756494188b63dd249ec9131c1e0b5a2edc5db169a14ec5a945db8a6614dc5a442a396a22d642988b56805f00bc61e41c39a12332c0968c48802b06a402f8223008201f431580150bc6176c15181c28457023c1154449953e11343e041b388921e3c22689fa831b06cc0c68a92927310f4478493581e6069248acceb197a04b461c491384da07ba0bcc17905d5244680d8842921f0fd420e47ff80860cd43ff8092921714242838a4a920f0a54183490583023af247ec4110d7100161fa800491f705740c745698ad2172243bc34b10ed23e662783d5189923ce6378ccc91e3015c79d8360863b0c741bc48ef803e00c408a48ed81763c4a45dc031006a3a2c45d836091d7042c082857491d30af47c648d788e216b430b8e3f1cca21b416588d5822e234e3c080fb02ad0dbe200836e91a3013c0ab44d19da21ae416b41db9e9e076c26848cf81f60502466cd1d07ae31ea463c0eb014b013c052460f863a0df221ac60f205a10d42858505167110d68168b43097a40b421a413b8086035c0a28f8b02751af629286bc913f3d3c26742938a4a0a4a446c18505e5222e18a83ce90eb00cc8114447888e11342298a928f57222c54b4409811610247cd47418e82326c642821d1925111e56f844715391e9e23c8adc8b031efc3d385810f551e9e22287a690d301f4125821f0c711a6e434869a89a314a426848598302121a422c16f01f621d2316c3f702da02ca138c2711f3d1866031903c8c2b012478d43c187ee036c1ea846d0276186430a862d0bf20f0400480928e831d046b982211a711d06111821f1a691cee0728f188c1f28bc3078a33148d08d611a85c88e6711144d4472b807e0e6c36246d9807a1b62392c24d07ea0e3426e86c10cca195474c8f0a8e2f102c13286d28dfb0fd41c28ee68df705847d1426184c207ba276c0cf03dd079616181e489cb139427685948de7138c39946d582c21b52378c3f904ba180a375c13300dd002e00583688dcf008403c46e38cd2106a370c3851e19196e308865b06d91b760798ed48d13157c34446d99d0201c236ac3f71d491b4e03180f101a1057e0af824f0165095604082550c051b1e01e86c581c201c2360c0e70abe108231fc4dd1d9d0c86135840b20620f2401a8de304310bbe204832084f709ec177815f0c7d1af62918fe28d6f01d41dc46ad889a114c55446a78a9a083234dcd05186204c465d4697998230fa34ac30b1f0d1a4660f8c0d09be2f52346c05906c51a2e06a8ea08237013c08d405380a616642cd8315113d1a261e988448d0b1a1426d84dd181d1a165eb84d91799177674f841c8933014c446446f91660e341d38b70884f1774005835580260da217bc2dd02f20b5a16dc42708dd0a46026807884eb0e3c1c28c548047008c7db88cc84af075c7ec402b88b2129a011c2910e4a00ac01185070a1a140438b88c70d0a1bc437584b304ae0c9c1aa88cf0dcd00ae14888bf0306008c015801b05ee126436385070a021af436084b303a61a3446886a704ea0b6a24cc089010e429415942f78306008c24c868b0a0e1a2439d82f70df51a2e14880230d161d042298e170da5126605f80b5034a126404285291875126605f80b50052068217bc4530b690a4605f80b5052206940d08fbf00510bd62298f5885b70bdc35342918112021c16d88d305be0a44139818305ea1b62148c74d117e006c01682910e560782148c8d3117e008c2d882cf1f8a1d3446988bf030615c429782910112021411f808b0dba1b8436a86e30d221a9c0df86fc85230a4435e86c50d6e126435642918112021411f82910d361a5442c84990d2d0a463798291043a088464b4291852231fa469c8bf0056006c468c19b0225233e226901e919b00ac00d88bf0225231e04580851f9d1cae04280891f6900be67f812d197d008e39588c7005e006c01148c9872a315a463c089010e17042c682dc918b07ec27a48c38b1a40d2460c145031d22fe04480871ed122ee2938f5a9173149477a42a385460aca459cb7b1166305a454c38f073622a245bc5870e0522d62e38572915322a460648b3871e3032458c0e101be2f9a141cec109e1070614181c0915f11343b448ab83361282454cc0700b22232453c1a9049a3b3a451ce290f85227e1f18362913b036c3e183d51e4d0ade07082b691370f5431b4897809a3afa446c5990b363afa445c445089a1f2a440c44d0f7121fe21687c090fb357466482c31b3921ee163909690f30ebc1bc432186420f3a3a2c01f1ded133620a8dd083a7074c29484cc8ddb10443a2417b82f61bb23aac2ef049e3aba013c035005a009c00f8d3e8e7311e47ff4047808e1ce2260c057087d12be299851a865314a43aa40158446) (q (ReplayFast.packedGroup 6 0x6ca3cdc54701a106ce0d986df0b6616c44b488ba8b6706cc2d9810f0e1116ce36f85b3109e1fcc49088050b72110450a8a3f0c5e215c3cd89d110191fce36f85b30b6206cc45d8b2b13b624a441b892b0fe6247c40d8924909f06cc36f85b10b6622ec526870994a61b7c384481b811e3cd41df89228b672464527881b088216cc42786df1242264c3178a08909f294436f8a0f0dbe213c529c6df1241294615281e31c962114727448fa00a0b8424782f2949f1aa440dc81b0dbf1e3c28686df0a1a1e3c1ac4a4d804628dc738834711930a9c4fe4645919219148088c4a8d3f1a7c62183951b4d1e3e3c789198366166c7e4462f85c218ba3fbc9190fee397c4b7478f949a11543c74a4d9c2e142c4aa49af83ae26ba524ce1303762b641938f52889f032c174844e836706cc0de4a458aea13c2520c0bd053928fe4c9850d137d28f607e811494770d3c22c8a2e946f075c5154a2f804628bc51b843e947306ec5174a37885210ac0e541d985163a220e5c1d9039600da51ace4d076528ce7c6870d099d28be267858f087d28ae011899f899e12d425b89fc90971ad4753841120dd1f2e26385b88ebf212c047899e8e671ccc4db41898ebe06140c487ca937713f44dd4a29804600ac22c899d0c46227c015857111da1552440c88115291eee54b844d0f7527fe18d89fe944f29ec59b47c9913e081a3d6c7c9088a1eb238cc33f0e31141651b85051679289638687810771288e1a886b6944328842b849c79fee0ed239cc9d30e72271a510c8b50de527f608889fc943f33140968c42943b10941794a1980b239e2504ca0908aa28623c7c78f0a161ee250dc4890945284e37a84a6941b11047094a098fb6142c3cd4317862e2b82044c08901a1281e18d83b4940b2b7422987bc94070cfc7e149fd821200da4fdd08b05b11dae48082f50ed527e60ce890693ef0a9472589f383aa393c4f8c0fb02291c862b1872093df0a94163811c93db06147e849e784e63a72317c2f3030618ba398c7311cd124be5058479141918be31784a0921702840ab48bb921622ec507490b9cda24bc7e08a3712162922036c03d00d91c8e292872293b716944c785b893af25a4014484f915a41a442749d1830a370a146c281051a03424e7c0e11e49077623681dc87af0f5c4e783d507a632724e7cda107b2327a017c02f184e0f4c1ec8c2487af32846d683d71b4527361258d4a921307ac7fe48f984120814475c0f100f10c762c78593063922ee2838a14811306742534025804a0222043c025010d073601281cc8f0f00943c3489f804a3b3243ec025113d076e01281da881300942044855804a22ea428c0251e9515d6012857490630094475482b804a20aa138c02504e1070601281c08f5300947a74727804a20c2390c0251a7d1c7601288508ddb0094376470b804a1c2a33bc0250ced1b4601286d08d5700943554563804a158a38cc025207916ae01285aa8e0f00943834715804a2422389c02519691c160128fd28deb00947a446ef804a38ca144c0250511077e01281de81a300940684037804a00da374c0251c291b5e40d8a168d9f378c09346af948e27dc13b86af14551b3652389971f262152343ca15141e285c28386868d5f105c6e6469b8b3a3c4234cc59d1c391a1e7e089208cff37546e5846d19c109de503827714690f7e01283de8b9f05bc0a7819e82370094042811b006e3854063c343087d031646381550226045c07f8e6a816f009408585ce805f23e46114025805e009435782c90e3a009401782cd03761abc012802f1f961c643d482e30e4202b438a406986160cd2033c30b0cfd01963068698804b009435782cb005f1c9c0178de90dd10096012868680c7110470b40258d5e009439380630d9e385c226870480c7031405b8063021e067a031c0250e4e0194031869b005f110470b86ce804b1b5c06380c5016e019c032806305d600942e287130d9e1a1c0d2818b122a00bc1618cba804b031c06282eb0dae01a403380250d9a1bd4170887d1cca16b443886ee939714947d9487d80ce019443e427584ea31948068dde93930a8c6e04275a03209d462d49c58ab2157c6c74087810e323a1e6c3cd11b5270e4e18ca101ce325a4e1c0d901b6360a4dec3ad092926d61b0835d135f149c720442786260eb405e8378801f039c4d7400b884e003c00549af81ca33da32dc65b02411bee24886fa8807100c1b649ab87e60f5420d8e9f012916062928572888f111c2c048f398de23cc63883d919a126a629583ee93470fe42ae8420934303cc17e829c933b129c0ba849e8dbf11543de43c988160f22344c0e707321a22044c0890dbd266e03f8eb68df70fcc07286fb1dc1266623c8a18932b01341b14991927e1dcc226895c910b37ec2ad8d8a8d932d445ac84fb168d176e443888f09f62212040c0810496180a151c5db054507763648ec70f85073629481dd039a3f4a4c7c6a90f7e285c2288ade8c4702f4066819e89f3102c108431d863a13e22ebcfc30856044a269c67b1d1e181a265c5d70c4607120eec4cb1e9e0774269481d870601c23e6c7cd19f2156c69147cd8abe156467e47618ec2275c40e81850f9926362d285a112bd26266228e5881af056c06b41e584b207924c2c40106d909d61c682748f8f037c039441f87f21f1a093c4bd024d) (ReplayFast.packedGroup 6 0x1ef21dfc04b004602740a483cb05ea075622c82c70b3a17244f78e3b0a5a07240ea86e91cd50bd60258a0505e90ce64a5844d0ef5052604e8149077e0ce451d86b3079a232a1dfc33907ba0efc19cc3390a0e045c0a4809d147618144aa43398c0a0ce21f0c21503710afe15f86e88797012c15882f486af141c44042b1953611343de414982921acc37b414982920d5c280809d086e0f841e5834f0f120ac221bc3e1013a05241a784b3099e06ec5068a2e87c319bc1ab85070a8242220a4cfe702923fea0c4c189088a24fa1e5c34f0796149c72983ef06360ed44bb85e486af012c47183570cdd0efe02588e285630ac43fc8971126e20fc4bf83bf12c90f7628388dc837b11040de43bf877e0f7219cc04b12b5005e00b864f06710ac670b82a1088228e415843cd915e16e21dec5b1088e385a1acc60511c50c5e283831686af012c502434195da13f457343178a822b5a17ac04b06b10afe10a890884db0d241f7404b8e46012a115cf6105ad08a67078240836718143b940a989fa1ee2025c04b015214841ab822883131dd422689428153012c054822b031206cc087826d09fa1814480426d86822222054c1890366012c04e85b1004608a40b286ff08b200ac511899d1cb611dc08782cf01523dfc820865f1cde033c20883b705d615c40fc826d0c620afc4dc8a2705c221c215fd005137508a601481888367012c11482f5036508a60c4804b04520ef47ac8441093e11dc18b82bf09fa220215fd005057d0c5e3bb8317089a13f44a243bd9e8e396a114c04b04523d62136c95709fa25520c4c04b031209b42908357909615aa136c189013a09b437f8459133a012c51482971d7a15c21a0cb3d20d2240a136c04b04da16a417ac2f509fa2acc22687da85eb2aec22687de84db062404e804b04da28a47ac84410096062413682f5068213f44dc8a1d05c20a944fa89788683110418b85a3057d0c5e4a3844d0eed0bd6136804b031202745148116857f26b4226878484db06247ac8441052e15c42978fd5093d062602586b503120c5c2dc422b92fa13f44c14189813a08ac7ac8441031206f61a78a2e83133d6402581bd057e062427e826d0a763de439c418983121e1422989d483130b840c482f2837b012c7ac809d057e06f417a84fd0682181447a43418c0a1daa17ac2bf037a0bd4229860511ed0bd6302876c857f1ddc229897109fa25ba14dc523069227fc23a42298f5613f4114426d84da159c4ee426d8fee2c9424789dc845716c422381b284531ab43d641bd83c60b1c43d8173033a01dc0d041b3809616a20cec29702970834105854d04da0c02054cf710b26280c38a404b809602a404e8023037a110439e8a130a8e0dd473341498b62111a0a3c2bf021616aa054c029009708a412b809d029206740a38229036620243fe85a50b72110450e82df0536012c0a580a8836702740a4873d033a16c41148f5908820bd450e82df05c206cc11542f5845202742d8829b029614d20a4c147102e05240a383410fea0bd43ab4149833a051c3f888011c461d620a3c147033a08a404e8149037a0a6c0a58448829308a40ce8147029202742d88f5908822874170829b0367052c4c84149828e0674114809d0b620a6c34d814b0a6a3d640a4414b854a008c37f802b02f6188c15e889f1ee2067c0818a2100ee081a0a4c9a713c210dc4d94147833a16c4114809d054a051c0a58441088e0c5c0d981490683279c1e64149877a0b7c16c813712a6114c0a487650ee1052e1528f590ec60bcc16f89fa828f06741ab85a50b7211043998317028e0b7c1a04147813a06cc11482a5033a0b6409b814702961d6c3af43cda1323de21dec2f31cbe06143ba416d880a05b21abc91d122e0bd43b743419cc60d5c4db429b80460a9471d81791c9e03ec2a481ed1a821c1a0bcc2a51c7608ac0bc8e4e84570a9471d8f3f05ad0676114809d0046078c163887b052e05cc71d81c903aa27dc0ce86e9034201dc115423b8196086411d40a991de02a211dc2e9009508ae10582a5144108a604e83cd079640541938fd903760e0c26a8557097a143c33886730cba18bc470822904561fbc11d87eb1c2e3f4424782e10882060c39887ec8477008c80a834106a63f64403829b10a6152479f8720845702741e683cb202a0c9c7ec81bb070613542ab84bd0a1e19c4339865d0c5e238411485210b6615cc139850511ce3a74414422991261fa435286a3104e226404785a107c2419c115822901ce0efc1de823b04963ffc31685d08c5f0f346458fd88b6703041e6c6df0b661c243f587e91c2e11042d283cd0c5e1fba384c09d022e16cc36f88950b4a16e422083cd0056267439e818305d6051c09b8988879b1c2447f88a5079a4012384c5a50b72239c24788a08dbf16cc04e81170dbe225237bcc990b711b7e2d285b9033a32622d9c6050b6625520cec29700461164015899d0e7a15c40ce879a8b6741c441d45a385c22872282c8bd0ae609cc11541b3869228d423a409d8366140436f809d142906ce0d986df1421027601181b30e121e3c04e852110c6075c37b84b50a0a168c4fe85b10f95141649387951c2e11344fe8a00813b1e3c0d987090b66284427e84b10a0a14ec7d4809d0a3519de29081d7021619da3f9c5b90b4a255a2d9c1b312da28c20d9c5b30652))))) (q (q (q (ReplayFast.packedGroup 6 0x14042838b3c83930b1c11d8297089e38ec0e485810e6e22fc0ea89f6867b14dc2e8423b9e7a075c0e881c9058e113c4fc80ad0b3a22fc11d8f5f1d1202dc0ff85630b920dc419e41d5815a06f40ea8fc2889f3cf40e880290475104e0a6889084773cf40e481d104750536412851d029a2a3a19ec33d0a590f7e6238d07025a33221aec6cb15f90216045808507ae1b92171c1bb0b720d82164c43d0ecd073e2368c5e837706ec21883a9073a0e8c62741c386b6113a0ddc43103760e7c1cb8c64837731541d28dd0806700cc1b040ad858e02b40e7810b1c7e241c03c40ad88260b8c0e783df06ba104c164810f08c212b40948f5f0376066c25189051f963c142a080ad0a9a070a256c2c91c75104e209835d90be16740e7835d1cb616fa1aec4ad039e043c263805706ba1b5a256c1cf021e131c21886d688a3133c25b84b5016d113e218844588ea1aba218c61908620e641cd8c68886331841d08df887bf0f7c0e7810f08621182209c1cf021e11921efc1cf052612b20e7c2c7039d08ee1528f410476233a192c7970f1a105c3c841cf8a6a073c2b0829501de0c1a056c7970f2a02b43c941e388261f3c20a879e839f38ec29a81cf117e0a5c0ea81e304150aee3118c3883c70a5c43d81c90b3a0a9448986f30ae1073e29a81e3117e073c4f788bf0a6a078c21e83df0a5a3eca0f1c5350ce627bc0f185350222116c0eb81c9057616947d9844f0b450aee29a81c9022222fc4fe81d7087227bc15d820b050a0c9471b85a31f650aee0e48445057607c4183884505b9111610c80bb0196033c222444f9c6e09d434343578fc614243ec41e39c7614d422781e310f60a5c25c8e4302e6068405a81d50ae2155415d8356889f1a7c337844f131e075c21a845118d216a424a86568b6716cc2d1469f8a6a19bc2e181c903121a7c45f89fd062619e450b469f8a6a19bc339c8bf03aa10fa0e7c1cf068e27f2337c44f08cd16ce71b82748b53263c2a5854d1c0d11462d484510b6516a64c785a908fe380a209c41308321e82228c6a908a119166ac8131197918c623a87988c5f18bc26d84dd1b5518be6a984d91abd110e7058a8b1586110c59846239aa60e3c6ab46199ba637341d38c508bbf015c1b045bb806a0de2129c25304b609646bb45b39ba616cc634435d86ba16e618986788b6f00cc01081148b670e6c6fc45b1854a3d0402b89f0897302ec06581a0864b12e427b8e8d064916ae151854b1c0d16a64978a0b133228b22d2c20b12260c0213ac64504e9168e296908107d116860f984848acf38246c085171be5158608880788a831a7c2a0445195be11443df43df83aa10fc1a1810911920f7a0a4c1491c0e36342ae8df88a9b316450a4541988e36d41c78da8889f27bc16482a51c76393c22788ce8a6b27bc4fb451d8fce2cd40c388248a1f0d3c15e8ad88a0b36ac6af84dd1b750efe34f83be845b130c2448547045913f6155821505ba0bdc4674245933a067a0e6c245020a0732247cf050945076e084811103b50f2e1e590471842274a23ac5b111750f8607389a2805b00b41f043dd87060f72002c0dd0009115613189a088a7017c2ef40d981b221a2224c04d0c31111645f871c886f00b44ba41e78352079a1f0c01f10a9057e071815e8783058439d427b81c609ea0b3c16707810f761d388a8879b1eec57741db848a076a0a3c6ab028d0f2e401875d031620621dfcda51b520e146da409d85ee027204dc52b01361c7a04fc09f00ae0fba1dec1eb03710d8e17b883886b3015c1b14357834203bc510820a8673188c32f43179176012c2dd804b08aa3f043b942a98882129c22342a793e638ea0efc8c5076907561638593085610a41ef4189809606220dec33f13f906264c685b682932714442409d8d860b5a031c1eb07c1012e04e82a90a02018c0258149147607540c4809d00c605240de804b1476077a0c4c149013a012c0318a3b031106f60258149013a0aa40318501147606f40eac9470ef211343f941bd813a012c0318149147606f40c4c5b1132105261548501009605240c489471eaa25c20c4c04b02920754031818903bf16e43598a49127d0756025814903120274154850100c6008c0ea89710ef2075c15388771c9624dc2b0891a83ab05240258063031206f625980c9064e3d4c49f4149855214040de87f300c602740ea81490f6600a20dec063037a02720eac33900c70aa42838955009716942dc82a900c60c5c04e81df00c611642d282a90a0e012c0a48ae515d632c47b9847705c222ac4dc404b8552077c0318507021e012c1ab881315d627b44dc404b80c602740ef804b004607521abc7d50f0625243ed41df80c6385c1ab82a880c7077c031809c86730efc04e41df83be0ef2031c34f00c628ba0efc09d03be052419c82a90b4a28ec2dc8441065216c428e8e5b0a6a10946e14339813a28ec19c41df813a077c01182a71ce216c470b84410a6a168c2244339855214043dd8e1683bf008c1a78fc31456042421481de85eb2d1427e8b4e8553012c4ad83cb00960bd40878358854f164415382a90e0a032217ac2f50292012c04e83bf1fe20f3402583390b710f3602582f5013a05241df82b11c2d0efe1a78a3685eb012c40a809d00960f2c17a83bf02920f3422c89bf030a0bcc16f82a505b2211425343cd8096) (q (ReplayFast.packedGroup 6 0x7240c4811d05960a8c09b81c3041e06f45a984d7168506f60e4811d0596018c09b81c3041e062415181bd16ae135c5a341bd839204741658063026e070c10782a503120a8c0de81d503d2062480d84d7130d07a626b8b4883ab2cfc4a4897a8387074415281c906c60b7405d82810c6608fc0a980a4837b06240bec9e513ea278a09bc189054604dc5a689e91316405c5ac41378386062409b81d516ae2d44448905513d504de0c482a3026d052680d877d13a2210a09bc189026e13ec0a4904f122105264f28125109904de4f18b4d016f26042bb8886813b14041a0409b83d20d8a03acf7f1ee205f416c406d83122ba2031c09b03a207240c4806d023a0b2c45f82a500c601d405b8373013a083c57e818915d22bd426b853315f101d604d81d1054a018c08e88bf039201b403a810913fa06f4222837309ee07ec1da4075823a0a940e48189059601b409b807509ee07ec57e828d05be0b640a489f080eb1cfc7b889f100ea052602b83b480c712ec031413780da0dcc152859d026e38c4272413783920474165818900da0dd404d81d1054a22fc11d82b1075e0eac103822f1352052457e828d05be0d0c2dc82d9026e3bfc84f42b180da047415282cb03122bf414682df05b227c403a805707710a360c482c684770b7417b89f1051a049a04dc11d057a026a093c075040d026e0e4811d0596070c036809b02f6110409341c3831208ec4bd8b471ef2277a0bdc1c9054a00a42a18187038601dc0bd84f70b521544252417b917e20c4152837306ea02dc252817b086d070e0e482a50a86081c22783b7094a0dd4244409b839201b41528187023a0a9c08882cb0b3a070c21e85c90a5a026c10385e5075e0fa427b85a91d19026e0c4809b0b460b5c1dd820f08d10a9e4778f4113e201d40f6c2070e5e026c16b41c383920a940c3806d038604240f6844509ed07b603681c9054a061c0e188bf021204440f6858b063a0eb421f41ed888a29120e1c2a511de16c47a086b713e1061e0f6826706c505260a48ac682f30ac457c4149901e25344d889ed0f61026e28c831e80db072404d811d05960a940a481890546152c0a18435030e122c15e810b0a860bd46a48d2b19ae01b46368617040601e465c8d930a321d542564149823a0b2c04d8435039206242a582a3054a05246368617040608040fd8cb91b2635246b782f5009206a400a8cd700f2079428c84ac8293072404d811d059606242d982a30a9610d40a48dd7054e070c21e8178854f0e94700414983120a8c2a5839b1c01026e08e82cb054e080c0fd809b0312185c024810f00f21d0c27b86591d7e131c23283e90292291c54583451585026e0e4811d0596061c1538203040207ec0c485b30c2e012471f82b900f202ec05e85190e860c5c04d84a705920b8a1a1c93b134a0b84547431789ee0b5c2dd821885c70d0c18b8a67065a0b8c2668af8868716ac533850d0ac10b8e2868356854f0b8c1af82a70b3a043c70e835a85c7047416582a7021e042c23281c905c60d0a1afc2a7023a062408782cb099e285a1a1c475096d0c5e82b89de854f072408e82cb062e16cc0c38343054e18640e881c9022210f433c831306be026c1224619868609d415381d1037610e408e82b903921674272820705020d8c1188fb28b733c5c4f242a786860c5c08e82cb039216cc2dc82a68bbf033c2c090628b73047415e82b90222042421e843b0cf2085e18981c90b3a22fc21884e50aea0de40dc82171482081a153c11d03920b2c18b82a70b67291c4cb8a4b125a252452142a786860a9c21c8111023a0af4152859d04ea139410385b30b9116ae1ab85610f450d0e08e817903920b2c18b84cf06850c5e08e82cb062d133e23281ba847708ec5a1446995fa2be47b18af4888b1cfc1b844439086213480288908687133c3184187823a0b2c0c38467086a263c0e1c1890b55061e0e4811d0596061c2ce82a5009201e405c8f71038616fc087835b0e8e11a422281890885070e07d80b90281061e0e1810f023a0b2c23381c3023a0b2c0e48343030e1d1421883130cf21a1a218c8bf13f9061e0dd818686870a9445f811d03920af434c8109054e0d0c4fe81eb063b081c2278370854f22fc15281090392167415381eb0639070e08e82cb03921d1c23481c30b3a16fc0bc8431030f18c423a880b132e292c49681871fa10c7621f858b06e2033439f831c8887110c1958dcc8ad73e642b545a588b20912153c1110e4d05e62db85de823b0a9471d82a7039216942a1811d1c9e05e409e80cf143516a6067886b210d12de25b86cc853b13dc3a1829c8b4b0a9c152811d0051160606790268ac3329c6df83d91b79155601e89ce8a9b02ec05e85528a6b06244e0429d84ca0a72222c35b088912b621a89c8865712b41958ab084c3083413082088a3b06241518b5113c63de44c0432b86560cbc53e44ad865a0cbc52c4245848a129a163c2c715f107560ea86c8830f061c0c289d886af12b41ab450d8a1a2be428487cd13be0614410450d8a16143457344cf901612dc4468996896f22ec4cb892d05c2292a256c50d0a161f5a153c2a7054a0472153c4ad054a0a9a25ac53b1ef112b60e482a502f204240658370889f032c05c829c86e305047b842f59efe3a5416c42c78aca3dcc57a423b968e14cc59f41d585ea) (ReplayFast.packedGroup 6 0x1f46ab8d5b07ee0ae405d82bf0782016c0008c3901e235341638d55021e086c111821f1a5a3cfc6a542c780b630e403b8e36857f0ae46ab80d3017a179c330841b07b20f546a88d551e5a38dc6ac83ad187200ec37542b99aae02f41c182b91ab20e5c1c58d511df2354a15ccd57017a0ae46ae83991e5a354215ccd571aa60e346ae42b199b23dfc65e42a787523572152c68b0cf6086c10f8d2d05471a546a5429d98720a6e40f8e9312290a66170833c851b16b423242898eea1dc420b877a850f1e943f284170fa10a0621e870c84ef007c430426d8a7a0f0a12dc5590839095e0c4898a848b12cc2d685a08207040c3028920820700ac456401b8036040a11dc4fb066d08be01582ce845b06c401581e0842f0f6471486fc842b0e1448741ed81ce18e4759821b07a2011a0f4c6090ca210041aa900e83c717ec2a68cb30aa500ce3ad87b6803b007401940b7816e05047a041db86fe0df405e86e683af21d41be41d58882396c22341d1863612541f34185830a20420e6c6d107d5072602a81e0804f085401341c38e321c9a039c5ff00e506f650383e6836f03e4157418786921bfc22c8fc3094e0bbc73b83e882fb0154778811282f71d14420416d8056239a0a6c02b1129052614b85710dfe23f418040c78852031a08dc04f023504f612e816c8277039436a40c5809e031209bc15b0275049e19f8448823b0a242b18300810b0efc042410f81b626aa085c19b1fc500560d480151dd9023e0478866821331ac0968cd4820b147c4b34103816a01e2065c32b04ed026e4668d0c80eb2be457484fb15dd01b60f1832480c7141c1a0402b8056272c031402b917e018c036867700da043c031806d0052167401582a5023a0b2c0e4809b0d9e110403a80c989a2104424f407580c601b42ce802903920474165802b01361b3c22088bf098e15c402883b7093e2674206889e80db00ac0e4806d054a134406685df00620dc2036c06300da0a6401582a5023a0b2c0e48075053616940c4841302fa085c4fa89870ec23f4204dc189167e2cec4bd8b47096a277a03ac06d00560a94031811d03920af4477893d0bbe0322036c02b054a22fc031811d0392014403681d70a42218c065406d823a018c028806d0212018c34d802b054a22fc08e82cb0392032c477809b040e0a1c2d7807506c606dc3ce406d823a018c084811d05960724031805100560a9445f80cb013600d4018801f031201b204dce0f0135032e49e85df016e1f2203ac4a7133a23b47b8810306c610fc3a2821880db0dc406683cf00e900ae031859d1bc600ac03181c9054a22fc0c3802900da15242a3822d10a101b6031802b005207241528187117e13dc036829906ea1cf406884c310a101b603181c9054a061c015811d059600a4152810f0a86119411684a08057018c391806d00c6095c152811d059607240c380cb0a92151c1b18f3f041e032455781050056197c37f410583122ba40c4835d088605342b2810481970724152818700da018c12b811d053213dc06583750ae209140fe84590191032e031811d019604260fe85708197072408e82cb031201b403182a5030e13dc574837506e60a6445f80c9021227f40888a450aea0ef4051859f041e032c1ae8443020b06240a685d30b720d0c2ea909e8197148c13640c9854a22fc4778f41016e27c444f812680db018c15288bf0b3a032403681d1051e14941238617009e081c27486f309c60afc51e406d83920a940c38063019215241b18219006a395c08e8f3f090a167c7ec820f0a5e06241658afd00da062426b85b90ba10326031859d1bc60a940e4818709ee03244678f70819303342dd80b78196086417b407588ce263c0d1807506e211fc1ae80b91ad237bc7028d251a8e334c03c825b01060ffc7138c6680c70474165818915f207240c4811d0596018c0eb82a5037a052409e8877039a032415180b716a22d5c44884b11efa3e4a05bc189016e39cc2dc82e1068640dc4b540c980c6075c08588bf020a1ea406481cd054a07240bd8187026d04f60a481bd03120474165813d054607545a88b571496076c44881c3041e1afa0edc503209d07560e4811d0596018c0eb88bf037a0524087813d08a20c9c0c4851d19220b84496877d129a11ac4b5413d80c6075c08782a5023a0b2c0e489af15b20ca474580291e82177c09e84650951052645f806303ae05240ea81ed0392062408e82cb16ae076c5a884b100c6075c15182a511de24f428d82a7041e070a0eac1bd023a0b2c0c481490fce20940c28b5703aa0a8c5a884b11b8622447f281c2829322fc03181d7029207a40f6c34f133d07a60a481db00c60a9408e82cb039223bc0f6893d06a607a20edc06303ae0a9408e81c90652143c0c382a6829306f403182a50392062408e82cb03aa0a8c0ed805703da0d1c21d843107b6167c117851d02921742117c2150385085e3ee898113da208a0f6c9f105b20b7c648851c83b7062408e82cb03aa06f403181ed03b6085c648814985c205243fd42178fba221c4e8882283db075415288ef127a07a603181d711de0a940e4859d0192120c2c785890a5214fc4f8804903d9075603181d7054a07244d78ad90652015c3b38187068e0424222843b121a13dc05e8079042d06f60e4811d059614d209bc3b107560a74103406380c6))) (q (ReplayFast.packedGroup 6 0x3364066803100de35446438001009a07fc03c802b1a5a0e0c1d68d5301b2045c1a482111aaa04de1ea81dc81b301040668143113a222c6aa40ab826a32f4018806f1aa2321c04b8ceb01b235643228c391c7e35741c183ad026e02ac6a741379aa6008c09c805d01b601f40b481371ab61bb46af862f0de2195420141379aa6036c03e848d024e1c5c6aa83d51145049e6af862f0ab204f206cc06f1aa200c409a8cbd190e025c675800100ae02ac06c819f126a173c0a1849d19b2356c07b81671aaa0c5438940d9812e33ac0378d51006202ac21e80d91ebe0ac206cc031012e33ac09a8cbd178e00040378d51057230e40558d4f02d2017464380db0342050c0a785c919b203dc06c8d5b07ee1ac46a582310051036606d807d000240ec6a983f50d62352c12f80250812357c6aa825d0c523e3a055c26305fa0baa03dc0f9050100c66a6806f1aa2321c0008bc7005601ec105804d1aba11cc102855f075a354c03083f5026a32f40558113022e00c407d834f19b207240b180d9046a352a055c09719d601bc6a88e2d1ab20eb46a983f500c235742af80230056321c0a1814f19b2058c06c8d4b0362049c79d80ab132a0f4434080ea815713240e980ab026e17140bc41379c3238ac57c4135812e04ac67540eb81b61774049407b80020e0c239406f80de0e646ae406f990e0f64021806f01d604d403d808b1aaa0c3419a802b085e0c0a03dc2731872016c1ec804301b6025c67581390e5618dc2f485f10bd6122c2fa86690bb201ec20e81430436155c761845502b2353c12a87af044904d60378c39190e193c14d40eb80de30e46a68c8701d60f642fb866500f619ec20f821b043e34b41518d5e80df01240008079190e0f6402180db1aba04dc0ff8d2d097e04d46af855900de199432a864d0cea151419d85151aa611341d78d58826b025c6758d5d0046000403c81370272321c0ff8d2d097e00ac03583d900862f1c3768d5b026a1934812833b061610bc6a983af09c2289209ac3d901b6199420d848d026904e61fc83f71abe1bb46ad41379aba00ac64383d9064e036c04b8ceb00023534102855f026e33640b78139083a198c2fa85d9028606842eb874882730fd41f982271aa504de2af802307b2036c04b8ceb000204dc344841f084610746aa8d5f09160fc41fb82711ab6353c20484b904d6050c0088d4a826f0f6402180db0cca198c32685f50bb202540a1821b043e352c08b822d085e12f419d4097800209b461c8129197a04bc6ac8615057201246a98d511aae0c2c1c283f5005603946ae82c719b203dc09c8c87028a0f6412d85d9057e04dc04b84910bfa0b6c6a686690d1104e60948cbd04da30e40248001025e356415c8d511aae18546a9830b070a00ac07282c719b203dc03f83f502ba017400b8097027207b475c4097825232f41368c39000204bc6ac82b91aa2355c30a8d53061635740ff8d2d204a025c32440179aba00041e880a7043607b40ff8fa1002e34b46a58331066606ac26541ed9aba3534102855f03da08cc4e6401783fe3e846968d4b008a12fc0d58016827335746a6855f083a198c3098138858f03ec08981190286054c2178c87057f0f643ff42b98762013447c81ff08e50ac60158116853b00ac08c429b8be221ba136c06b030604a448a408180b605841fb80810bd63aaa12dc3d90db61762074c0e902ad085e1f98d54821f2f1c2e440018d76000204bc6510dc101be1fc825a8007122c72240018002355c6ad849119d603bc079820a8003356c0008d530006321c0378ceb01de025c0878d54812f03bc61c803b1aae0fdc15c86371aae02f41e883d9053501be03e80611aae0fdc15c80d302c201bc09d860304da30e407882bf1a9901be10b8d5707ee0ae414e8c3901e23534127824b1a9e352c16386650cc619542fa806f0f863552037cd5701a602ec158867b1a5a3cfc10d82d300de025a158c3d107b20f2418a8d50853b355c1fb82b901a602f4136866508360f441ea83d91aaa0a6e1088d5084db01ac0c182b901720a6a10bc0611aae0fdc15c80d31abe0ac46a680f319d6085c6aa830f07aa106c37d86650cc60b2432e826c842f357c1588d4d01e230e40798ceb00c20ae46ab80b9053a085c1728665053717ac14d42179aae0fdc15c80d3017a14e410b8d510592199420d82cb87a20842164c2b90caa261214ecceb00fa355c15c80b90782179c14e42b180fa01846ab83f70572034c12883e10cc202cc4cd816b05610afe2af8d5c800703b4074820a8003356c0008003044f39346aa40eb8bd621ba037c14519b1000e6ab83f7057202e400186650cc617ac32e806f1a9a03b407980f1053a321a037c2b91aae093c1258d4f1a9601bc64380eb1aa221bc2138c3881d7089c23682d319b101be15c80e901d630e43e38e951229000e15c8d5701a6106c1ea8c8701da0afc6a640019aae356c1fb82b90002321c07480ed01d6353415f8c3900b633ac6ab83f70572034c3308003133624547bf8cd88007016c33286610bd60f04001806e858f0ae415f8d568003355c6ad83f70572034c03e8001197a01740b580b30cc2106c05ac3d107aa0f1c6aa40019aae356c1fb82b901a602f405d80b5000233ac07786dd1872353401d80710be219a415fc6c11ab9043e61c803b1aae0fdc15c889a8003) (q (ReplayFast.packedGroup 6 0x111c60d405580aa0002032cd651c02137c6ef40619ace13746f040558fc21412018c0bb04ca0a0a00cc39b0205004e1d381028017088c128855b0b99001604183f307a63892000c0050026000465e812b094d00060058013000203fc21f8060801700046a880131ab2002c1ce8d5c8017006466c80131ab2002c002848b00623b94308866d08ae10bc1584019908a006400984a50009006600080130016006421f8017822e045402a8e3a8003355c0008061085e354c0098d5907160fd4002848b0062040c22b85c5069e19ac6ae865101520db2000c0570002049c6ab8065190e005c05a8031002635641d2881f0be219a42f6861f0bd217d406a800b000a122c20d83f707f20fcc6ad8d5f1aaa02bc04582a519b2353406b813919d501960098d590062355c0328c3901c20e94039806880cb015c0008144802f015c0058005091600c400080f501f203ec65e8cd902c6005c64380a51aae019409086110cd201a403c8c3880d3002c6ab8001014a004c6ac8005091603841d2807c80cb00c41c183ad187203840a3401781f232f407d8cd90062005c1c183ad18723bec40f401781f232f407d8cd902c603d40098d59000a122c01881210c16183430e85ed01ae33ac71f8c39054e207a009c06500fe01a40098d5100ae10f41898ebf0e9e149c46040139aae01a40328001000a002c0098c39002e0fcc06c407f800a000400580a5098a019403f8459087a258203fc001001602942628699022d019600080050016004c61c848b1aa601a46ab82bb07ea038400b8d51087a01fc1e8841b00ca199203fc0171aa203840058005091600c40008f2b0e9e321c18a881f1aaa17c41ea86e280d3001422c806180160ac200bc00b000a122c01880ab056e17fc34140138ea61164158400b800a122c01880010286002c643804f02aa054c6758cd900fe056c0098d511aae03940c7861d0bd60adc61c80691ab2185405f81371aa632f4030830b07ea03dc00b4069800a002c64381550e69004e0058c8702aa33ac0a98cd902b6050c002848b0062355c072818f0c3a17ac034801318720aec75540139aae01a46a983f50016321c0aa8ceb000a122c018814301ca000415c8d59094a0e2c00980a680d3002c643804f000201a4093c145187101a60058c8702aa33ac0a98cd902b6001424580310286355c072818f0c3a17ac0348eaa80fb0f441f18217083501a66ab83a71ab9002e00581271aa2050c0028c390916355c6ae803b01aa00c41d38069103e0f441ea85f11aaa19a410884f907e2357c2ac84208017049c6a88143000a00c400082b91ab204f46ab815d19d6053c71f8cd907060eb46ae8d5300460fd40958cbd02c603dc0058e3d0cb6092444e862f00fa1bd20aec005024e354400082b90849004e0ae88fb0026186a0a2c3ad00f1049e093813d81b6355a09bc75308b201b2093c127025232f2093c143024e17e42ec8d56824f050c002848b0062183430f8ee511f633640a78cea80d3207c06a8f14800b00146ac8167024e355c09e849319d605146ad817500d2000409b83b682cf355c09e80051ab2124c67581451ab6103471740138ca218241b480130241051e1e883e31aaa0fcc7814145800a35646ab848d027b00c43db4137906606947ba81d480db03e4024829c80cb30e40188ede800b355c093838300d200c4000806519d6001461c86151aa600ac08b8781028603e465e806d08fe356a00bc0e5006223ec12d8621190e19a400b841a80db039424881e90c3623ea002c00500d902ae00083d107b202946434005806200146a882b70bda187c2f3860919d603940a183c5190e054c66c815b031e12446ad8ea91dca32f2002cceb000a32f4015807a800b049c1d58d530762001461c406d80d20ac2032cd57024e0e0c0348031000201b46a8805707620eac61c8d530156330c08a81a71ab603d465e8065201d02ae6ae80231aae30e40708d530062050c0aa8c870076207c2f385e90bea024c7c783d11aaa0c547fb814700f632f40f4885b1ab501b6093838300d200040558c390c2a354c6ae802b06160fd408b814302aa321c02183d90bb203ac03685f70dfa193411d40ab8062000415b85e70c1204dc0d0817102de02ac65e41378062050c0aa83c5190d04d635e8ef4824f049c034818d1ab1049e23080699aba01a40188e2b021f012c3df40a79d5232f2034c0a700d101b618586530caa189433290251a5a07fc6a680e70abe0852034c06907a201b2034cd57087a354405f842f006200043a98c39007e0adc2f4862500d20cd46a9830d01b338dc6aa40bf80020e141cd8d530c2a30e2053c441006211743df8f590f8101b621e8d511aae10bc018800100da354c30a8e37187235541cd803f056e0f4c18680a680db10f46a88d57070a01b2053cd6d0bd101b601880010f1a119c03683d9190e013c45c80a681573b9466c40a981521efa04bc117022603fc21f40318062355a03ec40b1aa901be0258512806300c404b8ceb118e39dc295810e806301bc6a881350156033406c8c390c8a3cb4643809719d602ac0b78cd902ea356c6a980d9057604d465e81371aaa01bc6a88c390c8a10f407b81731a9e00c405f8139019a017406d807d178e3574093813d0286064c3588569089e35fc6a5413d8b6e0f3a06cc09719d602ac0ba8d5b02de) (ReplayFast.packedGroup 6 0x7c45be8b7b16c6012c05788c1017f0d6c0658b6e815f012c03e80051c6e2dcc2cc859709323fcc5b78b67097e145c59f407d80fa00142e38e37015e03c446040af8b32166c002835b01c901f600281030b2e166c03e8c0d072602ba03ec59b000a040c2cb83a9072a1194605402d800a040c2cc85850b06166c2ce821b005a01f40ff8fdd03e212141be80be821f0e742328b7681cb001408185970b36131c2328c050742306a05fc0bf01ca17845b840e5870e0e545b7402d821e00b4068c20317e900b6087802d01a2001408180e516ea054e6048395182d043e01680d104360014081804708de039600281030b2e166c24c84ce808f00142e3804701ca38dc078c49907cd03961018bf104060014081838d17f5034600281030b32166c2e38b8f01a22e2c1ad88c107d62e3418a838f06c201345ad40d1800a040c1cc8b90805b023400281030b32166c2e3802d01a20074460835b01ca03b40b18b6e81db0e841cc8b7481cb16642cd80050b8e023401680d1003a23041ad81030b2e080c5f7839d0732119460a401d820616642cd85c718120e641d38c01003a2dc2068c02d011a001408185990b2e166c2e38c17181a23041ad8c07072e02be2328c1a805b00140818367005a01ac1ca88b2805b00b404ecb7b0063080c5fd402d811a001408185990b36171c1c3838d18062dd400ec35b003a00b402681cc800b22dc2cd859d022e02740188203014a0e0c2cb859b0b8e16740a1810f16c200147bf8b5d025e2ddc07d815308c60a045ad83ef09162dbc1da8b75015e0f1c1f98b72800b00c410181f7021e2d9402f809d16c207f45b180a501a20e0c2cc85850b06165c2cd859d16be055c79d80f102b603b45ae812f16ee118c24580e516ea128c23b816909ea13c41d586ef16de2db425f82c304b225144b1800505b505a67838b71024f137406b40e581ca2dd2087c09d006207f40fb8383021e2e9c5d480f1172a049c0708bb0824f06a42cb8dd90bce3a1c0f28baf05f208ba087c09d00620294099812d01ba050c0fe83830b2e166c2ce80f117422e5c2318dd9091617a42f685f50c3e043c07d815305022dfc5ce85d9173d043e06e81430b2e2e4c0ad819101e70bb411740f18b3616747bf81b681a3166c2ce8bb302f62e8c7bf80d0814b165c0794031813a165c01880a501e6166c2ce816902ee034607c8126814b2fec2c2858303f200040528bf109ba13d406b40a58b2e166c1d782a917ed00c62cb8bfb013a00c408780a501e207e4000818d15de05bc068418d80962fea087c597021d00c604e859700620294079c1890f7d00c601885850b0607e438086d2814b3a4c0b4409d8b0a160c07980a517f60634068809d09aa0dd45f884f5214e07c40fc840b17762dac5fa855517e5027607980a50b2e06345fd804b01a20fc41c18aef02de00040f881f917762dac0c78297034a2fd424586c701c217fc04e418f8b32165c031416f89ba136c5f8840f17f903460b780d0831b05d45fc8171032a0632052c597014902762cb8aef0b32027421040698b2e166c034418d8b2e06241ae416982d22e6a0bdc12d04062dea0b8c59b0b3a045a018c5850b06033c018416f8b0e098c12f82d682d32dac0968bac82cf305c5bd810311663bac1cd8c0682c70e9c601416196ca2dc426f8b7c824705ac09140658156118a030c06100c9052e6b180d680c3018426d84d91ac1038e7bc9005080a0b8415082f105e63dac16280e302c2052a06bc02b11be0acc01588df0542255a00fc2cd003d003600680d682bf00340af415d801a18b209dc00d027505460068452829700343a54149801a3e92059c00d0165048e0068122828f160442c4145804e1c2a09ec13d0442088c5ec413d976e087c5dc4139860a3ba2093c2af022d048647482bd092d04761d0810280ab3ddc08e812705160154416823e80ab0a2c7ba80ef02423f2c1498f9703ea0ebc2a5805515da04de09b8d890abe36da09bc5590ab6360a093ce650b1a04740938f36824304747bb8e650b1a3dd47e582ed1c5a369479b828b024e328c0218120824f165c30b85c5106a17240a8823705b904866c3821b1946048448981b503ea08fa090c0ef000211cc12685c50d42050c41a411d9f960a2c0a540ff89fe040a060c0ff020502261f2815701f60a02006c1890e5200ac0068ef4803f0a5c7ab909705d2007c06082930ae200a40d088330afe082c10681eb09d621041df8085876a040a00fc737022e0a5c2b88737212e0ba4173801f029211642a38fbd0111007e14b857113f2425c17482e708e63a0c042801b00f2047400f854703dd021614b857109e60a4c4fc874d212e0ba40ce820d0a8e05ec042811c81d338fc0748078813f14ac04f4037806e2bc40894027804e00a208ac56515f903fe33c84950375037e1be837f006a13b206dc87506f101d62a0810280c7018c03a409d89f62ba2031c063013a2b8a00bc0fb029e005a06cc24b03563e4206bc2e11d3a0bcc13c82a11ef240147b582c5080a05843a540bf96f630341c48c06816b0efc08140af81b6096a055c02b08ba257430288e48153117c7ba40a7872a040a052c2ff045d028e0b984b910661a9a045c04711a5020e30b88d280ff0fbc051904907cd013e02780fb02a6044a03ec03500420782039c0df042600f418c406988c6)))) (q (q (ReplayFast.packedGroup 6 0x19a413f868f05ca02c45eb8bd30842000c377403d8b32166c2ce8039007e00ec01e8bcb17062ed408c8117009e04844858ed6800f001402988b100fa01cc023805900be0bb417d80071792093c13f863d0bd621bc0484007849a09fc31e85eb1d3221bc03880070b36167408b812b02aa2dfc0f28b888123166c2ce808f1705021601d8f8910dd017e2cb822f00b30014023820a80a701640298b6f00e6011c5b2824d00be2dd403e859b0b3a3cec08b808516f202545be83f901220f441e98ab916e5025602c859b0b2e02540bc8b76812b01f45ba804716ca017c039824d00a62dbc02c859b0b3a045c0428b7902862dac00285990b2e081c23181210916127410d8b6104f624145b6409196d60164039804716ca09345ba80e700fa1074333864104fe0bb4774408582860fdc09d8b6102aa2d6c1ec804301d50166039805916e9014e5ba807300a601662af8b7a80a701cc016805900a62d6c042804716ca09345ba80e700fa16642cd827d0c8619a404881c7012a0f441ea8ed710562dca04ac0050b8e014c03e8b7500e6039c0168b5b00b202140238b65049a09f431d85f50c8619a404882430f8a025420f83f31c922df45b984d5206102462cb859d0b32166c4238865111e0f447aa8422810b166410d821f045a2d9a029cb7b010a2dd40298b7307e600b4039804716ca0934073807d0b32166c2af87c504fa0f4431e868d0caa0c4c5b884dd10b9021601685990b3a086c24b859b0b3a3e3203ec047000a081c1c185990b3601f40428b6f16ea3f741898b71071a2dea042c07d16ea0e645bd407d80fa021460180ed182d023e0aa8116810b01f41c181530b32166c023800514323afa03ec3dd005b011c0164073800a2f9c5b488b1014a01cc2f485f5000a16642cd859d1e76045c0a1807d170e00ec2ec809317c20f441ac407d8b36167408b800504d2055407c8bab025a2e62039c0050b32166c2ce872b17c201cc6ec886f17722e1c5ef81211e76045c050835880e700143958be10b32166c2e38383071e0d6c5f18499118101be023800516ea2f3c5f38bbf11621b644534047808e00140378be7013a01cc10e8e0f17b501ce002804700de305c03e81f30b8e08a4047406f808e01cc0378e0f031e00145f58bc3043a2f72037c0471c1e01cc002806f1162011c2e38241011e2fac5e18bdd010a0e0c459816706f6307c6f58c12810b001402385c700e60904047808500dd023e2cc85970096176a042c00517d62f0c048854b183d01f60398005041901ce0d780470b0e24f2037c06f03e62daa037c04716f6012c2cb8599000a2da45ba855f168616742e38b63045211f2023c04716f60014039806f008e13542e38c17011e307c2758c0d116602145fd81f300f9023e2c285830a5e02bc277407380de011c047807309d6305c60f80af815e2f0c0f98bfa815f157412885990b3602441c1839b180e0d6c24c83d109a62e42048c03d0b2e16742ae88e304a2166442481bf03122d0a039c005011e22c40f5806f008e13542cc859d182e303485388b3010a0fd429788411e462f0c01e87b50bce17a432885e310ba304c029826717ba1d040398e7d0389023e0238b7a810b22cc042407d848e2f0c029803d0f6a304c7648eb480df011c0028bea808f01bc002804703e62f7a037c07d000a011c5b48be7074e13545dc86c70bde192c037407d800a011c5b48be7074e040c07084d50b2e166c2e3855917da13ac5f183b5076e0fd4220807d03e63c8c5dc86c7007a179c2f48f250ca217d42f18be50cfa014c1888b87048e099c01881c5012a02442838433011d01f60028bdf008f1354023807d0ab6157c60c84eb18120e5408183b5000a22c404e803d1bb23c942f48c110bea102c0298b8f059619ea03ec04709aa01f41c180af04a202fc0f9806f000a22c426a86710c8e19442f880711bb2002404e8bc50cfa13ac5de40bf815e094426a804700fa0e0c5fa80bf17fa19c432384eb0ca217c45f886c5001219f2057c4d5008e01f40f5859d000a22c42cc80af041a02fc33a863d04fa086c0e440bf8706135403740af87060014458859700de19d431e80f304fd02765df81f317e901f62cc859b020603b41ca83a71812300c75f84eb06b6126402c8c1907a22e3c03e8bbe808f16642cd8b750abe011c08180ed071a2dbc5b8835b09323afc27583d116b601645be8b6300fb0944269404796ea157c26a807d03122ddc1c18b750abe00142cc85970b8e16742898b430ce219445b581f316c6011c23e83ab048e2dc4029885d16e501f62cb859b02f1011e5b184bf16dd00c6002813d170e2e0410e8b84805b001410340218d0a1a4200ec4dd15dd001600285970b3601f40108103013a0074016840f1df2043c5b74021805a001400e82b5004223aa00ec031013a01f400285990b0a160c2cb84f5086a0a3c0578b71181207fc023801c815f001404e807d02060e340688b74806301f4018409d80fa0272016c07d005a00c60fc81f716d500b605780050b32165c2e380bf040600b42b5843517f500b6057802d000a040c2cc8597006210d4342828f15de142c4414031806202fe05f807d00962dea05fc0af00fa00142cb85c715de02fc0e88160815f16142c184f1015e429a05fc07d000a16642cb859b017d02be2e3800500fa16642cb859b03f2) (q (ReplayFast.packedGroup 6 0x1bc02a8f75004a423472a80590056238446e882f11c601bc092903901ad039681c806e815b01bc02a8f75004b0094230405780ae26d2052c02b00aa2a0a051c0d5103901560378f75087a0152033cfcb00dd015603782cd01460c1c0378f7508ba0a543a9806f050a17042c680670e060b3481c80551eea1174056887504ee09840be81cb1e7e03ec16e40a380de0b3481c80551eea11744a08e4306fe01ce71f80b480cf01bc81c82cd00aa25041458f7701463cda02ac06f059a0152009c067002602640578c4a80cf029462a80b118b5006600c80cb00ce039408e8073185903966e3846d19bd019e009809900cd032e06580130132314a065cc63023a373a00cc0e50cfe006406540a5803202946e2405580de250402a802880eb125403a410b814e042c6d4410fa0be3dd207ec0fd0f81042e0098da68207053c0d1410192a62b8480d8adc81fb11e43db40f39c5601ba078c181091103b623f8db281d7053c062c0710009029e06280a7015e310a062c0c5188d039e2c8858d09e2103c46140cb99c637f42368dec810b33146d88131025e310c71f8d0280e731742368c6280e3032c6d64025804a01be01580730c0a01c2012c941059a00ac01285c10b12045c51981970c6a03ec042402581ce02a401580eb00de00b4012852c81d7250415840e792820b340158737022d039663581cf185d03860708d151a42029c61a40e181c202940578c3681c330cc0098d1881a332846c182231a75032e6d9846d19b9031e01586050ed103160528db4817f11941468e6480fb0e0c03e40b787060daa058c385020502be1c6810281570e2c08140a5871e040a050c39f0205027e1d18102813b0e4408140998732040a04bc38702050256225810281231064081408f8a12040a044c4010245002e020800a810b01bc085401f8056007a041c4af1ef63dca040c32d020501fe0c480aa80fb0624288407383122572038c18911c901b60d68eba807f1e1c01f40259eea040c4a0819b004a020c036406f85163a6c39181d9059a062408a82df15f22bd47b98afc80db128c22d8383005609d479d8f0080d302f43a94067985611b4626406584ea040a031c02b08f62282001c0030c1d017e00186ce80b7000c190405980063872029c00301f9012e001853e808f000c11e403f80061652018c365006100f600185be8063000c01885bf02ca00c61a4803108b2061c7e180c70a5626a427e842b007a046a018c189006100f608883ed13fa13f403f403180560d24032843f012e164c2158277013e02da016c0030b91009600185c903360222010c5030205007620a8102800f0cbc0814005805623643028950800700fc00180250882165c2cd859d022e0c0c1d9800506ea007415486f5088d00160018025088200fc2cd83b30b3a3cec2cb84471e0e127a001c003007e001c1d690a7000a171c2b680250b2e166c0bc83cd004207ec09b8bfa804b001c00285c70ada001c00185990b0a160c2cb8025005a306c5fb81fb09e2018a016c003006208040164031800e000c1d790a70b32165c0318bfa805b000c1d783b10706001c018802d183d00c60038003075e429c0c7402d800630346038bc303f6019c5ea40258b2e166c2328007000616642c285830b2e306c21a84f103f62fda00ec0070b0a160c3a840078006001c100803f0312001c00180050b32165c2e3802503f600b45f48bc1183600741d68573182a30142af84bf168500765e88c1b0b0a160c2cb8c0b09ea0072016c0070b3a000c2cd878101f600fc03681fb000a0ebc1d8802d180e2fac5e18c1717aa2e8c5d28c0d008a039c12681a906160fd4300402d8b36165c2318007007e00f401684a2804b110401f8003000a165c2cd85c70b3a011c123811711a601dc223883d032a00c4012849e808f110401f85970b361674062802d0942111a01fc03f0006166c2ce808302e100fe71f8002807b000c7168003000a16642c285830b2e171c1d7857303be018a016c007000a241409c40078b2e166c003846317ee165c2cd8446800f000c2cc859b17ea001c0818bfb07320e345f7889717e1001e5fd800517be2fd4003848b000616642cb855f005a0ebc1d88bf117de1c9400081f5177612fc0258b42805b008c00185c7094e267424f80ef004a1bbc11540038006001e00288b48007001c02c8003000a014c458807d00e6011c2cd859d005a00f45e78bb11f1a03e45cf811f058204b41598768807b16642cd859d0abe15745d98bd5183e045c7c6812106061c3c07c823301322e8c5ee8d01025a02045ff86ef1839001e01e80070b32165c0318c16807b001c02c805300fa13540378005116216642cd859d022e04840a18155043602145c7400780b2000c03e810300e6011c00285850b06166c2ce855f007a13c427a837500d2081c08b8303032a06641388006807b01cc001855d0abe01640028053116201f402382070b3616745ea8c1f007a179c437808f172100f6126805b007a30741fb815d133602cc5ff8ba502d604045d1403d82ea3c242088007800a16642cb859b0b8e167408b812102aa0c0c121826b038208ba001c005008e082c00385970b3a238c0028053116201f403980470006093477482ed04fe095c31e85eb1bb23daa001c00511622f3c7748ba9000a0bb418288b7007a01c42f785f10c82) (ReplayFast.packedGroup 6 0x38dc796801380320012000c12900aa019c06b802b00020c8c473400180021d34009895b1ef214ec5794013808a01ac000874d00262b744a9853700420b846ce80d11b750116000874d0026011456e901b12a5011600080f300fe1d34022893f20362a6a022c0010e9a172c022901b0af61dca022c02b0002169c3a688e305320532021c10100a900060228055000200ac00980430c0a236a021c0430d3a000601588950002004c4a9857b127d011606387728003000402a877300260004021842d20090006079807f00ce004c0158001011e0dfc49c80728003019c079807f008a076c00080911b52026403a409181e601fc05780b1087a369203ac0f3087a367a022c02b01e601fc49c8697000202641ef40438026010c0228ae115f601ae0488000808b004c021816d01e611844af8aeb20d225a443940438f82004c079807f153e2b847dc8004801b1ef40068772806b00d420b8043050e01143b4800d0511010e20b88bd14d2010c2bd89308087003402a403591c62bec4ad80e300a9004e01580f30076045c0358075017e03cc03c806b002602d403c848e802701ac0798001017e01e4009803501520dfa01ac0f30002066405f80790086004c2c6837d06fe037c01a80cf08e6082401682d704720862035c0f300f2185c01d802b00d638b4469406b81e601e405f81db0c2e00ec01588d30332000405b806a817f03cc01d8079017d02de05880991b5101ae03580f300f202dc0578da480eb03cc01d8079017e01d2069c0ff000e3f6a068c0a91de5031605480f0816f367c1488c408167055c16980ad847e00a200fc01f028d00de00f803680df091403740a9803e1602053c01f0ec1029600f83ca8147007c2e740a18d2601ba04ec8d700dd025e436806e8127007c3ad408f803e17ea046d08300dd0226238806e810f007c5784085803e3dc203ecca900dd01ee76e806e80f3117c03740779cba01ba038c5bd00dd01762d6806e808f007c0d14045803e1dfa021ce6500dd00ee22d806e80731e9c57d403395d611e456b40239db601ba00dc041044618ac74c85e30c7a07140478606802f0b8444a4011803e040a004c01f1bb5000603780090b8a00040024009801236c40088da7013a36d2008c011002e076c6214017802200246d880a1092a368a008c06f0012170a005c01f0065000600080fd01d90026037800900223f2c005401180de00ac79d8fcb06fa0022005c06f08b60004782887f1b6500266d3802b1b6a029c04b80491b4610f401c82808003002c6218001001238dc085400980de002468180010022021400d845b093a005c062401b803e002468181a30bf638bc075401180360026000802b0016310c0998a1f1b6201ec07c80b502fe38dc7bf80c48003007c037802b0016310c2e28001001217ec0958cc5026236c422e8f3b1f960e02004c00b1886029468140018056002c1da83b70002340c03d8a1e8003007c0378da71b6a002426c8db709ba000413784d50b8a002c1db845d0562008c2fd81e30e9a15bc00886dd19890026037800b076e11741588da7076a36d4621803b097a0d2c03e86710c8e19442f88043016e0024051881d194203744638d02808701bc00583b708ba0ac401d83b50696369c20083fb1b66216c6d6403b80160edc1da802b002201ec662401b8256340a008c06f0286002c1db845d0056310c0968d0302aa3cec4e38ca107a2035401d8f150145002e037802b0016004400d85c500ee0ec422e83af1b6a0ac46d187811506369c18580f501f6010c6508135008a01c40fa800109ba017425e8047039101c6037830b1b6a171469d8205097e017426a84d91b6e09bc2a98f6d0816031202ec07d0ce219441b780ec808b0c2c6da81ff03f234ec00084bf008a13740a4867100f9010e046806f001600ac008801b08ba235200dc06f00560124008801b08b61e0401cc11701f603a200dc06f0056185c6508011001600e4230843d1b46010c21c804911d6360c3a980d3017a02e400d8cc500ba340c6da8487012e36cc6d3837f01b638dc2d6803f028600141eb8dad00e2024c1fe82d10be6057c6cc40398056004403780f90f02117474980b90ea500460058d031b6204bc0948cc4801701bc077800b0b8a1d4a005c01f0346055403780ef1942002c01c8043008201e46d18d3b07620eb40fa8db50b86369c09380008017007c650878b198a017420381731b3205d46d985fb01de1c440438cdd02b2068c0a18089000207d40fc8db51a76360c4e180d10c4e002c12780110b9a17cc6db8d750aae02cc0f184eb0df2139a044c06f1c56007c3c58cc5080e05cc6cc82c304b217ec0778711010e337407b81751b6638b46d180a91a7607fc7cb89c3075e02246d340a985860544184830b10f2369a052c06b0252287a045cfd11129018e00f833880ab007c0314025927e00ac30288ca803f01bc16680550056045c037801f014a0094045819b007a060c7ba84410b6a29a2052c0250116066c57040258116066c012872d00de022c7ba8441200e11e4002401f80aa007c54d806f021e0092045c08b1eee02a40cb8fe281170c1c145806f027e01547e580a90056022c0528f8d04c102a603780ad015200f200fc01f00dd0096037801f00de00ac01288bd015a02a446d88e3082e238407280d70a620b342a58db6804b))) (q (q (ReplayFast.packedGroup 5 0x1f02005c00100ba10f403b40038002017404b808700e200fa000c00900a2000c03380110016000c00080630c2e00641bf8009002a003c6738cf91a2a31ec037801a801f000c00080630c2e00641bf8009015e31dc6728cf7001e0104111855f00de33b40f3824d0352036426989731c8e33cc1e88d1300b6346a00ac0030002018c30b801906fe00246908d1919f633a463e80b11a220a4403780bb19e215bc00a854f1a55009e03186170012009c6738cf91a2a31ec00dccef049a06a400d863e804f002404f8099015e342c21e8d16803f00246908d19015602c4693843d1a21006600080690005000603f8071087e0cfc2608001002200ac80e87128003000c05480190d72000200cc07100fe10fc054801f000601bc4de8ef3029601fc0548ef3006201c4001843f000a01bc4de80d7006a018401c84170085004600180091e3a021c008804d003201fc0e180770556009c2c4806700c601bc0dc80b3046e00a200cc003002226f4002803d13ae0a4403780b9017a12042a680d71ac6018401a801d00710046038843f00fe000c3a980b9017a120403781db13ae15340a5800300e210fc03f800513ae021c02480e901f6018c43e803d0065000e0028011005600ec02b806b00ca000c71b84951f323c141bf82ad0032033405480df02820b540a1803d009e00a410d894f0066032c6b58d810ace32dc635825300d900ce06b8035007200cc04084aa80cb015c21e804480af0044060403b8022275c01d802b03ad00ee00480e113ae002a008c07100fe01dc21f84c10b1a0cfc4b380c3019a02a40a288cf01090026008800900ae00ec03f808f06fe10f4032405780e2015c21f400980e238fc03f8009087d01c62c5843900ed016668f8d290132343a02bc00900ad014601d84a6808f01e403e8001020900d601a8a5e80130cfc008800907023c1c050808e80130cfc1a8805901de00ac0518047020e014405080370012009a028c0c50e250006028800080df07ec000406b80e20002033c2030001018e100800080b33fd402bc0111c7e0302023c04700c60282022c3b500c900d623c8a688023017400880470056025c08b401180220274011805d0022023424e803500ca38dc0a78012806b0174008809700ae023401588f0802300d4011808f008a01640088e3f004101660478e2e808b008c01a8eb080430084032403580521c8c011802900b201fc22084d5030600d422080451f5a001201ac02b006a126a02bc02300ba12cc015805700fe014c519405780020174033809700ae00ac79d405780de015c56c4067865200a4023404580f201fc549400b80aa002c04981848043) (ReplayFast.packedGroup 4 0x940038001001a0092002c0050c0a0022002c00500162552002c00309aa034c0078005064e0032002c00509e6019c29181bc801f24cc198800da0ca002600081170ed2003400480050e9a017c46e400d801a239c02a876911b6062c045400d800a022403c808d008e1634064400b8e9a0012004c001012a232a002c02b000a238400488e7069a3dcc471400991ce005c02a4005800a0c8c3028959056615f414f857901050016302895a80070094000c0030002017403b802b087a001480e8049008a0014000807b0056000c43a8379019a233a002c00100f6002405e875300090026038800100ba00241568053009601ec015800300ee0b740168231041e12cc21e80db008a01bc27b852f0016009c00f400b8006000402e8097014a135c0534009800600ac0898049000b000403d802b0006017403b8875087a011471b8f010025000e083800100ba01dc0158003000a039c03782ab012e043421e803706ee0112002c00100f6017404b8077001211fc00288d101d210f401040058002017404b847f00f600ac0048f7f00060b54005804f001a003c002805901960422002c00100f6017404b80451c6e001401e89d7001200d401c802f11e60074096809a801f000402e809700ce018c056400d80020174015809713ae13543b48055001a)) (q (ReplayFast.packedGroup 1 0x110438d8000801700ac004857b0365001606b802b0009001e015800b000d00060008a92800f000400380250012001438d8441012a008c3e940078002) (ReplayFast.packedGroup 0 0xc00580070056002400280890046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22824 : (runProg 6 (evenMask 217) (s22824,get4 s22824 0) p22824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h74 h76 h84 h91 h93 h94 h104 h107 h109 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4984,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1010 84),Z5667,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1995 7),Z6602,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,(R (R Z7848 u104 104) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5297 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1209 84),Z5744,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6953,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3866⟩,⟨⟨(R u65 Z424 65),(R Z5407 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5819 u109 109) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2671,(R Z7445 u28 28),Z2671,Z2671⟩,(R Z4550 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5501 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1817 u107 107),Z6046,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7685 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R (R Z4829 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z5045,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5684 u109 109),Z1082,Z1082⟩,⟨Z2055,Z6719,Z2055,Z2055⟩,Z3475⟩,⟨⟨Z293,(R (R Z5343 u43 43) u107 107),Z293,Z293⟩,⟨(R u57 Z1239 57),(R Z5761 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6996 u28 28) u104 104),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4251 u127 127)⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5445 u43 43) u91 91) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1703 65),(R (R Z5837 u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R (R Z7481 u104 104) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4610 u43 43) u107 107)⟩,⟨⟨(R Z806 u76 76),Z5602,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1834,Z6218,Z1834,Z1834⟩,⟨(R u57 Z3019 57),(R Z7742 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5218 u91 91) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),(R Z5702 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2242,(R Z6841 u28 28),Z2242,Z2242⟩,Z3550⟩,⟨⟨(R u71 Z325 71),Z5366,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1355,(R (R Z5785 u117 117) u127 127),Z1355,Z1355⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7249 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4296⟩,⟨⟨(R Z647 u109 109),(R (R Z5465 u91 91) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1741,(R (R Z5859 u117 117) u127 127),Z1741,Z1741⟩,⟨Z2840,(R Z7541 u104 104),Z2840,Z2840⟩,Z4664⟩,⟨⟨Z883,(R (R Z5623 u43 43) u107 107),Z883,Z883⟩,⟨Z1893,Z6386,Z1893,Z1893⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7796 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R (R (R Z4875 u43 43) u76 76) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5269 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5719 u43 43) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6874 u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3689⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1560,(R (R (R Z5801 u43 43) u107 107) u127 127),Z1560,Z1560⟩,⟨Z2651,(R Z7375 u116 116),Z2651,Z2651⟩,Z4448⟩,⟨⟨(R u7 Z714 7),(R (R Z5481 u91 91) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,Z5970,Z1762,Z1762⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7613 u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z915,(R Z5642 u127 127),Z915,Z915⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6502,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3326,(R Z7826 u104 104),Z3326,Z3326⟩,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4990 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5671 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z6634 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3422,(R Z7852 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5306 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,(R (R Z5749 u117 117) u127 127),Z1217,Z1217⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6965,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,(R Z4028 u76 76)⟩,⟨⟨(R u74 Z476 74),(R (R Z5414 u117 117) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1659,(R Z5823 u109 109),Z1659,Z1659⟩,⟨Z2678,(R Z7452 u28 28),Z2678,Z2678⟩,Z4562⟩,⟨⟨Z774,(R (R (R Z5505 u91 91) u117 117) u127 127),Z774,Z774⟩,⟨Z1822,Z6066,Z1822,Z1822⟩,⟨(R u121 Z2955 121),(R Z7696 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5195,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5690,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),(R Z6754 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3498⟩,⟨⟨(R u7 Z302 7),Z5352,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1271 121),Z5768,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2507,Z7010,Z2507,Z2507⟩,Z4266⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5450 u91 91) u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1718,(R Z5842 u127 127),Z1718,Z1718⟩,⟨(R u126 Z2816 126),(R Z7486 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4615 u43 43) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5608 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1838,Z6298,Z1838,Z1838⟩,⟨(R u57 Z3031 57),(R (R Z7752 u28 28) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4860 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5239 u109 109),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1129,(R Z5706 u127 127),Z1129,Z1129⟩,⟨Z2256,(R Z6847 u28 28),Z2256,Z2256⟩,Z3632⟩,⟨⟨(R u71 Z329 71),(R Z5372 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1433,(R (R (R Z5789 u43 43) u107 107) u109 109),Z1433,Z1433⟩,⟨Z2596,(R (R Z7255 u28 28) u116 116),Z2596,Z2596⟩,Z4306⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5469 u91 91) u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1749,(R Z5864 u117 117),Z1749,Z1749⟩,⟨Z2858,(R Z7566 u116 116),Z2858,Z2858⟩,Z4683⟩,⟨⟨(R u84 Z892 84),(R Z5627 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1920 u117 117),Z6414,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7804,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5276 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5724 u43 43) u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2294 u76 76),(R Z6879 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3696⟩,⟨⟨(R u71 Z361 71),(R Z5390 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1582 93),(R (R Z5805 u43 43) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2657,(R Z7409 u116 116),Z2657,Z2657⟩,(R (R Z4478 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R Z5485 u91 91) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),Z5986,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2908,Z7627,Z2908,Z2908⟩,(R (R (R Z4790 u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z944 84),Z5650,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6518,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3352,Z7831,Z3352,Z3352⟩,(R Z4937 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5022 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1044 u29 29),(R (R Z5675 u43 43) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2023 71),(R Z6654 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3430⟩,⟨⟨Z268,(R Z5312 u127 127),Z268,Z268⟩,⟨Z1222,(R (R (R Z5753 u43 43) u107 107) u109 109),Z1222,Z1222⟩,⟨Z2463,(R Z6977 u104 104),Z2463,Z2463⟩,Z4204⟩,⟨⟨(R u74 Z486 74),(R Z5431 u91 91),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u1 Z1674 1),(R Z5829 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2690 u20 20),(R Z7466 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R (R (R Z4590 u43 43) u107 107) u109 109)⟩,⟨⟨Z782,Z5588,Z782,Z782⟩,⟨Z1826,(R Z6094 u116 116),Z1826,Z1826⟩,⟨(R u121 Z2962 121),Z7731,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5200 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R Z5694 u117 117),Z1106,Z1106⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6783 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3505⟩,⟨⟨(R u7 Z316 7),Z5356,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5777,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2518 57),Z7024,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z555,(R Z5454 u91 91),Z555,Z555⟩,⟨Z1729,Z5850,Z1729,Z1729⟩,⟨Z2826,Z7504,Z2826,Z2826⟩,(R Z4622 u109 109)⟩,⟨⟨(R u65 Z843 65),Z5615,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1859,(R Z6330 u104 104),Z1859,Z1859⟩,⟨Z3071,(R (R Z7759 u28 28) u104 104),Z3071,Z3071⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5250 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z5710,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,Z6859,Z2260,Z2260⟩,Z3642⟩,⟨⟨(R u71 Z333 71),Z5377,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1485 93),(R (R (R Z5793 u43 43) u107 107) u109 109),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2611,(R Z7278 u104 104),Z2611,Z2611⟩,(R (R Z4338 u91 91) u109 109)⟩,⟨⟨Z680,(R (R (R (R Z5473 u43 43) u91 91) u107 107) u109 109),Z680,Z680⟩,⟨Z1753,(R Z5868 u127 127),Z1753,Z1753⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7589 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4718 u117 117) u127 127)⟩,⟨⟨(R u84 Z901 84),(R (R Z5631 u109 109) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1924,Z6434,Z1924,Z1924⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z7810 u104 104) u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,(R (R Z4888 u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5283 u43 43) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),(R Z5730 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6911,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3793⟩,⟨⟨(R u71 Z366 71),(R Z5395 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5810 u43 43) u107 107) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),(R Z7421 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4496⟩,⟨⟨(R u71 Z736 71),(R Z5489 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1792,Z6002,Z1792,Z1792⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7633 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4802 u76 76) u91 91)⟩,⟨⟨(R u84 Z997 84),(R Z5655 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1977,(R Z6542 u28 28),Z1977,Z1977⟩,⟨Z3359,Z7839,Z3359,Z3359⟩,(R Z4953 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5036,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5679 u43 43) u107 107) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2047,(R Z6686 u104 104),Z2047,Z2047⟩,Z3449⟩,⟨⟨Z287,(R (R Z5326 u91 91) u127 127),Z287,Z287⟩,⟨(R u84 Z1227 84),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6986,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5437 u91 91),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u65 Z1695 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7472 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4602 u43 43) u107 107)⟩,⟨⟨Z799,Z5598,Z799,Z799⟩,⟨Z1830,Z6190,Z1830,Z1830⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7736 u28 28) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4847 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5212 u91 91),Z35,Z35⟩,⟨Z1115,(R Z5698 u117 117),Z1115,Z1115⟩,⟨(R u74 Z2166 74),(R Z6808 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3545⟩,⟨⟨(R u71 Z320 71),(R Z5362 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u74 Z1317 74),Z5781,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u121 Z2547 121),(R Z7036 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4286⟩,⟨⟨(R Z620 u29 29),(R (R Z5460 u91 91) u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1736,Z5854,Z1736,Z1736⟩,⟨Z2832,(R Z7520 u116 116),Z2832,Z2832⟩,Z4651⟩,⟨⟨Z859,(R (R Z5619 u43 43) u107 107),Z859,Z859⟩,⟨(R (R Z1870 u104 104) u116 116),Z6358,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7765 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R (R (R Z4870 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5259 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z5715,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,Z6865,Z2279,Z2279⟩,Z3649⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5382 u43 43) u107 107) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5797 u43 43) u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2619,(R Z7322 u28 28),Z2619,Z2619⟩,(R (R Z4436 u43 43) u107 107)⟩,⟨⟨Z705,(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),Z705,Z705⟩,⟨Z1758,(R Z5872 u127 127),Z1758,Z1758⟩,⟨Z2884,(R Z7593 u28 28),Z2884,Z2884⟩,(R Z4738 u76 76)⟩,⟨⟨(R u84 Z906 84),Z5636,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1937,Z6450,Z1937,Z1937⟩,⟨Z3318,(R Z7818 u104 104),Z3318,Z3318⟩,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5289 u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1202,(R Z5737 u127 127),Z1202,Z1202⟩,⟨Z2404,Z6940,Z2404,Z2404⟩,Z3800⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5399 u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1637,(R (R Z5814 u43 43) u107 107),Z1637,Z1637⟩,⟨Z2665,(R Z7439 u104 104),Z2665,Z2665⟩,Z4531⟩,⟨⟨(R u71 Z745 71),(R (R Z5495 u91 91) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1813 u107 107),Z6018,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2941 57),Z7661,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4808 u76 76) u91 91)⟩,⟨⟨(R u84 Z1002 84),(R Z5662 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),(R Z6558 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3376,(R (R Z7844 u104 104) u116 116),Z3376,Z3376⟩,(R Z4961 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4985,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1013 84),(R Z5668 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1996 7),(R Z6610 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,(R Z7849 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5298,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,Z5745,Z1210,Z1210⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6956,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3868⟩,⟨⟨(R u65 Z431 65),(R Z5411 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5820 u109 109),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2672,(R (R Z7448 u28 28) u104 104),Z2672,Z2672⟩,(R Z4551 u127 127)⟩,⟨⟨Z758,(R (R Z5502 u91 91) u127 127),Z758,Z758⟩,⟨Z1818,Z6050,Z1818,Z1818⟩,⟨(R u121 Z2949 121),(R (R Z7692 u28 28) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z5049,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R Z5685 u109 109),Z1088,Z1088⟩,⟨Z2056,Z6723,Z2056,Z2056⟩,Z3488⟩,⟨⟨Z294,(R Z5344 u109 109),Z294,Z294⟩,⟨(R u57 Z1245 57),(R (R Z5764 u109 109) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z6999 u28 28) u116 116),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,(R Z4253 u91 91)⟩,⟨⟨(R Z519 u43 43),(R (R Z5446 u91 91) u109 109),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1704 65),Z5838,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),(R Z7482 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4611 u43 43) u107 107)⟩,⟨⟨(R Z807 u76 76),Z5603,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1835,(R Z6226 u116 116),Z1835,Z1835⟩,⟨(R u57 Z3020 57),(R (R Z7743 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5220 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R Z5703 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2253,(R (R Z6843 u28 28) u104 104),Z2253,Z2253⟩,Z3551⟩,⟨⟨(R u71 Z326 71),(R Z5369 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z5786,Z1358,Z1358⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7251 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4298 u117 117)⟩,⟨⟨Z652,(R Z5466 u91 91),Z652,Z652⟩,⟨Z1743,Z5860,Z1743,Z1743⟩,⟨Z2848,Z7545,Z2848,Z2848⟩,Z4666⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5624 u43 43) u107 107) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,(R Z6394 u116 116),Z1894,Z1894⟩,⟨(R Z3121 u116 116),(R Z7798 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5273 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5721 u43 43) u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6875 u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3690⟩,⟨⟨(R u7 Z342 7),(R (R Z5387 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1571,(R (R Z5802 u43 43) u107 107),Z1571,Z1571⟩,⟨Z2652,(R (R Z7390 u104 104) u116 116),Z2652,Z2652⟩,(R Z4456 u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R Z5482 u91 91) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z5974,Z1763,Z1763⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7615,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4750 u76 76) u127 127)⟩,⟨⟨Z917,Z5645,Z917,Z917⟩,⟨Z1957,Z6506,Z1957,Z1957⟩,⟨Z3327,(R Z7828 u116 116),Z3327,Z3327⟩,(R Z4901 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5000,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5672 u43 43) u107 107) u109 109),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2019 71),Z6638,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5308 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1219 84),Z5750,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,(R Z4040 u76 76)⟩,⟨⟨(R u74 Z483 74),Z5415,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u1 Z1663 1),(R (R Z5824 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z7461,Z2680,Z2680⟩,(R Z4574 u117 117)⟩,⟨⟨Z777,(R Z5506 u91 91),Z777,Z777⟩,⟨Z1823,Z6070,Z1823,Z1823⟩,⟨(R u121 Z2956 121),(R Z7723 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4837 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5196,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5691,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),Z6771,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3500⟩,⟨⟨(R u7 Z308 7),Z5353,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5771,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2509 57),Z7012,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4270⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5451 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1723,Z5845,Z1723,Z1723⟩,⟨(R u126 Z2818 126),(R Z7488 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4616 u43 43) u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z5609 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,Z6306,Z1846,Z1846⟩,⟨(R u57 Z3033 57),(R Z7753 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5240,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R Z5707 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2257,Z6856,Z2257,Z2257⟩,Z3633⟩,⟨⟨(R u71 Z330 71),(R (R Z5373 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1435 84),(R (R (R Z5790 u43 43) u107 107) u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2607 u116 116),(R Z7256 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4310 u127 127)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R Z5470 u91 91),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1750,(R (R Z5865 u117 117) u127 127),Z1750,Z1750⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7568 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4686⟩,⟨⟨(R u84 Z894 84),(R (R Z5628 u109 109) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6418,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3228,(R Z7806 u116 116),Z3228,Z3228⟩,(R Z4884 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5277 u43 43) u107 107) u109 109),Z141,Z141⟩,⟨(R u71 Z1171 71),(R Z5727 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2306,(R Z6881 u116 116),Z2306,Z2306⟩,Z3725⟩,⟨⟨(R u71 Z362 71),(R Z5392 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5806 u43 43) u107 107) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2658,(R Z7413 u28 28),Z2658,Z2658⟩,(R Z4484 u109 109)⟩,⟨⟨(R u7 Z723 7),(R (R Z5486 u91 91) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5990 u28 28),Z1788,Z1788⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7630 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4793 u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z5652 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6526 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3353,(R Z7834 u104 104),Z3353,Z3353⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5023 u43 43) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1046,Z1046⟩,⟨Z2041,(R Z6666 u116 116),Z2041,Z2041⟩,Z3443⟩,⟨⟨Z269,(R Z5316 u91 91),Z269,Z269⟩,⟨Z1223,(R (R Z5754 u43 43) u107 107),Z1223,Z1223⟩,⟨Z2472,(R Z6980 u116 116),Z2472,Z2472⟩,(R (R Z4219 u43 43) u107 107)⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R (R Z5434 u43 43) u91 91) u107 107),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u65 Z1689 65),(R Z5830 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2691 u20 20),Z7468,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R (R Z4594 u43 43) u107 107)⟩,⟨⟨Z787,(R (R Z5589 u43 43) u107 107),Z787,Z787⟩,⟨Z1827,Z6170,Z1827,Z1827⟩,⟨(R u121 Z2963 121),(R Z7732 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5201,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z5695,Z1108,Z1108⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6786,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R u7 Z317 7),Z5358,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5778 u127 127),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2535 121),(R Z7025 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4280 u43 43) u107 107)⟩,⟨⟨Z564,(R (R (R Z5455 u43 43) u91 91) u107 107),Z564,Z564⟩,⟨Z1730,(R Z5851 u127 127),Z1730,Z1730⟩,⟨Z2827,Z7506,Z2827,Z2827⟩,(R Z4639 u109 109)⟩,⟨⟨(R u65 Z845 65),(R Z5616 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6342 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z3079,(R (R Z7760 u28 28) u104 104),Z3079,Z3079⟩,(R (R Z4867 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5254 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5712,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,Z6860,Z2261,Z2261⟩,Z3644⟩,⟨⟨Z334,(R Z5378 u117 117),Z334,Z334⟩,⟨(R u93 Z1487 93),(R (R (R Z5794 u43 43) u107 107) u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2612 u116 116),Z7287,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4360 u91 91)⟩,⟨⟨(R u74 Z683 74),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1754,(R Z5869 u117 117),Z1754,Z1754⟩,⟨(R Z2876 u127 127),(R Z7590 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4730 u127 127)⟩,⟨⟨(R u84 Z903 84),Z5632,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1925,Z6438,Z1925,Z1925⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7813 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5284 u43 43) u107 107) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1182,(R (R Z5731 u109 109) u127 127),Z1182,Z1182⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6912 u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3794⟩,⟨⟨(R u71 Z368 71),(R (R Z5396 u109 109) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5811 u43 43) u107 107) u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2662 u116 116),Z7427,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4506⟩,⟨⟨(R u71 Z739 71),(R (R Z5490 u91 91) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,Z6006,Z1794,Z1794⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7641 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107)⟩,⟨⟨(R u84 Z998 84),Z5656,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),(R Z6546 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3372,(R Z7840 u116 116),Z3372,Z3372⟩,(R Z4954 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5037,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5680 u109 109),Z1076,Z1076⟩,⟨Z2052,(R Z6694 u116 116),Z2052,Z2052⟩,Z3469⟩,⟨⟨Z289,Z5340,Z289,Z289⟩,⟨Z1228,(R (R Z5758 u43 43) u107 107),Z1228,Z1228⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6990 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u74 Z491 74),(R Z5438 u91 91),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u65 Z1698 65),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7473,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R Z4603 u43 43) u107 107)⟩,⟨⟨Z800,(R (R Z5599 u43 43) u107 107),Z800,Z800⟩,⟨Z1831,(R Z6194 u28 28),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7737 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4848 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,Z5699,Z1118,Z1118⟩,⟨(R u74 Z2171 74),Z6823,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3546⟩,⟨⟨(R u71 Z321 71),Z5363,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u74 Z1322 74),(R Z5782 u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u121 Z2548 121),(R Z7192 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4288⟩,⟨⟨Z621,(R Z5462 u91 91),Z621,Z621⟩,⟨Z1738,Z5855,Z1738,Z1738⟩,⟨Z2836,(R (R Z7526 u28 28) u104 104),Z2836,Z2836⟩,Z4652⟩,⟨⟨Z864,(R (R Z5620 u43 43) u107 107),Z864,Z864⟩,⟨Z1871,(R Z6362 u28 28),Z1871,Z1871⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7768 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R (R (R Z4871 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5266,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5716 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,(R Z6867 u116 116),Z2280,Z2280⟩,Z3651⟩,⟨⟨(R u7 Z338 7),(R (R Z5383 u43 43) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5798 u43 43) u107 107) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2620,Z7337,Z2620,Z2620⟩,(R Z4437 u109 109)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1759,Z5954,Z1759,Z1759⟩,⟨Z2885,(R Z7594 u28 28),Z2885,Z2885⟩,(R (R (R Z4742 u43 43) u76 76) u107 107)⟩,⟨⟨Z908,(R Z5637 u127 127),Z908,Z908⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6474 u104 104),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z3319,Z7820,Z3319,Z3319⟩,(R (R Z4893 u76 76) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z5290 u109 109),Z194,Z194⟩,⟨(R Z1203 u20 20),Z5738,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2409,(R Z6941 u104 104),Z2409,Z2409⟩,Z3823⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5400,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1638,(R (R (R Z5815 u43 43) u107 107) u127 127),Z1638,Z1638⟩,⟨Z2667,(R Z7442 u116 116),Z2667,Z2667⟩,Z4532⟩,⟨⟨(R u71 Z746 71),(R Z5497 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,(R Z6022 u116 116),Z1814,Z1814⟩,⟨(R u57 Z2945 57),(R Z7673 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4810 u76 76) u91 91)⟩,⟨⟨(R u84 Z1004 84),(R (R Z5663 u43 43) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1990 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,(R Z7845 u104 104),Z3378,Z3378⟩,(R Z4964 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4986,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5669,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,Z7850,Z3388,Z3388⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5301,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1213 84),(R Z5746 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6957 u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u74 Z472 74),(R Z5412 u117 117),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5821 u109 109),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2674,(R Z7449 u28 28),Z2674,Z2674⟩,(R (R Z4554 u43 43) u107 107)⟩,⟨⟨Z770,(R (R Z5503 u91 91) u117 117),Z770,Z770⟩,⟨Z1819,Z6054,Z1819,Z1819⟩,⟨(R u121 Z2951 121),(R Z7693 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5056 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5686 u109 109) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,Z3489⟩,⟨⟨Z295,Z5345,Z295,Z295⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5765 u109 109),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7003,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R Z4255 u91 91)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5447 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1706,(R Z5839 u117 117),Z1706,Z1706⟩,⟨(R u126 Z2813 126),Z7483,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4612 u43 43) u107 107)⟩,⟨⟨(R Z809 u76 76),Z5606,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1836,(R Z6286 u116 116),Z1836,Z1836⟩,⟨(R u57 Z3022 57),(R (R Z7746 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4858 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5235,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),(R (R Z5704 u117 117) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2254,(R Z6844 u28 28),Z2254,Z2254⟩,Z3610⟩,⟨⟨(R u71 Z327 71),Z5370,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5787 u127 127),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7252 u28 28) u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4300 u117 117)⟩,⟨⟨Z654,(R Z5467 u91 91),Z654,Z654⟩,⟨Z1744,(R Z5861 u127 127),Z1744,Z1744⟩,⟨Z2850,(R Z7558 u104 104),Z2850,Z2850⟩,(R Z4669 u127 127)⟩,⟨⟨(R Z887 u20 20),(R Z5625 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,Z6398,Z1897,Z1897⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7801 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5274,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5722 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6876 u104 104) u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3691⟩,⟨⟨(R u7 Z343 7),(R (R Z5388 u43 43) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1579 u29 29),(R (R (R Z5803 u43 43) u107 107) u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2655,Z7404,Z2655,Z2655⟩,Z4472⟩,⟨⟨(R u7 Z719 7),(R (R Z5483 u91 91) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1764,Z5978,Z1764,Z1764⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7625 u104 104) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R (R Z4769 u76 76) u91 91)⟩,⟨⟨(R Z938 u20 20),(R Z5648 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1969,Z6510,Z1969,Z1969⟩,⟨Z3328,Z7829,Z3328,Z3328⟩,(R (R Z4902 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5001 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5673 u43 43) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2021 71),(R Z6646 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3427⟩,⟨⟨Z247,(R (R Z5309 u117 117) u127 127),Z247,Z247⟩,⟨(R u84 Z1220 84),(R Z5751 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2459,Z6975,Z2459,Z2459⟩,Z4192⟩,⟨⟨(R u74 Z484 74),(R Z5416 u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u1 Z1666 1),(R Z5826 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2683,(R Z7463 u104 104),Z2683,Z2683⟩,Z4582⟩,⟨⟨Z778,(R (R Z5507 u91 91) u127 127),Z778,Z778⟩,⟨Z1824,Z6074,Z1824,Z1824⟩,⟨(R u121 Z2957 121),(R Z7728 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5198,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R Z5692 u127 127),Z1103,Z1103⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6774 u104 104),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3501⟩,⟨⟨(R u7 Z309 7),(R (R Z5354 u43 43) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5773 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2512 57),Z7016,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4272⟩,⟨⟨Z551,(R Z5452 u91 91),Z551,Z551⟩,⟨Z1724,(R Z5848 u117 117),Z1724,Z1724⟩,⟨(R Z2821 u117 117),(R Z7491 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R (R Z4618 u43 43) u107 107) u127 127)⟩,⟨⟨(R u1 Z823 1),Z5612,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R Z6310 u28 28),Z1848,Z1848⟩,⟨(R u121 Z3046 121),(R (R Z7754 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5245,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R (R Z5708 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,Z6857,Z2258,Z2258⟩,Z3635⟩,⟨⟨(R u71 Z331 71),(R Z5374 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1438 84),(R (R (R Z5791 u43 43) u107 107) u109 109),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2608 u116 116),Z7266,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4322 u91 91)⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R Z5471 u91 91),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1751,Z5866,Z1751,Z1751⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7578 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4691 u127 127)⟩,⟨⟨Z897,(R Z5629 u109 109),Z897,Z897⟩,⟨(R (R Z1922 u109 109) u117 117),Z6422,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3231,(R Z7808 u104 104),Z3231,Z3231⟩,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5278 u43 43) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z5728 u109 109) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z6883 u116 116),Z2310,Z2310⟩,Z3732⟩,⟨⟨(R u71 Z363 71),(R (R Z5393 u109 109) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,(R (R Z5808 u43 43) u107 107),Z1606,Z1606⟩,⟨Z2659,Z7416,Z2659,Z2659⟩,Z4491⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u43 43),Z5994,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7631,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4794 u76 76)⟩,⟨⟨(R u84 Z950 84),Z5653,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1975 u110 110),Z6530,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3355,(R (R Z7835 u104 104) u116 116),Z3355,Z3355⟩,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5026 u43 43) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1054 93),(R (R Z5677 u43 43) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2042,(R Z6674 u104 104),Z2042,Z2042⟩,Z3446⟩,⟨⟨Z270,(R (R (R Z5318 u43 43) u91 91) u107 107),Z270,Z270⟩,⟨(R u84 Z1225 84),(R (R Z5755 u43 43) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6981,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4224 u109 109)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z5435 u91 91) u109 109),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z5831 u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2692 u20 20),(R Z7469 u104 104),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R (R Z4598 u43 43) u107 107)⟩,⟨⟨Z788,(R Z5590 u109 109),Z788,Z788⟩,⟨Z1828,Z6174,Z1828,Z1828⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7734 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4844 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5205,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1109,Z5696,Z1109,Z1109⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R Z6788 u104 104),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R u71 Z318 71),(R Z5359 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z5779 u117 117),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2541 121),Z7026,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4282 u109 109)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R Z5456 u91 91) u109 109),(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z1734,(R Z5852 u127 127),Z1734,Z1734⟩,⟨Z2829,(R Z7510 u116 116),Z2829,Z2829⟩,(R Z4642 u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5617 u43 43) u107 107) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6350,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R (R (R (R Z4868 u43 43) u76 76) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5256,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1143 7),(R Z5713 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,(R Z6861 u116 116),Z2262,Z2262⟩,Z3645⟩,⟨⟨(R u7 Z335 7),Z5379,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5795 u43 43) u107 107) u109 109) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2613,(R Z7290 u116 116),Z2613,Z2613⟩,Z4428⟩,⟨⟨(R u74 Z689 74),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1755,(R (R Z5870 u117 117) u127 127),Z1755,Z1755⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7591 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4732 u127 127)⟩,⟨⟨(R u84 Z904 84),Z5633,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1928,(R Z6442 u116 116),Z1928,Z1928⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7815 u116 116),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5287 u109 109),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1197,(R Z5734 u117 117),Z1197,Z1197⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6926,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3795⟩,⟨⟨Z387,Z5397,Z387,Z387⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z5812 u43 43) u107 107) u117 117),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R Z2663 u116 116),Z7428,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4510 u127 127)⟩,⟨⟨(R u71 Z740 71),(R Z5491 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,(R Z6010 u104 104),Z1797,Z1797⟩,⟨(R u57 Z2939 57),(R (R Z7647 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4806 u76 76) u91 91)⟩,⟨⟨(R u84 Z999 84),(R Z5659 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),(R (R Z6550 u28 28) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3373,Z7841,Z3373,Z3373⟩,(R Z4959 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5038 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5682 u109 109),Z1077,Z1077⟩,⟨Z2053,(R Z6702 u116 116),Z2053,Z2053⟩,Z3471⟩,⟨⟨Z291,Z5341,Z291,Z291⟩,⟨Z1232,(R (R Z5759 u43 43) u107 107),Z1232,Z1232⟩,⟨Z2487,(R Z6993 u28 28),Z2487,Z2487⟩,Z4243⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R (R Z5442 u91 91) u127 127),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u65 Z1700 65),(R Z5835 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7474 u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R (R Z4606 u43 43) u107 107) u117 117)⟩,⟨⟨Z804,(R Z5600 u109 109),Z804,Z804⟩,⟨Z1832,Z6202,Z1832,Z1832⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7739 u28 28) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5214 u91 91) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,Z5700,Z1121,Z1121⟩,⟨(R u74 Z2177 74),(R Z6839 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3547⟩,⟨⟨(R u71 Z322 71),(R (R Z5364 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u74 Z1328 74),(R Z5783 u117 117),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2560,(R Z7217 u28 28),Z2560,Z2560⟩,Z4292⟩,⟨⟨(R u93 Z628 93),(R (R Z5463 u91 91) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1739,(R Z5856 u127 127),Z1739,Z1739⟩,⟨Z2838,(R Z7527 u28 28),Z2838,Z2838⟩,Z4654⟩,⟨⟨Z869,(R (R (R Z5621 u43 43) u107 107) u117 117),Z869,Z869⟩,⟨Z1877,Z6374,Z1877,Z1877⟩,⟨Z3107,(R Z7774 u116 116),Z3107,Z3107⟩,(R (R (R Z4873 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5267 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5717 u43 43) u107 107) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2282,(R Z6869 u104 104),Z2282,Z2282⟩,Z3663⟩,⟨⟨(R u7 Z339 7),(R (R Z5384 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5799 u43 43) u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2623,(R (R Z7357 u28 28) u104 104),Z2623,Z2623⟩,(R Z4440 u109 109)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1760,Z5962,Z1760,Z1760⟩,⟨Z2888,(R (R Z7595 u28 28) u116 116),Z2888,Z2888⟩,(R Z4745 u76 76)⟩,⟨⟨Z909,(R Z5639 u117 117),Z909,Z909⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6486 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z3322,(R Z7823 u104 104),Z3322,Z3322⟩,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5291 u109 109) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),Z5741,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2411,(R Z6944 u116 116),Z2411,Z2411⟩,Z3824⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5401,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1640,(R (R (R Z5816 u43 43) u107 107) u127 127),Z1640,Z1640⟩,⟨Z2668,Z7443,Z2668,Z2668⟩,(R Z4539 u117 117)⟩,⟨⟨(R u71 Z748 71),(R (R Z5498 u91 91) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1815 u107 107),Z6026,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2946 57),Z7675,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4811 u76 76) u91 91)⟩,⟨⟨(R u84 Z1007 84),(R Z5664 u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1992 7),(R Z6566 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3380,(R (R Z7846 u104 104) u116 116),Z3380,Z3380⟩,(R (R Z4965 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4987 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5670,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z6622 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3390,(R Z7851 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5305,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1215 84),(R Z5748 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6961 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R (R (R Z4014 u43 43) u76 76) u107 107)⟩,⟨⟨(R u74 Z473 74),(R Z5413 u117 117),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5822 u109 109) u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2677,(R (R Z7451 u28 28) u116 116),Z2677,Z2677⟩,(R Z4558 u109 109)⟩,⟨⟨Z771,(R (R Z5504 u91 91) u117 117),Z771,Z771⟩,⟨Z1821,Z6058,Z1821,Z1821⟩,⟨(R u121 Z2953 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5193 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5689 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R Z6726 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3491⟩,⟨⟨Z296,Z5349,Z296,Z296⟩,⟨(R u121 Z1270 121),(R (R Z5767 u109 109) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7007 u116 116),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z4264⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5449 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1712,Z5841,Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z7484 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4614 u43 43) u107 107)⟩,⟨⟨(R Z810 u76 76),(R Z5607 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1837,Z6294,Z1837,Z1837⟩,⟨(R u57 Z3029 57),(R (R Z7749 u28 28) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4859 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5238 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),Z5705,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2255,(R (R Z6846 u28 28) u116 116),Z2255,Z2255⟩,Z3613⟩,⟨⟨(R u71 Z328 71),Z5371,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1431 84),(R Z5788 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7253 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4304⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R Z5468 u91 91),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1746,(R Z5862 u127 127),Z1746,Z1746⟩,⟨Z2857,Z7561,Z2857,Z2857⟩,(R Z4679 u117 117)⟩,⟨⟨(R u84 Z891 84),(R Z5626 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1919 u109 109),(R Z6410 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3204 126),(R Z7803 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4882 u76 76) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5275,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5723 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6878,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3694⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5389 u43 43) u107 107) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1581 93),(R (R Z5804 u43 43) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2656,(R Z7406 u104 104),Z2656,Z2656⟩,Z4476⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7626 u104 104),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R (R (R Z4775 u43 43) u76 76) u107 107)⟩,⟨⟨(R Z940 u20 20),(R (R Z5649 u117 117) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6514 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3351,(R Z7830 u116 116),Z3351,Z3351⟩,(R (R Z4903 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5019,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R Z5674 u43 43) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6650,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3428⟩,⟨⟨Z267,Z5310,Z267,Z267⟩,⟨(R u84 Z1221 84),(R Z5752 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2461,Z6976,Z2461,Z2461⟩,Z4203⟩,⟨⟨(R u74 Z485 74),(R Z5417 u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u1 Z1672 1),(R (R Z5828 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2689 u20 20),Z7465,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4586 u127 127)⟩,⟨⟨Z780,(R (R Z5508 u91 91) u127 127),Z780,Z780⟩,⟨Z1825,(R Z6082 u104 104),Z1825,Z1825⟩,⟨(R u121 Z2961 121),Z7729,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4840 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5199 u43 43) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5693,Z1105,Z1105⟩,⟨Z2136,(R Z6777 u116 116),Z2136,Z2136⟩,Z3503⟩,⟨⟨(R u7 Z310 7),(R Z5355 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1288,(R Z5775 u117 117),Z1288,Z1288⟩,⟨(R u57 Z2515 57),(R Z7022 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨Z553,(R (R Z5453 u91 91) u127 127),Z553,Z553⟩,⟨Z1726,(R (R Z5849 u117 117) u127 127),Z1726,Z1726⟩,⟨Z2825,(R Z7502 u28 28),Z2825,Z2825⟩,(R (R (R Z4620 u43 43) u107 107) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5613 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1853,Z6314,Z1853,Z1853⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7755 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5249 u43 43) u107 107),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1137 7),(R Z5709 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,(R Z6858 u104 104),Z2259,Z2259⟩,Z3641⟩,⟨⟨(R u71 Z332 71),Z5375,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R (R (R Z5792 u43 43) u107 107) u109 109) u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2610 u116 116),(R Z7267 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R (R Z4334 u43 43) u91 91) u107 107)⟩,⟨⟨(R u74 Z679 74),(R (R Z5472 u91 91) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1752,(R Z5867 u127 127),Z1752,Z1752⟩,⟨(R Z2874 u117 117),(R Z7588 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4711 u117 117)⟩,⟨⟨Z899,(R Z5630 u109 109),Z899,Z899⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6430 u104 104),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7809 u104 104),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,(R Z4886 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z5282 u43 43) u107 107),Z163,Z163⟩,⟨(R u71 Z1174 71),(R Z5729 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6909,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3756⟩,⟨⟨(R u71 Z365 71),(R Z5394 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1614,(R (R Z5809 u43 43) u107 107),Z1614,Z1614⟩,⟨(R Z2660 u116 116),(R Z7418 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4494⟩,⟨⟨(R u71 Z733 71),(R Z5488 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1791 u43 43),Z5998,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7632 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4800 u76 76) u91 91)⟩,⟨⟨(R Z969 u91 91),(R (R Z5654 u43 43) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6538 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3357,Z7837,Z3357,Z3357⟩,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5028 u43 43) u107 107) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1060 93),(R (R Z5678 u43 43) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2044,(R (R Z6682 u104 104) u116 116),Z2044,Z2044⟩,Z3447⟩,⟨⟨Z271,(R (R Z5319 u91 91) u109 109),Z271,Z271⟩,⟨(R u84 Z1226 84),(R (R Z5756 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6982 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4232⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z5436 u91 91),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5832 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z7470,Z2735,Z2735⟩,(R (R Z4600 u43 43) u107 107)⟩,⟨⟨Z798,Z5596,Z798,Z798⟩,⟨Z1829,Z6178,Z1829,Z1829⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7735 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4846 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5210 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R Z5697 u127 127),Z1112,Z1112⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z6791 u116 116),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3524⟩,⟨⟨(R u71 Z319 71),Z5360,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z5780,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2542 121),(R Z7034 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4284 u109 109)⟩,⟨⟨Z599,(R Z5459 u91 91),Z599,Z599⟩,⟨Z1735,(R Z5853 u117 117),Z1735,Z1735⟩,⟨Z2830,Z7516,Z2830,Z2830⟩,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z5618 u43 43) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6354,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7762 u28 28) u104 104),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R (R (R Z4869 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5257 u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1145 7),Z5714,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2264 u43 43),(R Z6864 u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3647⟩,⟨⟨(R u7 Z336 7),(R Z5381 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5796 u43 43) u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2614,(R Z7292 u116 116),Z2614,Z2614⟩,(R (R Z4434 u43 43) u107 107)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5476 u43 43) u91 91) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1757,(R (R Z5871 u117 117) u127 127),Z1757,Z1757⟩,⟨Z2878,(R (R Z7592 u28 28) u104 104),Z2878,Z2878⟩,(R (R Z4736 u76 76) u91 91)⟩,⟨⟨(R u84 Z905 84),(R Z5634 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1931,Z6446,Z1931,Z1931⟩,⟨Z3317,(R Z7817 u116 116),Z3317,Z3317⟩,(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5288 u109 109) u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1198,Z5736,Z1198,Z1198⟩,⟨Z2401,Z6939,Z2401,Z2401⟩,Z3799⟩,⟨⟨(R u1 Z398 1),Z5398,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z5813 u43 43) u107 107) u117 117) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2664 u116 116),Z7437,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4526⟩,⟨⟨(R u71 Z742 71),(R (R Z5493 u91 91) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1803,Z6014,Z1803,Z1803⟩,⟨(R u57 Z2940 57),Z7659,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4807 u76 76) u91 91)⟩,⟨⟨(R u84 Z1001 84),Z5661,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1986 7),(R Z6554 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3375,(R Z7843 u104 104),Z3375,Z3375⟩,(R Z4960 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5041 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5683 u109 109) u117 117),Z1079,Z1079⟩,⟨Z2054,(R Z6710 u116 116),Z2054,Z2054⟩,Z3472⟩,⟨⟨Z292,Z5342,Z292,Z292⟩,⟨Z1235,(R (R (R Z5760 u43 43) u107 107) u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6995 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z4246⟩,⟨⟨Z514,(R Z5443 u91 91),Z514,Z514⟩,⟨(R u65 Z1701 65),(R (R Z5836 u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7480 u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R (R Z4607 u43 43) u107 107) u117 117)⟩,⟨⟨(R Z805 u76 76),Z5601,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1833,(R Z6214 u104 104),Z1833,Z1833⟩,⟨Z3018,(R Z7741 u28 28),Z3018,Z3018⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5217 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),(R Z5701 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u110 110),(R Z6840 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3548⟩,⟨⟨(R u71 Z324 71),(R Z5365 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1336 u94 94),(R Z5784 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2576,(R Z7248 u28 28),Z2576,Z2576⟩,Z4294⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1740,(R Z5858 u117 117),Z1740,Z1740⟩,⟨Z2839,Z7539,Z2839,Z2839⟩,(R Z4658 u117 117)⟩,⟨⟨Z882,(R (R Z5622 u43 43) u107 107),Z882,Z882⟩,⟨Z1879,(R Z6382 u104 104),Z1879,Z1879⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7789 u104 104) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R (R Z4874 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5268 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5718 u43 43) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2285,(R Z6872 u116 116),Z2285,Z2285⟩,Z3670⟩,⟨⟨(R u7 Z340 7),(R (R Z5385 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R (R Z5800 u43 43) u107 107),Z1553,Z1553⟩,⟨Z2632,(R Z7372 u104 104),Z2632,Z2632⟩,Z4447⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5480 u43 43) u91 91) u107 107) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1761,Z5966,Z1761,Z1761⟩,⟨Z2897,(R Z7596 u28 28),Z2897,Z2897⟩,(R Z4746 u76 76)⟩,⟨⟨Z910,Z5641,Z910,Z910⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6494 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3325,(R (R Z7825 u104 104) u116 116),Z3325,Z3325⟩,(R (R Z4897 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5294 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u20 20),(R Z5743 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6949 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3854⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5402 u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1649,(R Z5817 u109 109),Z1649,Z1649⟩,⟨Z2669,(R Z7444 u28 28),Z2669,Z2669⟩,Z4543⟩,⟨⟨(R u71 Z749 71),(R (R Z5499 u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u107 107),Z6034,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2947 57),(R Z7676 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4827 u76 76)⟩,⟨⟨(R u84 Z1008 84),Z5665,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1993 7),(R Z6594 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,(R Z7847 u104 104),Z3382,Z3382⟩,(R (R Z4982 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22824 ok22824)
