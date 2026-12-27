import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s40109 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362793995) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 8412634130898297126964) (lf 2080595991) (lf 2080595991)) (node (lf 12819308705) (lf 1130534358420930582) (lf 12819308705) (lf 12819308705)) (node (lf 7181475939) (lf 8781343810401557757964) (lf 7181475939) (lf 7181475939))) (node (node (lf 42333143932933) (lf 119855827992666) (lf 42333143932933) (lf 42333143932933)) (node (lf 10773132750418740527108) (lf 131948912394294) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973352517) (lf 1130512369530224682) (lf 5973352517) (lf 5973352517)) (node (lf 15906676909) (lf 6272631657866327261206) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 8855392002071987912728) (lf 10403111059) (lf 10403111059)) (node (lf 26941055082509) (lf 8855473099850629562452) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 138003608223824) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 972878685588357156) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349911) (lf 1116978477548781596) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840803) (lf 1103512759717183496) (lf 3959840803) (lf 3959840803)) (node (lf 66526426865689) (lf 765686708812726280) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 108863999836230) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 1080958476085461003) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104918) (lf 1026919678201331764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 1130534358689366042) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 101164465848332) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918828892453732493) (lf 1117018059967332363) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8412526040113556504708) (lf 8486511182484352008250) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 1130525564072607792) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235982) (lf 7969885235038023893014) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 83417800140907063963435012) (lf 7527046286976412385308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062946280693858444) (lf 1117012562409242714) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 828739306377019400) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284696) (lf 882796791798988838) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7969822190145161560200) (lf 8264979109117012951084) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1098979476296319140) (lf 1130512367516958732) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 7305793433487435923464) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 891817186803892286) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 102258474139655) (lf 9463472261) (lf 9463472261)) (node (lf 10805813401) (lf 1116994970222805046) (lf 10805813401) (lf 10805813401)) (node (lf 6778626117) (lf 1130496975964553252) (lf 6778626117) (lf 6778626117)) (node (lf 4353927054535982596134) (lf 675621314945531924) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1433759) (lf 702645111867277336) (lf 1433759) (lf 1433759)) (node (lf 12416589989) (lf 954875278302806092) (lf 12416589989) (lf 12416589989)) (node (lf 44535388872717) (lf 138004682702958) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 7305793443383040573466) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117110136283269) (lf 1008892084880850972) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 1117018059967381604) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 675614716265152520) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449862207) (lf 882798992432857130) (lf 7449862207) (lf 7449862207))) (node (node (lf 102815008776339) (lf 8265123224305089069100) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515673) (lf 1103478675661520916) (lf 1515673) (lf 1515673)) (node (lf 1826911) (lf 999873890375827464) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 909835983359918150) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 112159246598220) (lf 1237127) (lf 1237127)) (node (lf 11208532131) (lf 1035947767908483126) (lf 11208532131) (lf 11208532131)) (node (lf 6912860231) (lf 138001058676774) (lf 6912860231) (lf 6912860231)) (node (lf 8121032807) (lf 792714903646765076) (lf 8121032807) (lf 8121032807))) (node (node (lf 10805715085) (lf 837753097467379736) (lf 10805715085) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 1080976068272013388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1130534361507938372) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 891800692518862880) (lf 2007219) (lf 2007219))) (node (node (lf 711652314142883974) (lf 954848890023739420) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686383) (lf 1103478674856214536) (lf 16174686383) (lf 16174686383)) (node (lf 16577716423) (lf 720650714149552136) (lf 16577716423) (lf 16577716423)) (node (lf 3252619) (lf 7305793455477668479024) (lf 3252619) (lf 3252619))) (node (node (lf 15944663597068) (lf 1116987273641803820) (lf 15944663597068) (lf 15944663597068)) (node (lf 1126004372998078634) (lf 1130488178931875862) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 999917871512141912) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 1035911486239457304) (lf 286727) (lf 286727)) (node (lf 6375596055) (lf 8265096207105371308084) (lf 6375596055) (lf 6375596055)) (node (lf 17248542881) (lf 1130496975293464602) (lf 17248542881) (lf 17248542881)) (node (lf 15504023779) (lf 7453232280287582666764) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 1117012562409111563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369281699) (lf 8265060181606887161914) (lf 15369281699) (lf 15369281699)) (node (lf 5973254153) (lf 1130522265135022122) (lf 5973254153) (lf 5973254153)) (node (lf 62129856929895) (lf 747680006884605974) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 1008889886529028120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26391299260428) (lf 9150666041026793046100) (lf 26391299260428) (lf 26391299260428)) (node (lf 7583965261) (lf 138004682096720) (lf 7583965261) (lf 7583965261)) (node (lf 974951) (lf 882795692287361060) (lf 974951) (lf 974951))) (node (node (lf 101715631349909) (lf 8412526040109193527340) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170899) (lf 1130485979237498892) (lf 12148170899) (lf 12148170899)) (node (lf 8120901657) (lf 792708306576998408) (lf 8120901657) (lf 8120901657)) (node (lf 3195157) (lf 111063023091786) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 954862086109429812) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 8855473082258443518004) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 1130500274231050272) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 7453376395475658784780) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385035) (lf 1117019159478976519) (lf 385035) (lf 385035)) (node (lf 10847144912193109417990) (lf 1026922976736215098) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 138001461477438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 972859988790345750) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 99516339626131) (lf 774704904928591900) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 8855464099248444571744) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 630578719991365640) (lf 1728707) (lf 1728707)) (node (lf 1153058410180837560) (lf 972868784883367974) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 50031738740763) (lf 8265060173910305767468) (lf 50031738740763) (lf 50031738740763)) (node (lf 1098979476296204436) (lf 1130522263121756172) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 50033349713947) (lf 8191237149027105013768) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211553) (lf 972881980096708670) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 136347495350283) (lf 10000375941) (lf 10000375941)) (node (lf 15100813469) (lf 1026932871938015286) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311491) (lf 1130507971080994852) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 720657309608706068) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 7822194189957278826520) (lf 1187857) (lf 1187857)) (node (lf 828759099600830600) (lf 9150566957436944203852) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 43985633050636) (lf 138001460625470) (lf 43985633050636) (lf 43985633050636)) (node (lf 140753663525040) (lf 84669375315994) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 7822230218758660702340) (lf 1116978477548355612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 9150666050922397696102) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 6125012661583527231496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7382745150) (lf 909820588586516522) (lf 7382745150) (lf 7382745150))) (node (node (lf 837756402579759250) (lf 8486511174787770613804) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 1103486372243030036) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 972852293282758664) (lf 6376087631) (lf 6376087631)) (node (lf 3211569) (lf 1071965570347958342) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1677860873) (lf 1117004865827602443) (lf 1677860873) (lf 1677860873)) (node (lf 11476983971) (lf 1026943867054456886) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1130514568285077542) (lf 15503843527) (lf 15503843527)) (node (lf 8121098345) (lf 101165002522644) (lf 8121098345) (lf 8121098345))) (node (node (lf 11879587985) (lf 8264979098121896673304) (lf 11879587985) (lf 11879587985)) (node (lf 102816082665643) (lf 981901274113589332) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 1130522267014070342) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 999887084515360800) (lf 2023603) (lf 2023603))) (node (node (lf 48929945346069) (lf 8412724189696705167388) (lf 48929945346069) (lf 48929945346069)) (node (lf 16174686381) (lf 1130507969201946632) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621060294) (lf 7010501413119470108680) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3178761) (lf 891809490222497840) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 981883680853508148) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 1130496975025029142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332622835744) (lf 7969660049559096819724) (lf 53332622835744) (lf 53332622835744)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 1035913683047514123) (lf 286739) (lf 286739)) (node (lf 12819112095) (lf 9150539922645040398388) (lf 12819112095) (lf 12819112095)) (node (lf 17248428193) (lf 1130511268944838682) (lf 17248428193) (lf 17248428193)) (node (lf 15504007331) (lf 7305676342096147333132) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 1035951066443415563) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185285) (lf 8412670162993851039802) (lf 11611185285) (lf 11611185285)) (node (lf 7047094281) (lf 1130534359763107882) (lf 7047094281) (lf 7047094281)) (node (lf 7584211023) (lf 972878684648833046) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801122323) (lf 1026904285038542872) (lf 46732801122323) (lf 46732801122323)) (node (lf 130303739125901) (lf 9150593986731289870426) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461298487312) (lf 138003608305758) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040055) (lf 972867685371740196) (lf 2040055) (lf 2040055))) (node (node (lf 119309428007061) (lf 954857684640120876) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 1130493675819008012) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 891813890416492552) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 12348883024) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 1026919677798285323) (lf 872488965) (lf 872488965)) (node (lf 10625756950164884619280) (lf 9150666023434607001652) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161600707) (lf 1130514567882424352) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 8191264172823892541452) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044590002182) (lf 131948912394251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503581351) (lf 8855473085556978401338) (lf 15503581351) (lf 15503581351)) (node (lf 981897982156300482) (lf 138002266783818) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856716849) (lf 828750302701420570) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339658901) (lf 7822230220953321111580) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 9150621011627589025888) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 7305577260705321746440) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 972868785957175334) (lf 2056429) (lf 2056429))) (node (node (lf 85232590957989897477251082) (lf 8855355984270085161004) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 531458844581576742) (lf 1130534357749841932) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033282596890) (lf 891787498379329544) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227941) (lf 891820485338775620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 102261695397895) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 1117004865827602486) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907840311429) (lf 134701180911652) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 828752501322055700) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957261) (lf 8855211858086892765208) (lf 5435957261) (lf 5435957261)) (node (lf 101166882275464) (lf 9150593979034708475980) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886822541) (lf 1130534361105285182) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 891813892027105312) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 837755299711893532) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672337) (lf 1130484879457419272) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564352199) (lf 693629114774667272) (lf 14564352199) (lf 14564352199)) (node (lf 17248952545) (lf 972870984980430890) (lf 17248952545) (lf 17248952545))) (node (node (lf 981886983952621714) (lf 8486529189186280128556) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 32439015923739) (lf 1130512368053829652) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 5682263784414951669772) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244351) (lf 111057654382666) (lf 3244351) (lf 3244351)))) (node (node (node (lf 684626317392527492) (lf 1035944469373550603) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15235113123) (lf 1117015860944044086) (lf 15235113123) (lf 15235113123)) (node (lf 7047012421) (lf 134701315325990) (lf 7047012421) (lf 7047012421)) (node (lf 60480320979018) (lf 891794095449096212) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1812111379) (lf 8486421091800106762264) (lf 1812111379) (lf 1812111379)) (node (lf 95669055742114) (lf 1008922871877861460) (lf 95669055742114) (lf 95669055742114)) (node (lf 7449862223) (lf 1130534361642156102) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 9150593952646429409308) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450129) (lf 1130512367248523272) (lf 1450129) (lf 1450129)) (node (lf 1108007568620961942) (lf 7305658325498614562824) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3293449) (lf 8781623053369664536624) (lf 3293449) (lf 3293449))) (node (node (lf 87971467575436) (lf 98963160481844) (lf 87971467575436) (lf 87971467575436)) (node (lf 4228341791) (lf 1130511268676403222) (lf 4228341791) (lf 4228341791)) (node (lf 141302345441441) (lf 6051207673089068548108) (lf 141302345441441) (lf 141302345441441)) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 954857684640038923) (lf 1106053) (lf 1106053)) (node (lf 14966579355) (lf 1008905279691817012) (lf 14966579355) (lf 14966579355)) (node (lf 140750240481440) (lf 137999044706330) (lf 140750240481440) (lf 140750240481440)) (node (lf 57181383442500) (lf 792710505600253964) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 112711552966797) (lf 1117015860944044043) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369281669) (lf 981886980462428218) (lf 15369281669) (lf 15369281669)) (node (lf 58829174317131) (lf 1130514568956166192) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960495) (lf 882787995705966614) (lf 7449960495) (lf 7449960495))) (node (node (lf 29139004465157) (lf 9150620972045170425880) (lf 29139004465157) (lf 29139004465157)) (node (lf 792728653582860428) (lf 1035947768177016922) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 5460866824533992112136) (lf 5704933395) (lf 5704933395)) (node (lf 8121139304) (lf 101166210482214) (lf 8121139304) (lf 8121139304))) (node (node (lf 6789122479188201341064) (lf 94565113970732) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557064724) (lf 1103478675124649996) (lf 3557064724) (lf 3557064724)) (node (lf 123709622493337) (lf 999900281473581064) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326231) (lf 130854232637544) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 1080962874132037643) (lf 1409392645) (lf 1409392645)) (node (lf 10805829785) (lf 1026922976333217846) (lf 10805829785) (lf 10805829785)) (node (lf 8338874188302428700867) (lf 137999447556128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391780423) (lf 1071933684510752780) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695889) (lf 1117024657037197323) (lf 1695889) (lf 1695889)) (node (lf 11208532105) (lf 9150666026733141884986) (lf 11208532105) (lf 11208532105)) (node (lf 119860593516738) (lf 138003206307928) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129789599792) (lf 7305676349792728727578) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 117110136316053) (lf 810733701947621404) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 1035953265735155812) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547348) (lf 6051207670890045292552) (lf 48384216547348) (lf 48384216547348)) (node (lf 140754267570412) (lf 101166478917674) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 120407194837147) (lf 8486457131592242069548) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 1103472078591655956) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868826) (lf 909801896888844296) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260711) (lf 107759119499332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 1116994970222805003) (lf 188423) (lf 188423)) (node (lf 2886000675) (lf 116555346772022) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 137999715991588) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243941) (lf 6494019607249497178132) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 8486313005409049673752) (lf 3288604689) (lf 3288604689)) (node (lf 58827026571307) (lf 9150611993433217990732) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 138001863278660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 7305793446681575456800) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856673923078) (lf 918820093004709916) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1369155862660497424) (lf 1103472077786349576) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14967054487) (lf 7010483398720960593928) (lf 14967054487) (lf 14967054487)) (node (lf 3187075) (lf 972878686393663536) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1035922479409578028) (lf 15944730714125) (lf 15944730714125)) (node (lf 32438948806682) (lf 1130525562193559572) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967070879) (lf 6272559594774731063308) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 1071975465952673872) (lf 3162439) (lf 3162439)))) (node (node (node (lf 614411) (lf 1008926172358901850) (lf 614411) (lf 614411)) (node (lf 55528357404707) (lf 1117018059967332406) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436399625) (lf 1130500274902138922) (lf 5436399625) (lf 5436399625)) (node (lf 16175177957) (lf 1071938082557460500) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 8265096191712208519192) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 1026937270387376212) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 134703731245130) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 765702103586127908) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 1035913683316555804) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466419) (lf 1130522262853320712) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 6494019600652427411464) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 104465953521726) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 837768493851426868) (lf 2214846491) (lf 2214846491)) (node (lf 12819325103) (lf 1130522263792844822) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668512) (lf 6272586616372495335436) (lf 140752589668512) (lf 140752589668512)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 918817895927611416) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 8486421107193269551156) (lf 4228112411) (lf 4228112411)) (node (lf 17248542905) (lf 1130491477735243802) (lf 17248542905) (lf 17248542905)) (node (lf 7181492323) (lf 828750301761896460) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217805837) (lf 1080983766396960858) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773348923200854310916) (lf 136347495776310) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047094341) (lf 1130514568553513002) (lf 7047094341) (lf 7047094341)) (node (lf 15906480301) (lf 6493992586751244533782) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 9150539907251877609496) (lf 12013723795) (lf 12013723795)) (node (lf 26391299309604) (lf 9150621005030519259220) (lf 26391299309604) (lf 26391299309604)) (node (lf 6510223439) (lf 16442523728) (lf 6510223439) (lf 6510223439)) (node (lf 991351) (lf 101166076461092) (lf 991351) (lf 991351))) (node (node (lf 119307817394327) (lf 9150666010240467468316) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840787) (lf 1130534357481406472) (lf 3959840787) (lf 3959840787)) (node (lf 8120967257) (lf 828759097586614280) (lf 8120967257) (lf 8120967257)) (node (lf 3260687) (lf 972886383511928902) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 1116987274648551468) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 8855464075059188760628) (lf 1318945) (lf 1318945)) (node (lf 5570650179) (lf 1130493677161185312) (lf 5570650179) (lf 5570650179)) (node (lf 130307497435301) (lf 1071957875780075532) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918828892453707908) (lf 126450951569419) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1368103) (lf 1008908578226700346) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 134701986414640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235950) (lf 8191246163922941165590) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657363) (lf 7822194192156302082076) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 9150666044325327929434) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 7231754255613330292744) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 8191237165519779430438) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 837764095804915756) (lf 1269787) (lf 1269787)) (node (lf 1098979476296319124) (lf 1130514566540247052) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232909905995) (lf 7453367386077380771848) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 972881979022901310) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000343173) (lf 126450682740747) (lf 10000343173) (lf 10000343173)) (node (lf 123705863938201) (lf 954875276826345526) (lf 123705863938201) (lf 123705863938201)) (node (lf 6778691653) (lf 1103478676735262756) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526567) (lf 828747003763834900) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695903) (lf 8855139800492854706200) (lf 1695903) (lf 1695903)) (node (lf 11879620745) (lf 8855392030659290234956) (lf 11879620745) (lf 11879620745)) (node (lf 43985633099844) (lf 1130511271360757822) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507124990128) (lf 891797393983979546) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6641530511650192507012) (lf 1026906483658768412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 9150666049822886068324) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 675614717875765256) (lf 119311307415701) (lf 119311307415701)) (node (lf 7919747166) (lf 7453376411968333201450) (lf 7919747166) (lf 7919747166))) (node (node (lf 120407194820755) (lf 981879283881033772) (lf 120407194820755) (lf 120407194820755)) (node (lf 2039993) (lf 1130500273425743892) (lf 2039993) (lf 2039993)) (node (lf 6510338139) (lf 74773770665992) (lf 6510338139) (lf 6510338139)) (node (lf 3260715) (lf 972886377069412422) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 112157300195339) (lf 1368199) (lf 1368199)) (node (lf 11476967587) (lf 119853881704502) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 1130507971215212582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 882806691967041556) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 1035911484024471576) (lf 11879456909) (lf 11879456909)) (node (lf 90068884478223274941366282) (lf 1117004865827848268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1130514570432561222) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 7969885240535582031904) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 8855392004271011168284) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 1130500272620437512) (lf 16174686383) (lf 16174686383)) (node (lf 14966907031) (lf 6125057697579801018376) (lf 14966907031) (lf 14966907031)) (node (lf 3260675) (lf 882802289357127728) (lf 3260675) (lf 3260675))) (node (node (lf 17594132365324) (lf 9150666019036560490540) (lf 17594132365324) (lf 17594132365324)) (node (lf 1126004372998078618) (lf 1130491477466808342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287299617) (lf 7305577262904345001996) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 1071975465952804952) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 1035911484024225803) (lf 548871) (lf 548871)) (node (lf 6375858207) (lf 8412670159695316156468) (lf 6375858207) (lf 6375858207)) (node (lf 12416589985) (lf 1130500273828397082) (lf 12416589985) (lf 12416589985)) (node (lf 15369789635) (lf 747674509326467084) (lf 15369789635) (lf 15369789635))) (node (node (lf 86321394720901) (lf 1026943869403299936) (lf 86321394720901) (lf 86321394720901)) (node (lf 125905692565667) (lf 918836585679126586) (lf 125905692565667) (lf 125905692565667)) (node (lf 7046995977) (lf 1130525563669954602) (lf 7046995977) (lf 7046995977)) (node (lf 7584211051) (lf 6494019608349008805910) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 8855446045267516456984) (lf 1220629) (lf 1220629)) (node (lf 97318390292645) (lf 8486511200076538052698) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 1130525566756962392) (lf 62128917192781) (lf 62128917192781)) (node (lf 974903) (lf 891802891542118436) (lf 974903) (lf 974903))) (node (node (lf 119307817394325) (lf 810742498040643628) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824099) (lf 1130488178260787212) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 7969786148149640167432) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 111063023288394) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 981883680853491723) (lf 1597603) (lf 1597603)) (node (lf 10625473221738958618640) (lf 9150620987438333214772) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161584323) (lf 138001058627616) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 891789697402585100) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647179) (lf 1117019160485757030) (lf 647179) (lf 647179)) (node (lf 88859811120685952352403462) (lf 8855464078357723643962) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 134703329247300) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 82470352060438) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 9150359765465805717532) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 9150612004428334268512) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 7969624018563054534664) (lf 1728659) (lf 1728659)) (node (lf 2056411) (lf 999890383050244134) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707987) (lf 8412634126500250615852) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 1130525561656688652) (lf 34638307680295) (lf 34638307680295)) (node (lf 51683154083914) (lf 882780300735184904) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244321) (lf 891820483728162884) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 981886982408585274) (lf 11074117765) (lf 11074117765)) (node (lf 10805780625) (lf 1035940071326974006) (lf 10805780625) (lf 10805780625)) (node (lf 125908377182403) (lf 1130511269615927332) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 720657311219318804) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 8264916047727113371672) (lf 1140957193) (lf 1140957193)) (node (lf 101166882275492) (lf 8486511192379956658252) (lf 101166882275492) (lf 101166882275492)) (node (lf 130305886871749) (lf 1130522266477199422) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 972862188887408666) (lf 974947) (lf 974947))) (node (node (lf 7822230220957683957892) (lf 7527109337371195686940) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 1117024657037197418) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 828747002958528520) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018097) (lf 8191264189316566958122) (lf 17249018097) (lf 17249018097))) (node (node (lf 981871590655615122) (lf 1008900881645305900) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576115755) (lf 1130507970007253012) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913153249393756454942) (lf 999873891047030792) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 8191327255104513048646) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 1008922873824018516) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013854883) (lf 1035951066443415606) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 137999850012710) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 972878684514615316) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 792721505079361672) (lf 837753100688637976) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 102815948431523) (lf 9150566961834990714964) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1130525565549002822) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 87967910199328) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768329) (lf 8486511165991677591580) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879686289) (lf 1103489669972656136) (lf 11879686289) (lf 11879686289)) (node (lf 999917878626533526) (lf 7231862342004387381256) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3211529) (lf 972874282441506864) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 1008905279020384308) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 1130500273559961622) (lf 1564735) (lf 1564735)) (node (lf 53332220182560) (lf 8191020978444014092300) (lf 53332220182560) (lf 53332220182560)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 1116978478555529244) (lf 548883) (lf 548883)) (node (lf 14966595743) (lf 8265123228703135580212) (lf 14966595743) (lf 14966595743)) (node (lf 104465954111648) (lf 1130512368456482842) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876069) (lf 7453250294686092181516) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 1080987064931844192) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369347237) (lf 9150539925943575281722) (lf 15369347237) (lf 15369347237)) (node (lf 7047159817) (lf 138001058758704) (lf 7047159817) (lf 7047159817)) (node (lf 7449960551) (lf 101165136936982) (lf 7449960551) (lf 7449960551))) (node (node (lf 29139004497941) (lf 8855464059666025971736) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390243469) (lf 8486529214475047567450) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130534363252768862) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 90166933454884) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349897) (lf 1008900880973873196) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557179428) (lf 1130494775330652172) (lf 3557179428) (lf 3557179428)) (node (lf 15101272217) (lf 909828288926007304) (lf 15101272217) (lf 15101272217)) (node (lf 3227927) (lf 130854232637520) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 1035926877187244043) (lf 1409359877) (lf 1409359877)) (node (lf 88521357631641) (lf 918836583665713206) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235342531) (lf 137999447359520) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 909804097522712588) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 136347495776263) (lf 1187975) (lf 1187975)) (node (lf 1035923583015338118) (lf 9150620990736868098106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263389532354) (lf 16443179088) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129454063665) (lf 6272631660065350516762) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108525703317) (lf 8264952078723155656732) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 1080987063388291168) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 666607517010395144) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 828759099868315690) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897410068490) (lf 9150503889449974857772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 531458844581576726) (lf 1130485979774369812) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122610245066907) (lf 7969885227341442498568) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 909834883848290372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 102263641948218) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 1008922871206674486) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 137999715794980) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 7453223277486374420500) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731785) (lf 9150359763266782461976) (lf 2214731785) (lf 2214731785)) (node (lf 101166882259080) (lf 8486529206778466173004) (lf 101166882259080) (lf 101166882259080)) (node (lf 129756131049668) (lf 1103490773510832196) (lf 129756131049668) (lf 129756131049668)) (node (lf 811059) (lf 101165807829024) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 9150422815860589019164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1369121227842879504) (lf 1130485978969063432) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14564352151) (lf 7969687068957837836296) (lf 14564352151) (lf 14564352151)) (node (lf 2105585) (lf 882806693846089776) (lf 2105585) (lf 2105585))) (node (node (lf 1286173) (lf 1026915280154820652) (lf 1286173) (lf 1286173)) (node (lf 34088820293674) (lf 1130514567077117972) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321423) (lf 5903624713299868942348) (lf 15101321423) (lf 15101321423)) (node (lf 3277119) (lf 1071967769371213898) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 1080980467862077524) (lf 106507) (lf 106507)) (node (lf 8338730055520019054755) (lf 1035953265466703926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294601) (lf 137999850209318) (lf 4765294601) (lf 4765294601)) (node (lf 60480320978986) (lf 891794097059708948) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1812127763) (lf 918817893981454360) (lf 1812127763) (lf 1812127763)) (node (lf 102266259734699) (lf 8855446078252865290324) (lf 102266259734699) (lf 102266259734699)) (node (lf 13893198023) (lf 138002265931850) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 828755800930730020) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233365) (lf 8486529180390187106332) (lf 48930482233365) (lf 48930482233365)) (node (lf 1974449) (lf 1130514566271811592) (lf 1974449) (lf 1974449)) (node (lf 1108007568218308758) (lf 747672310303211528) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178765) (lf 882809992917844030) (lf 3178765) (lf 3178765))) (node (node (lf 86321998758028) (lf 1080962874132054068) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228309039) (lf 1130512368188047382) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668568) (lf 6272568601973985820684) (lf 140752589668568) (lf 140752589668568)) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 981879282806915079) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 8855446060660679245876) (lf 12819095703) (lf 12819095703)) (node (lf 140749837828256) (lf 1130522264061280282) (lf 140749837828256) (lf 140749837828256)) (node (lf 57181383442468) (lf 792710507210866700) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 774704907479523460) (lf 1035953265466703883) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125906229502117) (lf 8855419042361449857082) (lf 125906229502117) (lf 125906229502117)) (node (lf 50032947060803) (lf 134701986218032) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 882787997316579350) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190509573) (lf 1116976278525526040) (lf 46731190509573) (lf 46731190509573)) (node (lf 1062946280693907620) (lf 8855473103149164445786) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586627) (lf 6051162634893771505672) (lf 6107586627) (lf 6107586627)) (node (lf 8121139288) (lf 972878685722574886) (lf 8121139288) (lf 8121139288))) (node (node (lf 7969822190145161576596) (lf 1116987273641377836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740181) (lf 1130500272888872972) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762026649) (lf 101164197412872) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162395) (lf 7305793463174249873470) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 1116991671687872519) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954585) (lf 1035930175722176566) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 1130534359092019232) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 972854492306014220) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1302663) (lf 7526974227183351070744) (lf 1302663) (lf 1302663)) (node (lf 12416589991) (lf 8265096220299510841420) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 138003608961118) (lf 1679437) (lf 1679437)) (node (lf 62129386946608) (lf 7453250302382673575962) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 99516339626117) (lf 9150395794262824747036) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702695) (lf 8855473108646722584676) (lf 11879702695) (lf 11879702695)) (node (lf 396363501956268052) (lf 828744803935240200) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 7986864223) (lf 101166479114282) (lf 7986864223) (lf 7986864223))) (node (node (lf 102814874558611) (lf 954857686116761644) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 1103473178103300116) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331803290) (lf 7969903241739952013320) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309863) (lf 972885278631592004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 981896878013235276) (lf 319495) (lf 319495)) (node (lf 3422871587) (lf 1080980466318344246) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276495052932) (lf 1130534359360454692) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 7453250299084138692628) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 810731502924365848) (lf 5436088337) (lf 5436088337)) (node (lf 58826892337187) (lf 1035940071595622476) (lf 58826892337187) (lf 58826892337187)) (node (lf 129756131000460) (lf 1130522266879852612) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056437) (lf 882793493264105504) (lf 2056437) (lf 2056437))) (node (node (lf 10256632915856606773254) (lf 9150503880653881835548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702701) (lf 1130493675550572552) (lf 11879702701) (lf 11879702701)) (node (lf 16577667271) (lf 7231844327605877866504) (lf 16577667271) (lf 16577667271)) (node (lf 3195139) (lf 101166881767472) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 8855473077860397006892) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 134700107366420) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 6493920523659648335884) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211591) (lf 122052770775120) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155085) (lf 1008926169741606923) (lf 1155085) (lf 1155085)) (node (lf 55528894275619) (lf 126450951569462) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047159879) (lf 138001058709546) (lf 7047159879) (lf 7047159879)) (node (lf 16175177933) (lf 6125012669280108625942) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 8412670144302153367576) (lf 10403094675) (lf 10403094675)) (node (lf 26941055131685) (lf 8855464092651374805076) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 138002266128458) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 792723701350400036) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462613) (lf 8855473069064303984668) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691421747) (lf 1130525561388253192) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332377) (lf 7231889363602151653384) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293453) (lf 891820490707484740) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 9150422829054728552500) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 1130525562327777302) (lf 12819325087) (lf 12819325087)) (node (lf 140752589619360) (lf 828747003226963980) (lf 140752589619360) (lf 140752589619360)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 1008889888475185176) (lf 286725) (lf 286725)) (node (lf 6375596059) (lf 918833287144243252) (lf 6375596059) (lf 6375596059)) (node (lf 12819243169) (lf 1130493676758532122) (lf 12819243169) (lf 12819243169)) (node (lf 7181459523) (lf 738667311682322444) (lf 7181459523) (lf 7181459523))) (node (node (lf 80999653353768227677749252) (lf 1117012562409111559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185315) (lf 1117024657037197366) (lf 11611185315) (lf 11611185315)) (node (lf 5436383241) (lf 134701583564842) (lf 5436383241) (lf 5436383241)) (node (lf 1080994217999302828) (lf 828752501456273430) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013756563) (lf 9150566928849641881624) (lf 12013756563) (lf 12013756563)) (node (lf 26391299309580) (lf 1080980466318524500) (lf 26391299309580) (lf 26391299309580)) (node (lf 7583965263) (lf 16845176912) (lf 7583965263) (lf 7583965263)) (node (lf 8121147495) (lf 1071957877390688292) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507017) (lf 7527082324569524437036) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550840499) (lf 1103463281961631756) (lf 12550840499) (lf 12550840499)) (node (lf 6510288921) (lf 7231916385199915925512) (lf 6510288921) (lf 6510288921)) (node (lf 3293455) (lf 999907981276201030) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 1116987273641295883) (lf 1597575) (lf 1597575)) (node (lf 53328528793629) (lf 9150611980239078457396) (lf 53328528793629) (lf 53328528793629)) (node (lf 6644392003) (lf 1130494776672829472) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820260036) (lf 7453340366678639755276) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 139275) (lf 1080990363466727526) (lf 139275) (lf 139275)) (node (lf 10846928735012479320070) (lf 8855446063959214129210) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 138000521297968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436039342) (lf 891795196571336726) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 99516071190675) (lf 8264916049926136627228) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 8486529217773582450784) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 7305541231908302716936) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812229816) (lf 891803991053746214) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029725442067) (lf 9150422824656682041388) (lf 50029725442067) (lf 50029725442067)) (node (lf 9002839869819446395028) (lf 134699570298892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909905947) (lf 882780299124572168) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326235) (lf 104460584615998) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 7113981963) (lf 11074084997) (lf 11074084997)) (node (lf 10805813393) (lf 981896874993221686) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 1130500274499485732) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 828750302298767380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695919) (lf 9150287705672744402968) (lf 1695919) (lf 1695919)) (node (lf 12416491657) (lf 9150539935839179931724) (lf 12416491657) (lf 12416491657)) (node (lf 43985633099788) (lf 1130512370872401982) (lf 43985633099788) (lf 43985633099788)) (node (lf 1153054011731837104) (lf 891797395594592282) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7822122132367603810436) (lf 1035913683047727132) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 1080990361923174502) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109380) (lf 5903651732698609958920) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7919747134) (lf 891806190077001770) (lf 7919747134) (lf 7919747134))) (node (node (lf 120409073901723) (lf 9150566939844758159404) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 134702523645972) (lf 16711622809) (lf 16711622809)) (node (lf 6510338127) (lf 1071931485487497224) (lf 6510338127) (lf 6510338127)) (node (lf 3309867) (lf 999907975236288582) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 1080976069815566412) (lf 1630343) (lf 1630343)) (node (lf 12013838499) (lf 1080983764853276726) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 1130511269750145062) (lf 13893165251) (lf 13893165251)) (node (lf 7584161893) (lf 891813891221798932) (lf 7584161893) (lf 7584161893))) (node (node (lf 10805715081) (lf 83569997692952) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532267570048622602) (lf 9150666036628746534988) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 134703462613062) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 8191246169420499304480) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768341) (lf 9150539909450900865052) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450157) (lf 134702523547656) (lf 1450157) (lf 1450157)) (node (lf 16577716375) (lf 6272631650169745866760) (lf 16577716375) (lf 16577716375)) (node (lf 3285391) (lf 7969876242132420296752) (lf 3285391) (lf 3285391))) (node (node (lf 88521223397525) (lf 918833285130797108) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004372998013082) (lf 1130493676490096662) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332622901328) (lf 7453151215494289850380) (lf 53332622901328) (lf 53332622901328)) (node (lf 3195211) (lf 1071978764487688286) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 1080947482513244184) (lf 155659) (lf 155659)) (node (lf 10805829787) (lf 954862084163272756) (lf 10805829787) (lf 10805829787)) (node (lf 17248493745) (lf 138001058578458) (lf 17248493745) (lf 17248493745)) (node (lf 15369789603) (lf 828755799320117260) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 1026943867054456843) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229436579) (lf 9150503897146556252218) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159889) (lf 134701583761450) (lf 7047159889) (lf 7047159889)) (node (lf 7584211047) (lf 882806692101259286) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004465171) (lf 9150593950447406153752) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292621) (lf 1008926170412744794) (lf 97318390292621) (lf 97318390292621)) (node (lf 7584096337) (lf 134704670769240) (lf 7584096337) (lf 7584096337)) (node (lf 7986798647) (lf 8191246171619522560036) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094446217) (lf 9150395803058917769260) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824083) (lf 1130491476795719692) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 792708308187611144) (lf 16711885013) (lf 16711885013)) (node (lf 3277077) (lf 118759604551760) (lf 3277077) (lf 3277077)))) (node (node (node (lf 873787397950718084) (lf 1026919677798285319) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046200935750735069642768) (lf 1080962874132480052) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 1130507970812559392) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 891789699013197836) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647175) (lf 1117019159478976523) (lf 647175) (lf 647175)) (node (lf 11745419427) (lf 9150611983537613340730) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 134703463465030) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913489) (lf 1071939182068891670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283283) (lf 810733698457960476) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 1035951066711900256) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 630578721601978376) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 91266445082662) (lf 2056379) (lf 2056379))) (node (node (lf 85231410240267290920763402) (lf 8486421102795223040044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307581975) (lf 134699570495500) (lf 34638307581975) (lf 34638307581975)) (node (lf 51683154083866) (lf 8781532959386884407304) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277089) (lf 7969885260326791331908) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 981886979388424203) (lf 13221601413) (lf 13221601413)) (node (lf 15100813465) (lf 112157300195382) (lf 15100813465) (lf 15100813465)) (node (lf 125908377247941) (lf 1130512369127571492) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 6272631656766815633428) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731789) (lf 8486276976612030644248) (lf 2214731789) (lf 2214731789)) (node (lf 96768164659336) (lf 1008918473831350348) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 1130525565012131902) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 6272631663363885400096) (lf 974931) (lf 974931))) (node (node (lf 7822230220957885309060) (lf 8043618171436002656284) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 1103458883646619656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070629994644) (lf 7010456377123196321800) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17249018081) (lf 999892582073499690) (lf 17249018081) (lf 17249018081))) (node (node (lf 981886983952629915) (lf 8855446056262632734764) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638576115739) (lf 1103489670777962516) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321435) (lf 1071931485487693832) (lf 15101321435) (lf 15101321435)) (node (lf 3260721) (lf 972886378143219782) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10268778629) (lf 1008922871206674443) (lf 10268778629) (lf 10268778629)) (node (lf 15235080355) (lf 123152416636982) (lf 15235080355) (lf 15235080355)) (node (lf 5436399685) (lf 1130522264866586662) (lf 5436399685) (lf 5436399685)) (node (lf 61030076604459) (lf 101165002719252) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 9150422813661565763608) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 8412724220483030745172) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 134703462809670) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 1071944679627030560) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233367) (lf 1008892085552283676) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686381) (lf 1130511267736879112) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621060246) (lf 738665112659066888) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3227913) (lf 96764003221552) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 1026919677798301748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576148527) (lf 138001058545686) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345490649) (lf 666609717644263436) (lf 141302345490649) (lf 141302345490649)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 1116978477548142603) (lf 548899) (lf 548899)) (node (lf 10671579287) (lf 9150566944242804670516) (lf 10671579287) (lf 10671579287)) (node (lf 140750240546992) (lf 1103492969715548186) (lf 140750240546992) (lf 140750240546992)) (node (lf 57731139264549) (lf 765688907835981836) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 112710479093893) (lf 1117015860944044039) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148056197) (lf 8265123232001670463546) (lf 12148056197) (lf 12148056197)) (node (lf 468418346409820168) (lf 1130507971886301232) (lf 468418346409820168) (lf 468418346409820168)) (node (lf 61030076833871) (lf 7305793441184017317910) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46731190542357) (lf 9150611964845915668504) (lf 46731190542357) (lf 46731190542357)) (node (lf 130304007577741) (lf 1026940568922259546) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 134706147213416) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 1071946878650286116) (lf 2039929) (lf 2039929))) (node (node (lf 119307817394313) (lf 1026915279751790636) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557179412) (lf 1103475376589717516) (lf 3557179412) (lf 3557179412)) (node (lf 16711884953) (lf 101164197216264) (lf 16711884953) (lf 16711884953)) (node (lf 3277079) (lf 118759604682840) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 98965107064884) (lf 2483101701) (lf 2483101701)) (node (lf 10805829789) (lf 981886979388424246) (lf 10805829789) (lf 10805829789)) (node (lf 14161633475) (lf 1130525562998865952) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 8781559983183671934988) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 136347495776267) (lf 1302673) (lf 1302673)) (node (lf 11879637157) (lf 1080966172667363386) (lf 11879637157) (lf 11879637157)) (node (lf 119860593524939) (lf 16845832272) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129789796432) (lf 828753601236353050) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 99516071190661) (lf 8412526031313100505116) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468967) (lf 1117015860944126048) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 7969660047360073564168) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 7305703380186586021930) (lf 2105581) (lf 2105581))) (node (node (lf 87421711769747) (lf 8265096202707324796972) (lf 87421711769747) (lf 87421711769747)) (node (lf 531454995955236886) (lf 1130488178797658132) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 122610245001371) (lf 8191246156226359771144) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 972885277557784644) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 102261695397899) (lf 1105927) (lf 1105927)) (node (lf 2617548835) (lf 1026937269984591926) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839618) (lf 1130525563267301412) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720617126) (lf 738671708118220820) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473609) (lf 8264952076524132401176) (lf 3288473609) (lf 3288473609)) (node (lf 1400875) (lf 1026932872340865100) (lf 1400875) (lf 1400875)) (node (lf 112713499443340) (lf 1130512371275055172) (lf 112713499443340) (lf 112713499443340)) (node (lf 679987) (lf 999900283084193824) (lf 679987) (lf 679987))) (node (node (lf 10256524826167014998022) (lf 8412634117704157593628) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124826914795126800) (lf 1130488177992351752) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967054535) (lf 6051252706886319079432) (lf 14967054535) (lf 14967054535)) (node (lf 2105569) (lf 909828291610361904) (lf 2105569) (lf 2105569))) (node (node (lf 18143888236565) (lf 8855464070661142249516) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293658) (lf 137998642053140) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101321375) (lf 6051198665889813790732) (lf 15101321375) (lf 15101321375)) (node (lf 3309887) (lf 972888577166475338) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 1117009264881107028) (lf 221195) (lf 221195)) (node (lf 1351717) (lf 125351439925302) (lf 1351717) (lf 1351717)) (node (lf 5973352519) (lf 1130534359494672422) (lf 5973352519) (lf 5973352519)) (node (lf 60480320782378) (lf 7969903248337021779988) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 3422773267) (lf 8855355973274968883224) (lf 3422773267) (lf 3422773267)) (node (lf 102266125508770) (lf 9150593983432754987092) (lf 102266125508770) (lf 102266125508770)) (node (lf 14966972619) (lf 1130522267282505802) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 765702101975515172) (lf 1728691) (lf 1728691))) (node (node (lf 48929945329673) (lf 1026906484061798428) (lf 48929945329673) (lf 48929945329673)) (node (lf 16174686353) (lf 134699301863432) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 8191102041038283653128) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 104465953325118) (lf 3195149) (lf 3195149))) (node (node (lf 87971467526284) (lf 1116991671687888948) (lf 87971467526284) (lf 87971467526284)) (node (lf 4228309023) (lf 1130514567211335702) (lf 4228309023) (lf 4228309023)) (node (lf 123709958062240) (lf 6493929530858903093260) (lf 123709958062240) (lf 123709958062240)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 94565113888775) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 9150593965840568942644) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 1130525562596212762) (lf 1597507) (lf 1597507)) (node (lf 55531914428452) (lf 101164465651724) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 918820095555379332) (lf 125351439925259) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125905692565637) (lf 9150566947541339553850) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 138000521101360) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 8781532967083465801750) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 9150666008041444212760) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062946280693907596) (lf 9150621008329054142554) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586579) (lf 6272523563778688778248) (lf 6107586579) (lf 6107586579)) (node (lf 8121024600) (lf 101166210678822) (lf 8121024600) (lf 8121024600))) (node (node (lf 7969822186296669536392) (lf 7527109346167288709164) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99517816152213) (lf 138001058463756) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930329) (lf 7305766411889671651336) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195163) (lf 7453376422963449479230) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 1116991672695062580) (lf 2483200005) (lf 2483200005)) (node (lf 15100813471) (lf 102261695397942) (lf 15100813471) (lf 15100813471)) (node (lf 46734412128323) (lf 1130494776941264932) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 6124994653782087483412) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 8412417942723020161048) (lf 1433735) (lf 1433735)) (node (lf 11879637129) (lf 8412670172889455689804) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 16443179112) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107185) (lf 765696604417376282) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525670533) (lf 918820090991263772) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819243183) (lf 9150621013826612281444) (lf 12819243183) (lf 12819243183)) (node (lf 46734747664404) (lf 7231799291609604079624) (lf 46734747664404) (lf 46734747664404)) (node (lf 7986864191) (lf 1071957877793341482) (lf 7986864191) (lf 7986864191))) (node (node (lf 120407060603027) (lf 8855392013067104190508) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 1130494775867523092) (lf 16711622837) (lf 16711622837)) (node (lf 1126020317460381850) (lf 909801898499457032) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162411) (lf 1071964470836527172) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 1008918475777507404) (lf 581639) (lf 581639)) (node (lf 3422904355) (lf 1117009263874179126) (lf 3422904355) (lf 3422904355)) (node (lf 1026937276964839556) (lf 1130496976098770982) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274597) (lf 828759098391920660) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436219409) (lf 8855247886883911794712) (lf 5436219409) (lf 5436219409)) (node (lf 58827831877675) (lf 8855473095452583051340) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1130525565414785092) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 882793494874718240) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 8412670146501176623132) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 1130494775062216712) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564253847) (lf 7305631303900850290696) (lf 14564253847) (lf 14564253847)) (node (lf 3219847) (lf 1071957878195994672) (lf 3219847) (lf 3219847))) (node (node (lf 17594132414484) (lf 9150620983040286703660) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015911211163) (lf 137998642249748) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 1071978764487606352) (lf 3227975) (lf 3227975)))) (node (node (node (lf 24740152582149) (lf 1035947767908483083) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528894341157) (lf 1080990361923141686) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973270537) (lf 1130507971483648042) (lf 5973270537) (lf 5973270537)) (node (lf 16175177901) (lf 720658409120333846) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 8486457120597125791768) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131661) (lf 9150611997831264501844) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 1130534361910591562) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 855785095276511268) (lf 2007253) (lf 2007253))) (node (node (lf 119307280507029) (lf 9150620974244193681436) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959857203) (lf 134699302060040) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 7305676339897124077576) (lf 8120901717) (lf 8120901717)) (node (lf 3162383) (lf 107764488208452) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 7822338320538517733428) (lf 4228128799) (lf 4228128799)) (node (lf 105015844126878) (lf 134700241584150) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (lf 83571943604235))))) (node (node (node (node (node (lf 548869) (lf 1026904286984699928) (lf 548869) (lf 548869)) (node (lf 4228112407) (lf 9150503893848021368884) (lf 4228112407) (lf 4228112407)) (node (lf 17248542897) (lf 1130494776270176282) (lf 17248542897) (lf 17248542897)) (node (lf 7181459491) (lf 7231871351402665394188) (lf 7181459491) (lf 7181459491))) (node (node (lf 81000833945388945089052676) (lf 1117012563415990362) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148056227) (lf 8043699252721969889338) (lf 12148056227) (lf 12148056227)) (node (lf 7047159877) (lf 138000118448170) (lf 7047159877) (lf 7047159877)) (node (lf 1957999) (lf 7231871356900223533078) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 8412724187497681911832) (lf 14161240211) (lf 14161240211)) (node (lf 24741830492172) (lf 1117009263874359380) (lf 24741830492172) (lf 24741830492172)) (node (lf 6510223437) (lf 134706147213392) (lf 6510223437) (lf 6510223437)) (node (lf 8121147447) (lf 7305793448880598712356) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954912905) (lf 7822230229749414133804) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 1130484879725854732) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 7305703361494888349704) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178773) (lf 108864000032838) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 918833285130780683) (lf 1335443) (lf 1335443)) (node (lf 53328528777241) (lf 1035926877456089140) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 1130496975696117792) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 7453367388276404027404) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 253963) (lf 1080990361923141643) (lf 253963) (lf 253963)) (node (lf 10847144907794593103878) (lf 9150593969139103825978) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 1130534360165761072) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 909809593470238742) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108257235091) (lf 8412490002516081475612) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 1026943867457142880) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 7453115184498247565320) (lf 1794259) (lf 1794259)) (node (lf 1121531563521802424) (lf 891803992664358950) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738724379) (lf 7822338316140471222316) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098977826827436180) (lf 137998105182220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 7969876220142187741192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 1071961172301447230) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 136347495350279) (lf 13221568645) (lf 13221568645)) (node (lf 123705863938193) (lf 1008918473160097846) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 138001058660388) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 7231844334202947633172) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 927837191354318982) (lf 7527046284777389129752) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416589961) (lf 981896876067078220) (lf 12416589961) (lf 12416589961)) (node (lf 42336164282380) (lf 1130514569895690302) (lf 42336164282380) (lf 42336164282380)) (node (lf 140753663541424) (lf 972862187813601306) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 7822230220957885309074) (lf 85769020948508) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226791) (lf 1117019159479009382) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109332) (lf 6051225685288554807304) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7919616062) (lf 891806191687614506) (lf 7919616062) (lf 7919616062))) (node (node (lf 120409073868947) (lf 8412724198492798189612) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 138001058529300) (lf 16711622809) (lf 16711622809)) (node (lf 6510338079) (lf 8191327221019652587528) (lf 6510338079) (lf 6510338079)) (node (lf 3178801) (lf 108858631127110) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 1080976068271767563) (lf 1122313) (lf 1122313)) (node (lf 15235063971) (lf 1117012562409111606) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1130512369261789222) (lf 15503777987) (lf 15503777987)) (node (lf 8121032805) (lf 909828289731313684) (lf 8121032805) (lf 8121032805))) (node (node (lf 11879456905) (lf 1116976278525100056) (lf 11879456905) (lf 11879456905)) (node (lf 90068884532267569981440010) (lf 8265123246295321624660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 138001997496390) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 891800694129475616) (lf 2023635) (lf 2023635))) (node (node (lf 13745439023113) (lf 9150566931048665137180) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686289) (lf 138001058430984) (lf 11879686289) (lf 11879686289)) (node (lf 16577519767) (lf 6493992579054663139336) (lf 16577519767) (lf 16577519767)) (node (lf 3318163) (lf 891809488611885104) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 954862082686631988) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126002723126591642) (lf 1130494776001740822) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332622901280) (lf 666609716033650700) (lf 53332622901280) (lf 53332622901280)) (lf 3260747)))) (node (node (node (node (lf 286731) (lf 1116976279532273688) (lf 286731) (lf 286731)) (node (lf 10805829783) (lf 8855392017465150701620) (lf 10805829783) (lf 10805829783)) (node (lf 17248493729) (lf 1130507970409906202) (lf 17248493729) (lf 17248493729)) (node (lf 15504007363) (lf 7231889365801174908940) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 1035951068658057312) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148121765) (lf 8265096210403906191418) (lf 12148121765) (lf 12148121765)) (node (lf 5973352457) (lf 138000118644778) (lf 5973352457) (lf 5973352457)) (node (lf 62129856897103) (lf 101165136740374) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46731190509587) (lf 8486529178191163850776) (lf 46731190509587) (lf 46731190509587)) (node (lf 95119232770189) (lf 8855446081551400173658) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223377) (lf 1130534362850115672) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 891802893152731172) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307280490633) (lf 918828887084285996) (lf 119307280490633) (lf 119307280490633)) (node (lf 837768498751226002) (lf 1103472078054785036) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368537) (lf 882806691161735176) (lf 14564368537) (lf 14564368537)) (node (lf 3162391) (lf 122058139484240) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 1026919680147488820) (lf 1089541) (lf 1089541)) (node (lf 10625756950164884652048) (lf 1116991671688314932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 1130512368859136032) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 909804095912099852) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 131948912394247) (lf 647215) (lf 647215)) (node (lf 15503515811) (lf 1035930175990972474) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 138001998348358) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913457) (lf 999881587628425238) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321931657349) (lf 7527082315773431414812) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228243499) (lf 8855473106447699329120) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 828743704423596040) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 1071947978161913894) (lf 2105595) (lf 2105595))) (node (node (lf 85232590831888008332066826) (lf 918828889097732140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 65425170161703) (lf 137998105378828) (lf 65425170161703) (lf 65425170161703)) (node (lf 51683154018330) (lf 7453376393276635529224) (lf 51683154018330) (lf 51683154018330)) (node (lf 3178789) (lf 8191246189211708604484) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 1035930175722176523) (lf 11074183301) (lf 11074183301)) (node (lf 15100813457) (lf 1080976068271767606) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289221) (lf 1130514568150859812) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 6493992585651732906004) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 774702705905336344) (lf 3288473613) (lf 3288473613)) (node (lf 101166211170440) (lf 8855446073854818779212) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871693) (lf 138001460822078) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 7453250305681208459296) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 8264979100320919928860) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 1130480481410842632) (lf 1450033) (lf 1450033)) (node (lf 14967054547) (lf 7305604282303086018568) (lf 14967054547) (lf 14967054547)) (node (lf 2105593) (lf 93465468338218) (lf 2105593) (lf 2105593))) (node (node (lf 981886983818403986) (lf 9150593961442522431532) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576050203) (lf 1103490770289606676) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 5534689831825006821388) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 1071965570348154950) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10268844169) (lf 1026937269984591883) (lf 10268844169) (lf 10268844169)) (node (lf 12013887651) (lf 1080987063388209206) (lf 12013887651) (lf 12013887651)) (node (lf 5973270597) (lf 1130525563401519142) (lf 5973270597) (lf 5973270597)) (node (lf 58830516477995) (lf 1071957876316946452) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1543675923) (lf 8265060162915189489688) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 8486511196778003169364) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449731143) (lf 138001997692998) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 972865487422292000) (lf 2056371) (lf 2056371))) (node (node (lf 48929945346057) (lf 8855446047466539712540) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030833297) (lf 1103490769484300296) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108004269683425430) (lf 7231871349203642138632) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3260681) (lf 972874283515314224) (lf 3260681) (lf 3260681))) (node (node (lf 87971467575444) (lf 1035926877187260468) (lf 87971467575444) (lf 87971467575444)) (node (lf 4228341815) (lf 1130507970141470742) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179297) (lf 8781316788803793485836) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828891043889196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 8412724202890844700724) (lf 12819095707) (lf 12819095707)) (node (lf 140750240546976) (lf 1130514567479771162) (lf 140750240546976) (lf 140750240546976)) (node (lf 57731139018789) (lf 765688909446594572) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552835717) (lf 1117015861950873696) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369412773) (lf 8486484160886587736122) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1130512369932877872) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 7453367393773962166294) (lf 7449960527) (lf 7449960527))) (node (node (lf 46732801155093) (lf 8855473066865280729112) (lf 46732801155093) (lf 46732801155093)) (node (lf 130303739076749) (lf 9150612001129799385178) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 138004682096744) (lf 5704933443) (lf 5704933443)) (node (lf 66528373178456) (lf 972867686445547556) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 119309428072601) (lf 1035922479140749356) (lf 119309428072601) (lf 119309428072601)) (node (lf 29140413874196) (lf 1130496974353940492) (lf 29140413874196) (lf 29140413874196)) (node (lf 136904298930389) (lf 972878683709308936) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 1071975470918910040) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 98963160465419) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954589) (lf 1008908577555300406) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 134700912672800) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 76972793921548) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433745) (lf 1117024658043895920) (lf 1433745) (lf 1433745)) (node (lf 12416508069) (lf 1116994970223198266) (lf 12416508069) (lf 12416508069)) (node (lf 119860459299010) (lf 134704671424600) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129789796400) (lf 7231889373497756303386) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 117108257235077) (lf 8486313007608072929308) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449600047) (lf 9150666047623862812768) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547396) (lf 666607518621007880) (lf 48384216547396) (lf 48384216547396)) (node (lf 2007277) (lf 792726999885283370) (lf 2007277) (lf 2007277))) (node (node (lf 102815008792731) (lf 8412670155297269645356) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515701) (lf 1130491477332590612) (lf 1515701) (lf 1515701)) (node (lf 1126021967331868874) (lf 891787499989942280) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227943) (lf 999906875724660804) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 1116994970222804999) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 1035944469373550646) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 134701181108260) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 747678907372978196) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957257) (lf 8412526029114077249560) (lf 5435957257) (lf 5435957257)) (node (lf 32438747504683) (lf 8855464088253328293964) (lf 32438747504683) (lf 32438747504683)) (node (lf 129756131049612) (lf 134703328395332) (lf 129756131049612) (lf 129756131049612)) (node (lf 64877763379250) (lf 101165808025632) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10256632912558071889926) (lf 8486421093999130017820) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11216124826914795126800) (lf 1130491476527284232) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577716441) (lf 6125039683181291503624) (lf 16577716441) (lf 16577716441)) (node (lf 3162371) (lf 101166881570864) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 9150611975841031946284) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820228122) (lf 1103503964429336596) (lf 34088820228122) (lf 34088820228122)) (node (lf 14967070927) (lf 6124985642184786214924) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 118754235842640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 1117009263874179083) (lf 352267) (lf 352267)) (node (lf 29140078338083) (lf 1080989262411497526) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047094343) (lf 1103478677137915946) (lf 7047094343) (lf 7047094343)) (node (lf 58830449360938) (lf 81370840432660) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 5570256915) (lf 9150503878454858579992) (lf 5570256915) (lf 5570256915)) (node (lf 102266259726498) (lf 8486529211176512684116) (lf 102266259726498) (lf 102266259726498)) (node (lf 16040714443) (lf 1130525565817438282) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 8191120070829955956772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929301) (lf 9150611967044938924060) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686353) (lf 137997836746760) (lf 16174686353) (lf 16174686353)) (node (lf 6510288981) (lf 747672311913824264) (lf 6510288981) (lf 6510288981)) (node (lf 3244301) (lf 972881985465417790) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 8264979113515059462196) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 137998776270870) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1153045214564909216) (lf 6125012663782550487052) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 94565113888779) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 8486529193584326639668) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 137999044902938) (lf 5033730115) (lf 5033730115)) (node (lf 57181383196708) (lf 972878683977744396) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 918828891648401540) (lf 1080989262411497483) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229436549) (lf 8412724206189379584058) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 1130522265537675312) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058031) (lf 891795194960723990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122309) (lf 6641602571436743295004) (lf 46732801122309) (lf 46732801122309)) (node (lf 1062944631225090188) (lf 1080983764853407834) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 6493884492663606050824) (lf 1745107) (lf 1745107)) (node (lf 141303956054201) (lf 7305793449980110340134) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7969822190145161576584) (lf 8043618180232095678508) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 1130507969470382092) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454554264) (lf 855758701360300040) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244315) (lf 891817185193279550) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 1116991671687872523) (lf 4630683653) (lf 4630683653)) (node (lf 88521223381137) (lf 1080966172666970166) (lf 88521223381137) (lf 88521223381137)) (node (lf 5704884293) (lf 1103475378200330276) (lf 5704884293) (lf 5704884293)) (node (lf 4353927054535982596166) (lf 675621313334919188) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1695879) (lf 8486204919017992585240) (lf 1695879) (lf 1695879)) (node (lf 12416508041) (lf 8486457149184428113996) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 16845832296) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753663541484) (lf 101165405175834) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136348821) (lf 954848888547098652) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 1080989262411546724) (lf 16040468655) (lf 16040468655)) (node (lf 48384216432660) (lf 7305586267904576503816) (lf 48384216432660) (lf 48384216432660)) (node (lf 7986733119) (lf 7453367404769078444074) (lf 7986733119) (lf 7986733119))) (node (node (lf 120409073885339) (lf 9150539918246993887276) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614280857) (lf 1130496974890811412) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956382669815962) (lf 972852292208951304) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 909835981749305414) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 1026932871938015243) (lf 1122439) (lf 1122439)) (node (lf 6644129827) (lf 1008926169741606966) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 1130500274633703462) (lf 1630279) (lf 1630279)) (node (lf 7584161895) (lf 7453277320681902964756) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731940489) (lf 9150395792063801491480) (lf 9731940489) (lf 9731940489)) (node (lf 58827831894059) (lf 9150621000632472748108) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 134703328591940) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 8781532972581023940640) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 8486457122796149047324) (lf 10671562903) (lf 10671562903)) (node (lf 1450159) (lf 1130496974085505032) (lf 1450159) (lf 1450159)) (node (lf 16577667223) (lf 720650712538939400) (lf 16577667223) (lf 16577667223)) (node (lf 3227907) (lf 7305766433879904206896) (lf 3227907) (lf 3227907))) (node (node (lf 17594132414476) (lf 1080958476085968940) (lf 17594132414476) (lf 17594132414476)) (node (lf 102816351084699) (lf 1130534358286712852) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 130849266532432) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42334217707533) (lf 119853881704455) (lf 42334217707533) (lf 42334217707533)) (node (lf 55528894275589) (lf 1117019159478976566) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047012361) (lf 1130511270018580522) (lf 7047012361) (lf 7047012361)) (node (lf 15906676941) (lf 720658410730946582) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 954846691000483864) (lf 14161191059) (lf 14161191059)) (node (lf 24741897609229) (lf 1035944469642133588) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 138003205521488) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007221) (lf 909828290805055524) (lf 2007221) (lf 2007221))) (node (node (lf 88520954929289) (lf 1080949679992946716) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959873587) (lf 137997836943368) (lf 3959873587) (lf 3959873587)) (node (lf 5973385241) (lf 7453250292487068925960) (lf 5973385241) (lf 5973385241)) (node (lf 3211535) (lf 107764488405060) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 8265060178308352278580) (lf 6375612447) (lf 6375612447)) (node (lf 12819308721) (lf 137998776467478) (lf 12819308721) (lf 12819308721)) (node (lf 6913040483) (lf 7453178237092054122508) (lf 6913040483) (lf 6913040483)) (lf 9060139019))))))
set_option maxRecDepth 524288 in
private def p40109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c17d90db05660d4c32687c7208a1d643de82e30cda2fd402c90c0a1b7036406e8c32a1a7084410b821b043e07dc63c8c0917d2322c613832b00ea016427880d901621df43ac87c706560d643578c8e8f431fd43d0400b804e4314015801d0e620d1c850831b10361cbc396872b055e42241fe809f0136030c0fb821f0436084425d81d30972106c15f86c10016434c5f58be517c22fd45fd82fb0cda169c4e150d380b2430433690d313be1a344ec50d38cda13ac39590d305f6301462a8c590b4e1abc58f50d39852302c5b18ca102d6034c869400b80162fa2625cc4b16b611cc62650c1866201dc64c8c4f186233dc17d80d909e24272005cc2718f230246458c8301b20cac03a80f309e2169c00550a18e5a43ba40dc7310e5a206c86d90a1068e430418d90ef84d20bda852c62f08c5428686d881b0e621cb485281f7214230ec202831b21db0d0c1fe50a5a14a430465350a5a1b631d440d82f90e621cb41a7831b06860bdc01390c5184201d487690eb01b24292876c72d06860bdc011908909ba423c063821f1a2543ae19390e380b6427286dd0e303ee436c40d830f192201dc1898ca7064a087c689908f0436300402c821118760364874c0b10efa1d643e390e785f20d4a871c72d21c643961a383fca1c7330487184011875438e86d881b0626329c1878c9118ea016c192807705f2428485f50e18402054a86fc1e7219d43763fc87b2a1b7206c86090d98e621cb418e83210686435e13182f6a1ab1cac82284cd19e233842368d088fcf1e743b2c7fb0efd002e0d7879d0f421d743b2877f0fce02c400584a29037206c66050d381e6016403b872d0e56432405882d705b206b454c879b0b861d643d3822ca19303cc02c90c8a10b1cbc84250d1a1361e9a867c72d0e56073240dd0a91922206c02f80bd170610041ff8c3b219e329a40dc40110360ffc65350b58eb21da4035481ba152324440d82fb18b642d461d82c51706433e02b80d921420c9403b90bd043e086c10b8d1318023084847816b219b03cc865c0b121931e04863c7610f260552862c21720fd42d640d90a9192201dc05b80c106460d1c19e8c75194e0bec17e8c5b1762012c04d81d3080230ec85a82c5170542d685a816302e205ac5ef8c01218703e40b050b581b2428402d822b0f4e1eb43ac87650efa1f3405883590a0a3422859c7950fea1ee2853c15300d61e3c3fc8768a12f08ac09087a9212b1fec3c4481ba16a425c395881b214e42a464886ed0dc602d410f821b042e08446898c01184203cc84a90b2a12f1cb41fe90a919221cac39690b5133e270c16f881b214e01dc05b80c5067a329c84b90a4a16b42a485a8c90a1830ffc66050b580ee42d4853872d07fa0c8c1a3833d18ea329c02d90bfa132342285ec72d07f942ee3cb8259054a42e63b387baa16f180433850b58e561bb4371821f0436085c6898c210b4e42ce67e90b1a08a15ca857c0db045542b63dd80b10ece1e12855c72d0e56427a854c72d06860bca853d0a1214b30ec2008cc0a14307dc396872b03f207ec85050a384b20a92850cc011842427e08081d0a13b0d4c05887c721371fe43be50998e5603741a987c70eb21df405884df09c2423284bc72d0e5603641a987c70f9a1d643b2877d0f5a02c48478d130bb6177411781d3212607346105095984230ec849908f00ea1cb439585a71386267c16f81af0f3a1d743bf80b101b63422849c1d303aa075c5ef8bb12123012404d508f8e5613b4274908d99e2411467e508b8e5a02ec05e83fca1131cb4843c0b5016e0ff2842c0e70835420e3848744a1030a5c821507f8e5a1cac0e8507d8e061c6283dc6ed0dc611ac27c856ca0f3160c33487168e4b1bf42c6872484db09ac13686f6a0ef092c83ac371083541ce111841aa0e31c143308716a0df1c0c3a3506d8df21d2c39147218df21d2c390506b84ce00b2832c6f90a3e163483250698a2a16b2833c70b0e8d419609f8546a0c71bf428f858f0266151a830c74f20b9417e1ff86c6a0bb1be4390505b849217ea1bbc72d07c60f941c582f086c70ddc1b180c6a0b30d141785057848a023c0f8505586860bba829c34105e1414633f844d09a5413e37d8544a09b006c0148456a0970f8c1f3826320930d0c1785047873a03f40a146e7885e1b9a822c4f3085e12e2821c6ff076e0e82820c17701f2050a81fd03f1b7e11dc6d947298e9a1ca281fd0371b8611ec6d8503d86aa40ee3d987f90f8d0f9e39683e6a07302e40618250a06f123423a8db6a06b0194389846aa067017c072818700e140c63fa8794a05f0e141d0502d817e00b2133c26504ce1bda2b5c7130ad60194279846aa05713d425c502989fa031a813c6e50de215b2812c74f0e51408e3878726a043137c288501f81ca083c0bf8250a03b039402f901b832a01c280cc18b0b3d405e37c8728a02b0cfc35346e789e612c22b8c5710dce15aa809cb730b4e2dea808c6ff052e18b2807c7550e714036032842708d5402e294852b0dea1b7c1d09009853e0a3401650078e0e40162c3871aa0071bb4800c6df0e713ffe24e85aa9ffb0d141794ffb84d20bba7fcc49d0ce93fde34187389feb12742d84ff381fe041c0f74ff1820e072a7f7c7070e353fb6291852500593fae38d86cf07253fa6134834105653f9e284850d15a1) (ReplayFast.packedGroup 6 0x1d76025809a8d37086c855881b21e60cac005872b15b641142b1869b225631746458c09190613c403c90ed00b6158c64582050eba4272876c0610192036406a80cf184e2d7c8768b968ebb086c2b18c8b0b4e081403c805b21560be43ae80b1019203540678b5f172e44f48a2475d85f201e402d877f0f021d743b0879d0fca1edc1538011002a42240d784a303a612ec04180a1172d1a6e10d8adb0ac642ac40d90f30656002c34d90ff0cda4554603913918dd455603b805b04b2447c17187b522a71fec3df51399036002c8798adb04361a6c87f866d0e561bac37185a70c9e2c6287fc0770436158c39590452156018460b8c6919ee081427890eb0192036406a80cf18622dcc5d190ed82fe1fce02080708d3701dc2b1872b208a42ac195869b0d621abc1a887f3182e31a467b820500b6447c27890ac90ff43fc3db47f38e5619b468087f300b644e443f47f389d6340403b87f30ec21edc88f8c72915f092420d47f38f0202c41028c188d37158c855832b21da13ac336869b0fe61d843db88af18de454602d911e915f1cc439786c10e5622bc58f911f2273169c60350ed80ee158c395904521560cac60b8c6919ee016c88f84f1040a1edc3b08781016203746794adb843642ac40d90f300161cc439786eb0dc6195c8768adb225e1b04890512f86561cac358914306a20b7458c8077225a31ac6738c19223e13bc89c87b6a2431cb48908b4495b743b4005912d0dc61bac32b821b2156206c879832b0e621cbc56d8c07223e1ecc3ac87c70d8a306406e86b1225d2b6e39890ed05aa454c18d82750526454400586e30dd6195c40d90f30e5e1b1456d915521a61cac8a08099096a0314898515580ee1cb43958cf3227631a406e86b121d62c6c0d48ab095b71cb4395866d155e2c645a28b39034e1abc30f89790882026456d515380161b8c375865710361cc439786c513b145468a880b72261454686c90ed00161b8c3758657043642ac879881b0e621cbc36289d905fa2e845c58ba70d6211e48a0913d169d27664ec868b0159453e3be87f90ee54536026809ea1db43b4895914b96be4526640911988f2321a876c21b0e5a43b488c5147819e0c041aa51458082026a8a1c72d0d162aba8a0c72d0e562c6c55881a712f544f6030913d00e205fc89fc17903dd44f6020804303e544666408061190e44c423a846d016e322463f8185223144ee27584ef19c544e63b081a9226944de3b091358f0202c2895c21b225544ce1a18c7aa263086c85e512f8e5a2d1455882dd06a944b602d805d18cd44a6153912584a60bda88fc259054d446e31e910ea1e743cc88f8b6301a6446a88fc00b1036447c8958c9318be31e412c9115066a016c398872f0e5a1bac37182c50d82193c652831b0c660a9c3db87610fe6327435689db0d36448616e8ab0a23f43cc1088c2901b63272888c72f0835443e2108462a1e7206c88a800b18be0cd402d872d21e603040fb8217181601d405887810ec21edc6528633054e094c12c82f718f143ce888800b18be206c894912b18f242f4062910f21e64482887c259066a016c88f90ab1816445419a805b0f6e1d843c080b1224a08146148ca1221e3272895c72d21d944a6396807500ee302c63c907f0686449e01382f6a243445419a805b0e5a02c43c087610f6e0ff41a18c7904b2447a88ec34305ed43ce89290f3222f437c6145111903644540058c5f066a016c396872b21b22e6c854807318f24474890911701620ff40629125185244445f590f30412433c65091238492176a888c259066a016c85591231816325c102863d19420a9c8888c9ca24b07e40fd8c0b21562faa891d0ab181608142b18ca0a243096419a805b0f021d843db911f854e18cc652511d9736033488dcc290802324a88cc04700e1445e03981f7042202c40668c28a22b1cac27584ef222732648228c96a223016c03984e5066a1edc3b0878101a202c40fb87b50eba1f9488784f509f2326464b866d097e1084252510f8e56176c2f78563193e11d464b400b8e5a0d1c00581f707f9434e35886af1a0902b64ed869313bd002e40d90d300160d1c39680ad221b08441fe40ad8e5e106c198807721b242a41a3872d056e0afc1fe821f043602b488690c1171a2e245c890db169d44366148c4516c6436c5f550c180ee0bf40678008815b1cac05684eb09e213bc860910ba08a33aa869c00b21b242a41a3881b0e5a434c1fe510980d6000c0a950f981ba139487c47cf8f9e02c2883c08506a644163ba90fb8ff61f22005c00b056e1cbc87d8211083543f687e80b0a2071fdc3c951018f2643fe3fb8780a1fb1e0c8188152a1f70d1c85e50f981621ac43e7c78506ae1d9e3b387ce80130cac3958353213a1f1c004805900ba1d645f48bf30f7a411417190f78cda2fd287ac07500ee3022005c3470e5a002c1fe50f3981608045f550f1981208045f441eb83d64242877c7f90f1d002e1a390a1103607dc10f821b042e084486980770662002c6228be5180a308c62a80d909e243340b58c47057e2d6a005c81b068e4284869833100ee084410d821f03ee002c6148beb194213c486d90ef16c5433602c90cca1df0afc64950db80b200d4069816b213701ac058909b0ed1002e40d83472142002c8698257066201dc108821b043e07dc031872b0dd6)) (q (ReplayFast.packedGroup 6 0x19b460b518d8a2a1b5a842c0e52109404e8098b54a3171cbc39884fd22ed462637586e3230f194c354518589fa176a886d10d0835460e2108016a3030d3c397873100120d2c85e917f818645de36486a4a2eb13b42748638a2e7037c8a2516d81f64312848c0b5212145a6030821b02c1459e1a78008a2c71fe43de50eba1d645b45cb515f82d601aa8a5c72b1906411464051338fee1eda890cbe9177e2d7c888c16702a543fe06a80cf169d43ae18082fd188143663d5901b8fee1db263fc72b16e641145b84b9d80b645a23b0c66d18d11d6639584eb09de18e6634904518cd02b602c9174801302b40058b9d18d2206c87986390eb2436462e80770e56411463384ef0dc61bac32b90ff17ce43ac398872f0e5a100461281fb00121b0463982dd0d5e18c455847598e56411463384ef17ce016487f832b2222084489580c50686459c62e807722bd02b631c881b21e61cac056908b2222422489580c506861d6482284b9003e00a421490c50ec22fcc5f8847308de2d4c80d8bf88ec343d4395904500b60cac63d8caf181a0964277863d04020a9c3db87610f0232d44ecc0dd01611d660568b9d196102b68758b9d0c72206c879800b0e621cbc37586e3078202b416286c10c9e1d645fa8b7319f61abc319891702d610046184759858a09d4396872b208a456c3ac89d9051e434c5588a290fe70df41c947598e5641148ad90d90eb21abc8a182dd191d1d66890914a815b43ac5ce90f30016206c398872f0dd61b8c360864f015a313c62c90d90d5e18cc18d8c4122422762056c6eb0db61cc431382cd07821fcc3ac90d9063602b43578689191e0bec4ec40ad815a0bec1808c81172e323c31e80df00822cec04f8617099a31fa86cc72d0e56458a3acc25500b60cac398869b19f644cc15389d90d5e1ecc18d875906861f1c895835501b230c23f9c05f0e56411467d91330d5e02b486c80df0fe544ce17c82fb2152320a897c42909b543ae5ce86390e5a1cac89790eb17ea458c5f450eba25e2e7431c90f30016206c396872b21d644cc62e916386860bdc01584b9226f030c1fe5133a26e44cc8b151378e56411402c832b0802458c0628343097232046138029083a13bc31e80d903f6431423187dd21ea44da8b1c72b208a1cb437686e307fa44e610f8572a1d71cb46418c6906860bcc17b912b05f2009c61890c501b207ec60b83fd00ea087c87584f119ed44be5ce91391962002c89c91112256031440d90f30e5612e401490c518c21b8c375872b208a195c398872f0d8a0cac657863d168a44bc8aa513980ee2e7431c90f30016206c398872f0e561bac37184010d82193c8b19139224645dc0fd8cfb01b245cc82284ef19dd45f63959171a08a339a8b1c72b18d231cc82286af18ce18c45a250f181b203545ab4b9da1e6002c40d9163173a43c4336917101b245f28b8c81b21e219b48b88b9d22c613ac03c90f3001645cc0fd917d880245da8bdc2e322f31ef43ac87c706a545de398872f0dd61b8c360864f224630e28b9c05b065602c43be87810eb21d843e387b715b6447a878d171173a458c02d881b09d601e4879832b21e242a48b99177184e07ec05887810ec21edc8bc8b5f058a323c620863304aa0a9a8bcc05b03f602c43c087610f6e1df43ac876902d601ac0028c8f0c660a9a8bbc401173945d605887810ec21e4c0ad5173a152032406c80d5019e309c5af8b9700be064c3f950f1a2e22e748b1805b103613ac03c863921e60cac39882f921b245cc18d82c5191e2d7c35780d50f9e07dc0fd90f121be309a8b9d0d905f245c48b1881b09d601e4879800b0e621cbc396872b0dd61b8c1a182f72256009c862917321d6036460186c10c9e30e43578633163645045a2849d01322b728b9c1fb0402300a8b8d163103613ac03c863921e6002c396917117d20d0c17982f722560be40138be3218a03645f081f921d545c63369138a2df1efc87dd0fb06a944e6398872f0dd61b8c360864f17fe448e357863316892e7631c8bed222244ac0628211173a0804104872b181a448c65d4b9d8c72444489583430422206c27590f318f643045ce90df181a206c888912b068631ec336916309d601e4879832b0e621cbc3628cb501ba1ac489c516d85f62e42819c043206545ae540868d14f5458e005916318c145a6019806aa2cf1cac1008209180e31bc891d123219d458e0059163080230928b1c81b001643cc31c8be700b213ac03c832b01b207ec8afc0b10efa1d643e38c730d5e0d62895c72d221918e689586388d3731a431e8ce28c731a6c005863922be458c63451658ff61dd28b1c00b10361cac822916198ce18c4639515f90361a6c31c872b0c66457c8228cfaa2bf206c8adc63d0c6633ba89cc25900b61cac58f915b0eb21f1c1ac50ed8e56301c60b863d208a304a31cc21b21561a6c005881b0c72301c3198c1e8c73206c876869b00160fac89c8638a1ff037463546398cda43fc637856318ce18e43a3515da27a407a89cc81b0d360fac31d91390e8d456e3be87bd016206a4173515999ce158c68051579742158c5d551398d36206c876866d21ff1cc4397872b0b4e1a343608b1ea1db086c85590f50d36206c879832b00161cac62e8c0900b618f464090450ac643b46418c8b09d60814058877d0eb21f1c56dc68d06b1) (q (ReplayFast.packedGroup 6 0xb5c47289f90f6642ac4228c9517de01643de8c2d01b207ec55480c1018608646668aa318fa0bdc850802b18c612e41938cc700f213a43e786ab0d4a3f92551c0d900ee0c945518cd10d4a1aa4355862f0f9e45542768c630c923312551c4f115452aa6855884517de1ef461681fb00b23254395872d03a20734013802901f607d48bc8c7d155246c46688aa309ba13ac25c8cc695470c9403b80d9154546c637186ed21f613f48d6c4fb0ae543ee397873122ed2aa664a8c7d064a01dc06c872b018a12e46638aa90692318c8aa82590c5e0b8c35087bf0d5643ea554cc9518fa0c9403b80d9155233428bcd0ab17de07ec06c80590e561cb41c182f7013203141918345096a33446638079155313ac551caa90f9d1ef64228c950e561cb410681d1039a437c01380fb03a62e7c5e58073019e00e404287750ee61fec3fc87c90f7a2a8c17b8323068a0d547f2ccd115531ac46644aa3973e01cc64a8c7d064a0b8c12c825718c6312415b8ca895170bdc63e48458e561bac371872f0e621cb4545841508320f0c10681d1039a437c0138249063a0c8417b82b7052603141a2864f0bb61b04422872b07de298c5418a6d14ea29ec8b585c30cb63f92422c72b0e5a2a6455b8aa315522abc2e1865b1a211ece16b89f9181e2a2c4728c0b06521cbc39884150f66302487a91ad0636301c162825916aa0b8c06a91788f6723944fc8c0f0f66302c16b8341068a301c610805b108a46c287cc37d07b1211619483ef07e2211487c8c18a3633084605872f0e621cb460c86c523571ac455a47b393f2303c47282d70e5e46c460387b3235610628d8d0a1235b303c3988a8b06360adc6064a8b8e5a2a2c4d147b391ca27e4397841507860f043d951ab8e56083c109823d17c230741d68a630b8629b23d9c8e5181627e4607832905ae46b48d587b30ff21f1c1a980dd183146b68d689f907de303a8d6c8e5181627e4607832905ae1cc439689a310a628f455b83ad17c2058401382f718120c6c8aa8293183e196c55451ab80b61cb485182a5224a30224fcc8e521e6460460548e585ae239487982d711ca0ffc60648e591ca27e41b28a8b87de26624fcc9f9199e1bac36d82c10e62189c1b283c306e6277c4e9866313c127e6472836513320fbc65448e58e5a0d944d148518c9e194c27d86a485af239487988e510a20b5c60684051806467c39683c1058e44c48d588ea91cb214416b86db0dde1bac398872d11ca30341608c050c4e2aa413e904313f12396472872d10a61cac54c872f0e62105c1af837306e2083455a81cd21be031c1248aa30b8632ec27a84d7196a142c54548e58db61bac398872d0582189c55483c3076e0dcc55b89f911ca2ad2428c2d7235a21448d4872d0e561cbc1e183c1083228f455b88eb041a07341249007154546a6397841490a3303460582d7235a303c39682f90e561cbc8d480b7018203144288c0505f60c046048b8b05ea0d1400e8c2101361d0460e85db10ab092420c485185ae46b46078c0b23521cb417c82b7058a2d5406a8c59180e03146078c0b06521cb442a885118120d3412c82e70f821efc3fb87fb0f6e1f2488f862f235f0d6435586a0a3530ca439682d710aa214417c82f318120bec8d48c0516aa0adc06a8c07183e096417387c10f7e1fdc3fd87b70f92447c317863306b2308435586a2a35b0be439690a9233e43cc6048c0d0782100489891a911d6300c8d5cbe102d62d528d0d17d198d466666384eb19a10e0e396838298b3098c17a43cb842e0ff21c1c2f505e6009c060907e8703094c17a42d787060fac16b83d907020dfc1be83cb23321b6c39586ef0e5e1cb44f884170746083407d81d087970be4395872d18120bd4179802b04d203141918339068a12e46038c0b1842305c02d82a500f213ac3dd87ef0f0a306406e83f101610b5e16b83cb07de316460691a9056e0b045aa8c07183e302c02b80d521461ecc3fc87c706b21acc60c4c59980a303436d86eb0e62189c53a827d23310f2e1f783ca91cb09f43318c5887970f2c1f591a104ea23941c9919891cb09d436d872b0dde1b8c397872d082e083439181d1039a2a0c07d824104920e8c4728a6d13e2161c7f551a18dde410c36d86eb0e6227c41c9827d0c4e29d23c4c20d21bd0e0e1ea83d707060dfc1be82d70f1246848798b55181a46a616382c518160bec60251a185f2303c5b490ab17de46845cf80df228a46940f38bcb185a05948558bef01be45140f38c2d03f646945e5805902a61e3c3ca87f90fea1e1c3dc91a9214600f463182b91891468617f82fd18920b0c64a47898e561cb48d08c0f21562fbc8d58c2d041a074486f80fb173e2f2c06581670f1146ae8558bef01a605ac3c450ab842a42aa3c4d1a700ae0be403587690ed61fe43fd87b30f12428c63191a9173e0bfc17e8c49056a32528d4c72b0e5a46945e5812103a607340e780b50036026a8d2c72b0e5a46928d3c72b0e5a00c40198b9f1796469607d81e9039d468687991a0a34713b427484e322fa305a8d0cc0d23330edc4f850f3a33243ca8cfc34b233b0cf400450f3842e1cb4879919b86be0ff2879c21721e60d2c85e5199842e1cb41a78009232f0d2c1fe519586fe0fbc1ea41eb81c207aa5c3c16b02ce2edc86f8b86a3271e243fd876aa3230df41ea518f9812) (ReplayFast.packedGroup 6 0x47f601891fca40305ac0698327214d47fe31786a8a3fb075c04251fb9922473c62d51ef88f231aa8d2c057213545d61978325192942d602b90b4976f034c3c4c0d7186502a65db80a9041a086410b81f701861cac3c48c6f199a30d48dd8c8b197601dc19782b718aa436c887915f99ee411466ec4b919d610a42398cdca21f030c06084e709d633ac68990b18c921aa23ecc66d19ed1e265db80a9041a085c0fb80c30182015c395872d0fb21e246318c2502d630e4858910f18ba0e0c17b82f9004e00ac0e784b903a631a403c915f0ff61dd40428b9323b2317c194909ca2bf1ea4115510f815242c461c8bb7041a30940b5821718c61e240fb805700ee0cbc84d50b1806200cc5c991a5177930e639591748fb3030c06087d909e2138c276908f18471aa43248ce68fb32edc106821700ae30e43ec87f90ed2308c01a90b1221e30b2858cc23006a30e43ec87f90ed246ec5db820d00ae42c4613910f81a6457a878c337192142c661c87dd0fee1e0410681f700ae019c03b832f23f602c406990f1057630a2611cc390fba1fdc3c0820d042e07dc02b90b1056e47bc6248c2300ee0cbc88750b198721f743fb87812376083410b81f718f642c403b91fb189142c68dd8c7b03460b5c06180c10e5e1cc415a90b1196219b48bb91eca3f7015c1978c2b221f034c05850b1843242ac39586e30dda42c261cc72b221e30e462582b7196241148f9ccbf08fe32ba625c0c300ce1cac6279045097210a462551efa37631ec15b8c409873015c10b910f214a46ec61c91b9a232452a852c0c3018202ec3958cc7208a12e4662802b083a42941594c3980ee443c5db820d03ee1cac19790db1862411461c847f185d443e8dd8bb703460b5c106821703ee01e4887866d18fa309c19b8c7b056e449686d8c40a21f015c89291b90c5e443c8f68649189a0adc65751ed98b60adc66051b98186030405d82b30d52098462d512580f246ec5db820d042e07dc06180c123721aa403c91bb00ae18bc8878649198a30bc8928c80a373334461d8c91224b0cbc86d4bb78152068c16b90ab17ce46ec5f48bf117ea19b45db8c0097e3030c395904509722fcc214847317e12ede06180c10d5219245f9847f17fd02a61068219042e42ac0fb80c100ae02a45db8be317de2fec069833323d246e48f680b10f021fdc3db80c10e5a428c152912517d146e610b820d23671cbc20c4bb7841a019c8f78bb701a643c46144bb78152083410c90ab03ee015c8f98333214e46cc0b58bb7186a46945c6807323ee1eec3f791b8a3ef030439690a3054a44268928c26a14f015c88487ef0f760a940088005214d47be054820d043207dc06080570e5a47cc19991f723de30d40b591090fde1eec85182a523f34494645510980ae1dc43cb9108a3ef47cc19980a9041a07dc060805701a6032c5c691a523b22edc613816701de428c8598152a3df47cc19980a903ee030c060805723de1fd43c187b9054a0aa4007862f01621aa48fac4f1211d47be05491ef23e921fe43f82a8a3eb083461c8491186547ce0548217041a07dc02b91a7185a034c0b5806b0ed21fe43c78158a3e330c48228c2ea3df1e540fb805702d60562054c0a923dd434605890d1046147be10682170e5e1064855821917f647a410b8bef066608345f180d303ee030c06080570e561cb48f680b10efa1fe43b991ef171200c48f891b3176603ec0e781d3010e12ec25a8bf5097e2fda8f8d0ab23de2e24018821917f647a410b8bef066608345f180d303ee015c06091ed213542d685a877ca3df42ac10c8bfb23d2085c5f78333041a2f8c06981f700ae03048f680b10efa1fe43b491a5176600cc0b8806aa3db01dc0398be923d747645c451e98e5613a42768bf5208a2fca054c20d042e030402b872b0e5a0eb48d38c2d01a605ac03587690ed61fe43fd877d0f1e1dd48f480a9064e0cb464a8c7d0706476417b82f9173e009c04281d3039d47a610b820d185a05ac0fb805723d22f2c0778154a3d3085c1068c2d01a6086466681f700ae46945cf80730162468627484e309da46828f3cc95075a2faa34ac1fb219e1cac39681d101f6088c0fa80e301da074c196825900ee054c3c787950ff21fd43d387830f7208b405882ab0bba1cac39681d10042137434a80c70bb60cfc8478d12a3cb1cb419e83ca8ecb005c05887650eb5478e3f787c4a1af1cb462290d718f1478619f86a8a3bf477c61051cf84c6473a8efc3cf19214776131831ca3b703e48b447e38fae1f8a8ecc72d061a0bca8ebd14f016147563fd877f01611f9e1e780b10fce06b28e9c33f0d7d1e2606980cb184a1e245c951d198f20f3c64a51cf8e5a0c2c17a51b382ce46ca8e6d0d90455472e1f78a7c90a31bac3718850a3930f3c0d651c781e6054a8e2c3cf05c1470e589849d15a5470603b82e0a37f05d40b78bb2a37b0ce417b51bb8e5a2aa28dcc7850162138c27484ed22fa30c28dbc05701a607ec1158153236b440c3d54b878e561cb40e6907f01f607d403d90ab170e2ecc8d9c17117c546c63e287ef0ef541e63819078a2f3038c189875ca14309040f74fe5849a17ea554c26906820bda460c8c10226045c4b048c191fe04744604aa388e630424fcc6870cad23963c280b0908b303c8558bee8f7b164c2fb47b386fa0e5216bc72b0e5a)))) (q (q (ReplayFast.packedGroup 6 0x30a62e4872b043613c40fb805700ea02c43bf87fb0fca30a48228741241142b631e8c6aa15311e46624c2980ea13c4395872d0e82331c2d3866d153212a45f8c3d111c31cec47043af875e0eae1d586d6976b19b454c45df8b92083c5db45c987da08c405481f70182015c5f08be717f601d42ef91e9176a2fa45f88c01066a17245ff80d5019647ac5f54bf1846202a45f083ed17f6030c39680c1176a2fa45f382f323d2177c03a81f700ae1aa4352862f17e22ffc193836917d52ffe85682a6976b08c41f68bfb23d22f9c2ef80a917c201d40fb80c30182015c1968bb518021aa431782a70f761fbc3c280b117e3035c5fb4bb584622f9c19683ed17f647a40548be100ea07dc06080570e561cb45f88bf50b4e19b454c873b0e820f445f7912b17c6034c058877f0ff61f9425488e18846109436b475d98021cac37586e30e5a0b9c55787bf0cae1fec822877f17ea13ac05845c98c662ffa1f6c231043a2f9c2ef80a917c201d410f8bef0666084c5f180d303ee030c06080570e561724153862f0eba1aa45f58c010c7a2fcc8228bf509d602c43be877f0ff21fec3b987bf07da2fa41e7866d05cd1d76397834f0831177e060872d04a6096417b8be88b93087c109872f08320874118821317c6034c0548be100ea2f9c10f8bef066607dc02b87bb0fde1e1405887b70fee1f043bd80c301821cac37586e307da2fa412c83cf05ce1a5c60086a90ca62fdc82284df17e90fb6054821d17c201d41098be301a6030439682f323b20be48fe8b88846308c41f6875d0b920eb42ef80f306660fac0a780a903ee015c5da822111c230a412a9212988f1cac27584ef23e123861f580a9044232ec2058ca08b9308c41f6875d075a177c199805701aa311c2e48bb511c2344a5dacbb50bbd238603a83330e561cb44708c8b079e28d48db8a3c91c307dc06180c10e561cb417b82f300560be425c909d09d633da2e4c05706660eb406a8c470bbe01d405481f7018223842e487410e5a42fc8ef903b85f20bca623c0c301821aa4352862f0d5640ec15445df8152177a614c0c10b920f3c86b840b18f6473c62345c98e561cb42e48a348ebb02a46148c0f046230b41f6814f018248648fb9211195202a46078075151607dc05a80c100ae1cb411a840b23ce035419390a919a213c484e82f905e631f486082fb173e1d7462450a9864e030c06086a90d4a18bc35582a7207740ec1ac4c29818208c41f680c322564424193832d066a30a46138c3b241e42a2884c0c30182015c3968c2b07fe30a406a921b18761aa4352862f0d560d643e587f70f6e0a9c88f9108a43b0bdc613521b8d0e002290cc213043e30b290ac633199d484654580f303ee015c9089213a4060a92908c0c301821cb4193832d066a325463e8cd105e6483e1b486a4a4071eec3f7879702b547de666912b186946de0fb80c301821cac8db82a90f761fbc3c280b1093e1a5c67b8d13208a46228dbc0c3018218bc34986a91a252ed61d683331769432612c83cf18730be41704bb58426238607981f700ae056c3ca87f50f7247da2efcc1f092230622e4c0f300ea07dc39685c90b8602b451b823b00d223821f6c231184a084c6378c39018244ac63180a9180e01d40fb80c300ae1cb41f68c750d4a1aac2ef8c5d05e60be41b68c5f01aa0ca43e745df818208c4612912b18c60cbc06183ed18ea1a94355821318de30e411a85df18be1db62058c608bbf02a4603807503ee02d402b80d50f9e0be417e82fb17261d7461e43ed846230941098c6f018244ac3a08c6284630fb411885df0d1f0ffc63045df87da030c060872f0e6245dc004423182d6034c02b82310f561fdc3b6879300d605ac0fb805700060552118d0c9043e05ac06981f700ae08c411581d30bbe1e3c3ca87f90fea1da43e387830f7201ac0178001000a00c43478ca10bc23272347c1f7018602d4060832706a60d6405882a705f21aac347809b0d4a2ec22efc1f701a605ac11581d30462480c39782232192106c10f80a900ae46dc6028c1d0bbe306c0aa80ed01de2ed4027839f0322050a901c72d219205ac06980a90182015c3e887690eda1fe43fb878f0f9646dc605832706a60be417d82f3181146de0fb80f302a9432610f816b01a602a40fb805707fe303465d80f32192311c90887d0a19302a4606807502d6034c0fb8057239e31ec864832d0162138c27484ed22fa32c23e8c05724050fb690781f707da1f440b580d30666429a3e8c3ed015205ac06981f70182015c6038c6301e6471c90a91b70f262e4c0e981d50fee2ef43e890912432317419790c7879e0fda1f6c223015205ac06981f70182015c9098c0718c601d4079921517260fb40e981d5177a424417c921918ba0cbc1e791b322f230f412b82e1218e1f0290cc2f900ae47641878c5f187a0ca401a835300d6485e80d87ca87db48545c980a9180e05ac06981f70182015c396822b240e1eb41f683cf0fea31743e682f323b20be41a98c5ea42b02a4603807502d6034c0fb80c100ae1cb40eb822b240e1eb41e787f518ba1de417982f900620212903c0f300ea481a909c3ad241d48463b487f90f1e0552545c0c10e5a094c12c8a8aa41f088c906c14f0152088466484792417123c66285551995482666284791991481e0d69205a18e1e7a901c03500d5) (q (ReplayFast.packedGroup 6 0x2fcc6408cc503ae0cbc5d0917921b631325ecd08f015208c48dd90f503ee015c916910f2466088491a881b066202c43be87f90f4e2f646258bfb23ee30d2625c2312376423c91680a92466088491a881b0662443c87a81f70e56169c91b90451862312c5fa5237a11e02a411891bb21ea07dc6178bf3189705ac8664bd9815208c48dd90f5211e443c0fb8057245a48cc110923510360cc4058877f0ff61efc39581d3034e312c5ec8cea9897069c0e980a9046246ec87a825f211e443c0fb8057245a48cc110923510360cc405887810fee1e4c3bf87fb0f7e1cac2d39237208a30c40ea81d717a62e8c8bc8c4b212148de0d281f7185e484c5f9523584be08c4054822107fe423c06180c1216232ba919c231211e443c8dd922d015243d40fb80570e56086c91783cf065e02c491a877f0ff61e743df9231035a0044173923319d6344c82287d8a467423c919510f81860304395923723ea33ac88791a0a46f42c467584e319cd48d60e982312376423c916821b245e0cbc1e780a921ea07dc02b872b01621dfc3fd87bf246248d46758d1317b330d482281d503ae33dc5ec8bab0cda424417c82e4a46b48bc919c5a70e824236395908ca463423c11880c3018233be8588cef0922339a917c72b198a333482285a7198d48b68a585a7191548ae3368cc6a45331f41988cd0a257484c895522788e610a46615225a4262fb2625c2f91895488e06180b50e561cc404d80a1003e013425c84d2a3e3083c10991f0989702a411891bb21ea0b84172825718b619b46255221809a026a90fd1bb223148760b3815497cb2fa45c48be5212230e612b8c38a427015c0b58154a42308c48dd80a9241f0b5c8c78c20a40f19b425451f9846246ec0fb91f8a3fb08c48dd8c27015230240fb8b9703ae1d0464591f9843a2fa48fbc16b045543c619790f0a3e3117c8f6c6e30dda15ca8f4c4ef09c2342288ac16b240d429623f8d04a11f11fc23c8d0484bf08c406180c1211e097c64a800b2162329423f8c9684bf423c06180c10e5e1cc412f911522ee329a12fc2312376423c63c832f0152302c1e790f503ee030c06080570e561cb4058877f0ff61efc8528c97208a32648588ca70cda2a6412ec2e70e7a16a412f825d0dad457e19783cf002600540d984a105cd4296847847f1949423e06180c10e5e1cc48bb915f015208c48dd90f503ee015c0058283214a08c48dd800b0506457c397908f188e47a420c4c4789d6311a8f4c21322be08c400591bb0506423c05490f503ee015c058877d0ff21f1c3a08c8b19760adc8f48c54a11f02a411891bb21ea07dc02b8c3b1922084c689908f01621df43fc87c723da47a617d8352988f1cac62384f123d147ae1098741191547a62778213221146868228cf6a14b48646168c0f19a231f4666820f23422fbc05880f30efe1fec3ce87e5214a19b42d384a9084606cc212873b8e760f4436b50a583ee468405887810fee1f7485251b7844610628afc72f044608c406180c10b921a940058418a27744ec67884e719f944ae666821d17dd435e17d8c7c8f131df405845c98e5e0fb639886c8850745d41948c7c846308c4639849118d508c686b80c301820a0c354862f0b92083c1f680a900ae08c460e8c3500ea034c3c480c301821aa439586eb0dc6194c680904509be33da3c4c1f701621e043fb87b701821cb45ff911f23f108c686b80c301820a0c354862f0b92083c05481f700ae1cac39682311806034c8d182a905ee00ac12984b917fe01e460b42a9a1ea302412c8bfe8463435c06180c105061aa431785c9041e07dc02b872b00ea08c4154878917fe13a427691f085530304396825304b24872118c0750462435c06180c105061aa431781f700ae1cac37586e30e5a034c329845f208a44ac129801104b20bdc8a584e90b4e02c43bf87810ff61fdc3ce87b703660fbc154512b97fe138c885c4e919e52a2e1e78a948463435c06180c105061aa431785c9041e086c1f6823103ee015c4228c2d1516333403a80d323422ffa86bc0c301820a0c35285c904361cb486b8333064e0cb463e8c291929435e06180c105061a942e4821b0e5a318c197832918ba317c614c36905e50a0e2e4821b0506177e2ef8335066e318a2efcc7506663342141c5df0b92083c10d83ed015207dc06080570e5a30a463a8c2118763344689908f00ea02c43be87f90f5e435c64882f705e6094c13182f918b600d45ff82830cba345a86bc0a9184201d40fb8057211e02c43bf87fb0f7e1e7406180b50e560f3c12c82e105f2424c0d885a719fa411425c8cf1085243062398ce09853177c2e4821b07da02a43958c2918de333460e90c119160f3c86b84eb09de44268858cf6a1af430464582590152307403a81f70186015c39580b10efe1fec3df82e70cda457a860c0a9183a01d40fb80c3018202ec02b872b0e5a0bdc0158253097233dc2758bff0c5e18f42358cea98531cbc2e4821b041e106427885df0152030c3958c2905ae301c860918f208a12e46098aa388522a8a860c0a903ee030c06080bb00ae1cb417b91d90056094c5c5807317fe18bc31e846b182530a62e4820f043630a43a08c2c985313c42ef81f700ae01d40588c290efa1fe43b985c904361d0403a80c10e5a31f417991d905f247f45cf4c298bbe30a285fc63d223d) (ReplayFast.packedGroup 6 0x422c1b14c5587a2169c37186ed09f613dc847857287a301a4395873107a213dc5c6c4b50972009488a43d187a20cbc62a85a7040a01d402b90f719e6035c27180b10f021fdc3db8b8d0d5218bc23c8ce3216231a41d682590555315603080690e561cc41e8832f18aa13dc25a84b9222b031c214911509b531562d3820500ea015c67980d709c602c43c087f70f6e3154354862f08f2338c858911f18d131562d38b8d99e613ec23c8ce287a3169c102807507a22edc118c23122950f463968c8323760bdc0548253171906ae0d481ab07a2460c1a58c551999460e034872d18aa44c61fe8ccca21f0ff466343d187a2443c1a59125999211e4917510f8e62443c39584f7096a12e421484db004a01a4063911581c643ea887c3d10b4e01a43969197198d315603a872d079e322c8dd8345176e0bdc6378cf704a6098c1998c55006a340402b80d709be2ffc058862f0efe1aa43fd84fb0eb6460c675509181c61b22847ccc7069644c21e8c5a7035201d439683cf07a248b48dd834505ee094c5c68bb78e5a0d1417b802b0e5613dc25c4b8d80ae338c6798c6909f6035c271833311c31aa43ecc62f17fd0f461e7823084bf0d1464342318b4e1cac39680a909ee12e40158479190e02be1a282f6815311e46794069815202bc06b8c19015e035c11880c301821cac396825f0422084c1e8917d0fb2308c4708069199a33dc68983cf176901a647087d9015e035c1e8917d04be0844395872d171a2a640348741245501a60fb80a9046246ec87a87d904be083c10888e10182030c05780d707a2308c172879f0fee1e4c60080f300ae01a40aa4b8d84be084405780d711c20f3c66448e18182030c11880af01ae0f4461191bb1922097c10891eb18f91f661e880af01ae45f4679825f0b4e02bc06b82131a010f468f8825f976e02be11880a901860304395908f015e304c82290b1242102be84780a9046246ec87a81f70186030402b80af04be083c10882132256443c058877f0ff61e743df87e50fb242c439587d9208a481417291f301e606cc1e783d1199a331c470920685cb30041728cd08fb32fcc6408cc505cb03cc1e781b284bf02bc84780a9046246ec87a81f70186030402b872b0e5a1f6410f821d225648c412f82e5208a2e34848879d0ff61dfc05891f923320f3c54c91150d2e30ea848c1af036203cc1e78bee971b03040618231211e087c89580a9237643d40fb8057171a4244058425fa4621f6410f80af211e1cac39681d3224a097c906904523320f3c54c869723ed4836678913b187313948be425f83a6449491880c1018608c484787d9043e44ac10e80af04be02a48dd90f503ee02d402b872b01621dfc3fd879d0f7e1f9490c8c39208a47cc07981b3079e48328f9cbef17ea457c9034c39998a0f3c61c5125a46203040618231211e1f6410f912b043a46ec5c691248fb308c48dd87d924620304061908f2256206c198825f07fe31ea3ecd2310462097c847910f015e02a48dd90f503ee015c05887d907fe086c40d80a9046246ec87a81f700ae02c43bf87fb0fca02bc395922923e64114912801301e6481c5fa5225985602a411891bb21ea07dc02b80b10f021fdc3c99224a45308c48dd8c7a8fb31dfc3fd87e50f7e1e7487a81f70e561f640d881af002648141e78cc519a241149038cc68fb307dc05a872b03a6481490c87d9198a30b482281d503ae331c5e58b9f0cda012425384bb01391f66395872d079e30e454c90450e821f6290ccc3b19a2424c1e782f903660044170520598fa2f666458741192102be847825f015208c48dd90f503ee030c06080570e5602bc1088213245e44ac916910f01621dfc3fd87bf24622f648228c47239247f63a08cf6a3930f3c12ec66d04b943de5fd85a717e9311e68985a721192f6615d8cae815f423c11881f7018603043958bd9043e0874057912b21ee47241729045216246641e791f9222a311a8fccc0109d62fd288ac05722290b9610e821f211e02a411891bb21ea07dc02b8c2f17e60b94079816b240947268dd8c8121622e32895d12b065e0cc466290b119a144ae8dd8c7d190242c487850f7815e2f6410e821f211e02a411891bb21ea07dc06180c100ae1cac058877f0ff61e743df82e5208a42c4848912b035a004407982e721ee3002895cbd9015e42443c087f70f26087c2e081f703560f3c8958c2ca1231df43fc87a7046246ec8fc8c2685cb2fcc6408cc501e64722057cbd9043a0b9491880af188f311c61d40af846246ec8478b8d015e06940d381d304be02a487a81f703aa075c8fb84e509d645f45fa8bd3174645e48488c4f05f2095c17087c10fee1e4c90951f7a11a312e26f8d0897cb1fdc3af4b8da29613ac64842e597b2087410f82312376312c17284a5a1e248a2172cbd9043e087462581a703a6423c12f80a9046246ec87a81f7016a015c39580b10efe1e043fd87f70f3a1efc3f28793224a30e48228be518764864618915f0cda129417284bb01060be40508b8c97cb06940d381d3043a097c0548231237643d40fb81d503ae484c5d98b8922f22f9261cc1d3185e07540eb8bd1174245e48488c39189944960548231237643d40fb805701621df43fc87a704be31f46138be9192247f48bc91249897074c847825f015208c48dd90f503ee030c06090b1185e))) (q (ReplayFast.packedGroup 6 0x80c02b80b10f021fdc3c981ab2236069431b8c9f0f5e338c2b1912517e91ebe0d58203066e01d402b80b10f021fdc3c98c9f0b521eba64fc05718ce158c5f380f30aaa05540b78c6c8f5f0cdc02b80b10f021fdc3c9877d0ff21f1c1f5872d0f5e02f462685630aaa056464f901ba1ce0bd264fc7810fee1edc02b802b04a60a9c317907a82b3015c8f38c9f17d605bc0ac4c4d8f021fdc3db877d0ff21f1c3b4833700d2015c3968c9720360be417a802704a6098c1528c4d075a1f445f990d582c6058280dc33706aa1ac467347af80d21cac39787310e5a0bcc17b82f90046094c13183210f5e13e42ed80c70aaa03842fd47af8f021fdc3db877d0ff21ebc19b8057189a00d414082a7054a0dec80d4637866e01d4101805701621e043fb87b70fba117c31b8c690d360a9c00a84628c6f01d48f7849b8842015c05887810fee1f7431b41a580ea015c05881ab00d21cb419c91cf07560bcc17b82f90046094c0d28b910936338a5c8c72b0e5e13e48ce85da89371dfc3fd875b0efa1fe43b9807500ae31345d080350935069603a805701621dfc3fd875b0efa1fe43b98b91006a43546348b930842069286ac05721a92e463bf87fb0eb61df43fc877300ea015c6278b91084200c40d2c1a50109446e19b80750406015c05887810fee1f746418c5d223632042b191eaa237015c88d51c98356097c67e8c4b192246ec63a83eb0bbe080c03a908b19e2158c8928c00a2931e043fb87b70efa1fe43b48c91237631d41f585df00d2015c39691fb067209543e882f7054a058c0118027075a0584600425f89fa097c8dd83492162452212fc06909fa080c8e491f704be48142b1855523b231746448be9242305bc906c3ad214d48168ff8ce309be339a8ffc4e709c233ca8fbc3290666317a12fc069239213f4101807500ae02c43c087f70fba1edc12f91f1190244a41a291fea3e313f410180750ac6476462e91eba24a2fa28ecc72f0e620d148bb512980ae1cb46338c81068a44a212fc4fd00ae02a421084630c5e11e412f86a8a3931cac27e85db0dd61b8c397833f0d52194c032919d8aaa17ec8a0c0e9018d449607983ad0159446612c90d58c7a2ffa288c693156906ae28881ab0e56411467584791a0106ae28881ab01ae3402847c631155d336632b85a58c7a2aba1d5c33923b106ae2888cf7075633340d5851119b200221d5c1ab0a22344c275807500ae080c19b80b10efe1fec3df83ab2376472464543ab8356144468984eb00ea080c02b833701621dfc3fd87bf18de0eac645866d079e096417343ab8a2231bc0d58d1309d601d41018057066e02c42d485a519420eac3578d108c7719ac36b46378c7a118a1d5c33701621e043fb87b70e5a1f3c17c82f504a62ffc152863b0c6e0eaa2d2c77f0ff61d6c3be87f90ee6144403a80570e5a0ce48ec82f305ee2eac17c82530062126e86a8085093606960d280168a2306ac2d28511211e44640059124a23306ac2d28511211e0cec8a0468f99920ffc65a45118356169428891190e56031425c8429233a1a3c91751198e56031488c51318e823422288d1310a2242fe06980d501ae332464e84051865144628881ab22621cac2d2904523d647c48fa8075040a3344198805701621e043fb87b7217e002463151f1801233128f5d1310b4a45068a0872b208a11e48c1ccc5195f0ffc657514180d21cb41fe8cc8a26306ac2d2908f8e82423a88ac429221f038c26d508f8e564114678908b88f23422661c6351a2d1446034872d211614448dd90e518f9144684585a50e56445428880c5068612e4913922e8d1f11cc6614511a22a06ac8458cd10b4a443c28885df06560cd43478c5e8a231cac39682f7005612dc25d82f305f21b8c82286eb0cae47d4102807500ae1cbc39880b10efa1fe43b987eb21aa423c8ec80990d8a170c89891410a2231ac31e8ce6a2631a2c3469143034e25e2668c81b19a1422e84580c503561cac2d29119a08a12e42148741218343046785115a23248b2845d10f211646ec90f922ca21f035406580d7190e32748ec8ba6a11706ac1f585df0b4a47d4102807500ae02c43be87f90ee61d0484550d580620222847cba708f22e82845c0750e561cb464882f305ee0be40158263096e316c25d90d5006a02245d84cdd8c6633ea2d2c1ab0b4e33742d2919f198d406e31d86370dad33762d381ab19fa01a43968741221d16962d382318e8233f20d5c72b046206ac82284f719b90ebe80d87c0835708c467b85a9035601d402b8d0101ae137c2d2832306920d2c1a28c6f199a322c12c820301621dfc3c087fb0fee1efc3db82e7214619bc1d745a584623404034872d0b4a422c645908f040644c2847c23119ee01a439691310d5218bc26f80d700ea015c19780b10f021fdc3db847919d642c488f8c6ea1171a94034872f0e621cb417982f70046031c1b786c88b4b08c42d28d0099b30ffc65d45c980d242f22d2c23109f611e467543d181aa032c5cd423187a20d2c89283d106920c8c06285a50b4e08140d580750e5608c42e48c55a08a12e42148c5508f2121466a4c5599ce2e362398cd88b93015c6798c6901ae138c12c80b117fe1dfc3c087fb0fee1efc3db82e7054a180c1d7423187a20d142d3823087a301a4395873118aa2e3462a86a507a2169c0348cc70b92) (q (ReplayFast.packedGroup 6 0x137c8844015884611e421285df19aa005486447d98672450200ac72b208a01d4101805701621dfc3fd87e5034a123c00a8baf195e080c03a81a50efe1fec3ce82e50aba343a00ac06500ea080c02b841d002a1f642354cafa40e47f25d7c77f0ff61f940d280751a164522212c72b18ca0cfc3548065208a18bc2128caf0406069403a806900ae0ccc058877f0ff61f942488cfb094612fc5d780e3018d10962128caf892231ca39dc72d05e60dbe1b780c6884b0054101807500ae0ccc5ff442388f2069403a80570e56031426e8caf199a3314102904509f6331c2ef8cd101621df43bf87f90ff61dcc3ce87e52372001c0098423084a06cc8f4873b18f947a639683ab05e62e7c17c84bf011146e690384a318fa12fc1d58b9e9a171d0467b8c8b09460eac25f8baa995f11e402b81a5195e137403a82030bbe02c46708cd52192123c26e90c10e822fec2ae8d0a99c31dfc3fd87bf0f3a080c03a908d2292457c67050c998de1d0463a4ce18efe1fec3f2879d0406137405c81a500ea42348a484a3079e12ec25e84bf036233845d881d3217f013404e4cd599d61d046784caf8406137406280750e5a13dc27d8ce318ce0ccc058877d0efe1fe43fd87730f3a1efc3f28a8b0946001c8af8ba199020eac1798ba105f20222545c333017201d425d84bd097e33545d083ab009a3204864809e8d1f31741d58b9283571cbc2fc81a50e561cb46898c3b2292178454541a5834a42fc034872d0d1e43940d5468f995e1a3c90d868f00d247a2347ccaf0d0e1a3c0d2872b198a47ac8229198995f06940d58cd10b930d2c2e441ab834a06ac6644ab58aaa17ea0d5c68f156a06948dc8caf19a213948f7800b192a0cac0d551ef80d246e4396833b07fa069455a868f237232bc66884e5225606aa657c72f0e620d2467f86a5198a32bc36451b980d206948dc8cd109ca47ac8f48008a3d7177c0d551e98e5a466a0d5c68f0356069403a805723cf33142b1855517de332c079820102de432a8dcc1ab156a46748dc91c98e5e1cc41a59176a3731a3c0d581a524154676034908b98ca0cfc845468f956a06943478479233a41ec0058cc8a0f71cbc398907aa33b11e434781a5233a0024664518988be46228cec47908be2ad40d29189069633228c1c72d03f20ff46165143880a332266cccd9083a108405490ad8e5612e266cc4ef00ae42b42314ab5834a06ac27c84fd156a331400481a5035613e48c18ab5834a06ac27e847919920024347c1a508f21a3a558c34d0d1a2ad21a6c72d22862ac20d2c1ab00d2069406480d50196035c64e90b1079e336488790e722fa0d328c5c3ad230f19b451e434da21e17043968ce719e645646358065075a0d3451e866d1a11443e27c8ce6a1cf018c19d80c698ab33cc684866d18a942c65d383ab190d336e64883ab1761319637586e318c933660d280d7214909763df825c98ab117c37586e30e5a33646354b8d8e5e1cc4272907b211923ae39584f5097210a45c6485388fa11cc66d41a58e5606ac0d284f518a90b9e39584b90852009425a87310676443c06341a5834a080c0d582e709ba47fc4298ce30ac615545fa8cf502de23ac67f8cfd09ca33ca67fc349216123ae5fa832f241a31a2429c1ab034a0b9c8ff84dd079e13ac26f849f10a634241a48c2290a71cb4429872b00d213742ed88eb069a439c63a83ad147923ae1f585c10e5e1cb4673855508320934475915902de33fa1a6c6eb0dc60cfc3548b910ca50b9e0d2832f040606ac03a805701621dfc3c087fb0fee1efc3c9834d05ce0974671856317ea03cc2aa815502de33d2173c34d034a0cbc03a820300ae02c43c087f70f2606ac61c8cef2042327c17390c119c6158c5fa502186921fac8c54cef80ae33c4873855501e605540b78d0e8fd70cec67742e78e5606ac0348c390bb617740d2832f00ea080c02b80b10f021fdc3c9877f0ff61efc3be87f90fd60f3c2e08c9f04b20b9c24e90c121ce449435086ab204245668ac8bf6a24b015c3ec50e799e2158c60050c1840601d4892508b80ca2e42470c05711c130e627c84fd19e10d360d2832f00ea080c02b80b10efe1fec3df834d015209761e7832f00ea09725dbc04b01450d360d5872f0e6230e41a68bb719fa13f483dc34922ed2ede83d834921150d3661c81a5065e01d4101805701621e043fb87b7069a31a488f863519f50d360d2832f00ea080c02b80b10f021fdc3ee877f0ff61efc3ce877d0ff21f1c16a83eb0356457c23c87af176e0d34231862f0d421aac1ac8c9c987330e419d80a920f7069419780750406015c05887810fee1f743bf87fb0f7e1e740d5915f08f22eda61cc45f03561bac3718c3919fa13f4632c33f230d30e60d2832f00ea080c02b80b10f021fdc3ee877f0ff61efc3ce81ab22be11e45db833f1a112ede02b87af08c618bc3548d088f5f13f468441a5840606ac03a81a5092e1ebc6328bb723d230e48464c65892e452c626c4e1190d1ebe39584f5097210a420e8025005641141f580570e5a1ebc8dd8bb705ee177c19c80b10f021fdc3ee90c118ca31346334c6580ae118c239863d18c91ebe24b91b8834b47240d284e509d633ca0d2d1c9066e080c0d5807500ae02c43c087f70f2606948dd921f0c6f32042b18be901e615540aa816f191106968e4833700ea) (ReplayFast.packedGroup 6 0x1c8ba801300ea015c6358cc904b2080c00a8bfe88470cdc009872d18d6321c6648333068a0bcc10182f90fb50cde0038c9d0027001c39787310026137427084e509be42345c691c90d92139427084df211a108c26e81a50e561cb4352834522960cdc8228563198e31a45fa84a7879e0e061d68a34866f137c27084e5211a137435086eb0dc6194a07ac72b2225004e00380130012001c397873100261b1423c81a500ea015c395872d01ea0cdc8dd84a510fe080c05887810fee1e4c1c086b10e822a6c3ec83cf0c6d0e0600983372376129403a8057034a11e4003872f0e621b1407a887f040602c43bf87fb0fca1efc3ce81a30e561cb431c433781ea001c397873100261b1423c81a5066e0e041018201094e1d621c0c0130bbe03d4003872f0e621b1423c81a500ea015c3968baf19a2318c43f86b111c218bc3e78bff05f20e025d7c0130bbe01d402b80b10efa1fe43e380f5175e1ac41ac4baf8026177c0d28479000e1cbc39886c501ea0cdc63a848f1a1e15748608c0090ff1cac6688cc518fa1ac4822887e8fb701d402b909c8c73423464891df22be2a6c28484a2866f1bac3718cf10cae238207ac0070e5e1cc400986c508f2069403a8057192a325c65387db04060cdc8dd80b118be1e043fb879301ea05663a08ca081eb158c2aa8158802701a4396919708f2001c0d2807500ae1cac3968baf002646ec83d828309fa13dc27d875919c633ac66280f51901004e23c8013040608043ac8cc5094f158c5f7401388f22ebc5da8007034a01d402b872b00263314631904523b20c9c6638c7d016209643bf91250ff61aa4350879d0fca02dc35587cf05f20bf417d8b9f1892012c04f809b0976074c25382dd0361004e003872f0e621b2403a805708f22ebc19480b10efe1fec3f2879d176a0694395872d0d422fc41e781b31536004c0088509224a128c31c4bf188f22ebc5da86a5068a12446474bb580ea015c06284fd09f61d646338cc5066602c43be87810ff21fdc3e387b7176a18bc35186ab06b12ed66338057223e44a25d7c00700ea1cbc3988c95192e080c27d91d919fe31e462f91f704b2449436486a097431a2c58c48e18d6206aa43fccc70cda2c7a3edc72b0e5a47446538a990cdf1a2c54d41ab8e562c7c3498b1a800f01a4003806323760cec0d584dd0cde1f6c611887f19a213ac173487fa3ea069403487d91722339a3edc66f09ba139c173c2e719e519be26e84e109ca137c8468cff05ce338a0d5c007067601a40d5866f0406450c8c1466f800e0cec034872d07fa19bc0d58007067646ec0d2807500ae1fac611912b01621e043fb8793199244c43ed47eba21e1cfc3ee8cc90e821f623eecd090e7f13ec673466f8356429207ac3cf01e906ae003833b00c601a433781ab040645048c141ab8356001c034833b217906ae33780070676018c03a806900ae11e489580b10f021fdc3c981ab0e7e1f6c6668b9119891f6e19d91bb00c60694034872b0e5a1f6467782e70c6e0f3c54c866d1722338a31bc0570c6d1f66395872d19d6322c6899045079e2ed467b473f99fe408467541ab80ea015c3378007067611e489580b10efe1fec3f291bb034a1cac396873f035631f46688cc5208a1f64663473f8cde1fac00341ab8cde001c19d806300d245042e08741035519be003833b00d21cb41fe84790cde080c3ac84f9198919be23c8007237619bc25281a500ea015c395872d01621dfc3fd87e50e7e31f46628cd1208a13e46638ccd0fb319b48dc8bf115311cfe00391bb0cde129403a8057016211e40d2872b0e5e1cc43968ce10e821cfc1e78a990d161afc54d473f991613e4640466f800e46ec0d2807500ae1cac39684fd09ee13ec3ac8479198a32046758ce3079e0cbc07aca99016219bc39f877f0ff61e7407a81b28eb3080c1028ccc800f01a4396919b000d1cee1ff840518551a5e43f80b081ef0cb48514007800e332400381a500d21cac07b84dd0e76422c3ec8ce7208a158c8fc8d090eb20eb434b8a628fb313bc684473b8e561cec8fa8d1309de13ac8d08cd48e7713743958c65208a442c68040f78406001c03a806900ae03dc39d908b0bbe02c43c087f70fba1e4c6848cd9193e03dc003873b040601d402b80692116177c05887810fee1f746848cd90b8243048ac473b834a1cac37586e30e5a031427c84fd09ea1ebc8878c6b19e6195c31e8b190cda1a2c88d8c29163503de1018075000e1f6407b806918ca0cfc35280650e7631ac643833304b223823ecc0070fb203de8988d0081eb03dc07a86d68fb3080c003807500ae13dc27d8cf318d6339c210833301621e043fb87dd08c6005631a8d04800f005400384dd09c2139426f919d2119001e003801500ea015c3ec919d0bbe11e48f347d989f242a2212c7db0ff61f92003c01500d2001c26e84e109ca137c845908c800f080c00a81a500ea01a402b872b0e5e001c2ed908b0bbe02c43bf87810ff61fdc3ce87bf0fca1e4c23c842519de327c03290450ac6155486091f30bf61f6488d4a8b8672031a212c47918ce43045f98559091e33a2003c01509f213f42ef800708f2319a003c0750406015c058877f0ff61f943df877d0ff21dcc27a84f9018a069439684791872338c54584a7094619b40038ba0802b11e421180150922333a211c72b09c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c90e8bbc86771cac396806903a203ec07690ab00ae096400b803317660eb485142e58e561cb403481d101f642ac5df8be905ca317219bc00708fe307a141d175050631e2173c66f18d62fdc5ea82e582ce2e720abc4fd02ae42ac37186ed2359055e00384fb183211e46094035800e0b5c3958337006a33440ab866d198e41149044157806a06cc19c8c7c806b0cdc034872b0e6200d40ab91bb06760b9412f84b5097244548734157806a001c034872b0e5a0b9c0ab90450972304c01481d082af0b9c19b85df006a001c16b806900ae1cac39686952156074417280ed01f60ce43b087db0cda31a45fa8bd304b20eb40b381570f2a1fd43dc8cdd05551f6e8558c8317d2081c39d476180ae30046488c75040e0eb485d8ada8e771cac396806903a203ec07690ab000e0b5c02b807909d619b462e8bbf17d2059c1d681530f2a1fd43c180b101a6032c61390df172d1a5600380690e5a304c12f806506720bcc1b380c685cf0cdc2ef8035000e01a402b872b0e5a0b9c24b84b9005600a420e907f1842301c87684ef08c61f843f787bb237a001c02b911f18110b9e01a872b00d20b9c2ed845f066e177c00382d70dc61bb439d90ab05ca15bc19c85ef0cde1a5423c80a90cda321a34ac069170e42ac00382d700ae30046488c7518760eb434a473b88be44ec00380571842301c60b825f0c7a10848e78463180a1f8412a87ef0f760a9a173c6e308be1bb423c876105cd0b96395872d0e75097e003920e806b001c16b872b006a097c8dd87db0fba321c33682e48fb7031405f833705ce1cac396806903a2009c15986eb0dc6117c32642e7800e306212fc007006a108c00980c5066e01a4395872d0bbe0b9c60c90ab03a2009c07680fb05ee45c4337825e8847031400382d700d21cac39687af09ea306467981d10cda009c17b8c8685cf1b8c22f8035000e1bb43ed4035866e11e417380352376001c16b8bd9174219b43a084229743124468b4035800e11e41738013066e177c01a42e7818a02fc00382d700d230e45c884f505ce19b4671403581ae1374062806900ae1cac39680352156074401380ed01f60bdc12f8497208a452c6338bf317a201dc1d6816721f9097e26e800705ae015c12f807701621e043fb879315b619b46348bf511d62f4a56dc05718022f7c4758c7484bf1374062805700ce097c62e8be900f20eb40589101224100d606b84dd018a001c16b80570e561cb46098c21208a463c60b91cf07560bcc03c8c0517160be40588035097e453c0444a9b840e30045fa8a978cda2fa2475c3ad2221212e648863d18b9172627a800718421d0460e4337800e01a4395872d067e0cdc2e488eb067e212c35248eb867e1724352806918ca01941b1484b80d20dd487345c9800e1b8c37684fd09f6172423c87db8ec230622e4c00709fa004c27d84dd0cde0cfc02b82e700ee0cbc058877d0ff21da42e44761a15615ca39fc33318b90cde6078cc9219e074401080fb066e13ec854473ba19e074401080fb066f0cdc063466f800e01a406980cb01ae30cc5d390df183118e690e8bd48b93001c03480570e561cb460990ab03a22fcc07d8bd1070300cc0b3806a866f038c07481f48367001c034872b0e5a303c0d98c7c85cf001c034872b0e5a304c0d98c8084bf001c034872b0e5a305c64181b3a24e0742009c20704162fec8558c1c800f001c06a80d7193a004c00380d30e7506966318cd10e561bac3718657198a18f458c401598ea330c678401380d2069400380d50196035c009872b0dd61b8c3968c9d1992342485883cf0e822a64680866d0d2633cc54b904509ea0b9c32b4013800e035c06580d501920694034872b0e5a327466490b1067e0f3c42580c700260aec65a401389f61cfc39586eb0dc61cb463580150ca62a5a003c007002600242e48013866e097c0d984dd0026001c0d2872b0e5a332483d83cf18d618e4673904519e613a41c091588c7306cc00984e709da33cc4758d0084bf097c19b44238e56442219bc1b300261cac68484ef09d60b96673904519e5097e0d9800705ca31f4626914b092e13a412f8c8a85cb13748ec41b3800e06cc00485c90367004c66482e50366004c00381a5079e1cb43958a990e5e1cc4362866f1a110b9617291bb0026321a0d9c0130c7201d402b8337000e0b948dd828301621dfc3fd87bf0f3a108c6648013000e069403a83cf036606c400880f103a60b8417c82fd05f62f545d38c5320f6013c05c809a884746ec64342e5802618e419b807500ae108c2ef80b10efa1dfc3c087f90ff61fdc3b487c70f3a1edc3ed8a9b1992069400985df0e561cb41e78a9922fa0b943b08c7485cb004c31c8075034a0f3c0d9800301da1cb4395884b00d2015c88f806b15b6058c0b082e49537004c66487db002618e403a80570846177c05887810fee1e4c54d8c75193e1f9254dc0130c7201d402b84230bbe0cdc00381a50e5e1cc464386c51a122a6c317868d03552a6e058877d0ff21f1c3968bff04a6406a3edc0130846001c0d287da90ff0bd417c87ce8fcb1d0463747db8dc61bac22f86570e561cbc3988c6b0d8a342431e8ba1163518de02b80b10efa1fe43e387da8847004c31c807500ae001c211917501621df43fc87c70c6e1cfc19b8c6b04b21f6e89291ae8c73080c66446378846) (q (ReplayFast.packedGroup 6 0x126e0eb8bb087e3039c03082e586be031a0d8c0b90152097c397838103620b9427c855d0be64572172c40b06e632c437186eb0cae0b946318cc919a2333c8ad866d0d5a2d12172c72d079e3304118c66d156106c612f80a909ba06cc87a82310ac644b40d88c6919c60b9488c8cfc83631b8c05486eb21ea097c1c082310ac6195c2e080b903661cb40d88c63198a334431e866d034a2abc0d3913d12f106c689684dd0172053c395872d079e126c1f88a990cda30ec06d80b10efe1fec3ce87bf243206c224dcc5522b10fc61e786e30dd6195c89684dd0e5a0fc4336825d155e1fec3bf80b101b6309431e8c2e87e3137405c806118ea30ec12c80db01621dfc3fd879d0f7e0b8417c9093035a03b40788bdf02f20582118c4ff08be0fc4663823119ed0fc639785f909ba06cc1f88ccd18de344c61a8d010fb2016c211c0db23aa09721f8c72b0b4e1fac1f88c2d19a217843368b0c87e31cac39683cf0e822a542f08c3a8703001c39586eb0dc61cb45ae8b6916e62e0c1e7866d1532404c2b186570b4a2dc219dc6530d450cde07380c685cb33cc06d8c308507001c5ab80db16ed097e0038b5f058e31ea0d9c1b3065e0cb463141b38e7e31f207ac5a7197502a619f837310a21a8a034c5e10b9500de3fa878c806b13f46324007800e467c396806907fa001e003806900ae1cac3968035006e303c42290ab03a20cec013802901da03ec0548cc7208a12e466280c509ba13dc27a81b305ee1294666807704120e0405840a9800e00dc4228c0f0e561cb403481d101f62f2c0b380350676469c16b80790152318c8dd8c7d050619b466880f5234a0824666815789fa41ea07ac4dd09ce33fc66240a980f2001c01b8845181e1cac396806903a203ec5e58167219e074c01a833b234e2e743b587fb0eea02a40fd8c2d1992437c5cf84bf010d02a601a8037000e2114607872b0e5a01a40e880fb1796059c19d8b9d0ed21fe43c780ed00ae055201bc035006e02a407a872b208a001c03486e30e5a1bb40ab83371825055e395904500d21b8c39686ed02ae0b9412f438180ae1e043fb879308f218e45fb4157800e42ac0ab40f589ee41ea054c72b006e411400380a9002613d4856866f085242ac2ac8853182502a601a91f70e5600dc8228497000e01a439680a901ea304c63380d52156074407d8694815300dc395904500d21b8c39686ed01520cde85582e583a200a425c84f50ae502a6054825f800e055e2e48aa3215902a63959045000e01a427b90ad005210a483f8c1108e6304a01bc00705ae055c01b91bb04be42ac54d8157006e46ec12f872b0e5a01a40e880fb006a0cec85590f10152015c1728bf517a6320c019816700ee42d405884dd171a33ca172c157006e46ec12f872b0e5a01a40e880fb006a0cec85590f100ae01e417283f101610b9600382d723760b9c02b877d0ff21da4172866d07022efa172c77d0ff21da402b838117bd00de0548157006a001c034872b0e5e1cc439685df006e42ac86781d101f60b9410381fd00262fac6008bf317ea2f8c27c85db21be155412186c517ee135c5c48bf90d6212fc8df88f485cb00d40ab80a90bbe00dc395872d00d2074407d833b21561f6c0ab85df006a02a401b82e5066e0fc62758c4a866f0e0c03c872b0e5a01a40e880fb01da0cec855805701621e043fb8793066e01e402b90e8866f015c5f58bc311d6317a172c72b0e5a01a40e880fb01da42ac39d8760806f001c610825f1816305c6098c0700f213ac01b82070026158c5f0403781aa001c16b80570e5a02c43be87810ff21fdc3b487c70f6e00dc5f083ad0d2e0a94344825310fd00de06a80070e5a00dc01382f505f20d543588c18806f0194003805705ca1f440358c05005e00dc131802d084e3042172c06900ca4352054c157006a001c16b80a92376097c855833b153643c412f872b0e5a01a40e880fb01da42ac22f913b000e0b5c02b82e500f202c43c087f70f260b9c19b866d243a2f7a19bc057243a2efa173ca9718010b9602b8c8317ea2f4c03b8167219502a622f8007066e42ac05480130cde11e421140a9806a055c2ef83370676117c89d84790152342463580790935082e1f8834c82af00d40ab907b05ca055c01a80070c6e42ac17382070416004c337855517f2123c8ac42e7806a055c1728637215601a419d872b0e5a074407d90fb068a03b48fb80570ee231745f38bbd18d201dc0b381550f1e1e543fc87f50ed21e0c17380b08ee3055c3958069006a0b9431b90ab06761cb40e8802101f600a48fb877108d61a523b8c1570e5601a401a82e50c6e42ac19d872d03a203ec87d834501da47dc02b862f0fba447c03b82590f7644943f787710f2e0b9c5fa83ad02b50b9e26f82e68d2b2fcc34a8bd08fbb2efc34a8be88c6f47dc0038c0b182e304c60380d50c6e158c2aa8be11836081c9084637800e4764604825900f2302c06a8013183a468c31b42e582ae00d483d815708be0cdc855866f006a0cec395872d00d2074407d91f723120d1417287db98d22fd45e98695875a059c853466f800e01a439586e30dda081c0fe801317c6176c1e8c5ef0add0cee03480d301aa445c1e842e58842139c03c91f70e561cb403481d101f603b4855805701621df43bf87810ff21fec3fb87690eb61e4c3db82e50676) (ReplayFast.packedGroup 6 0x12c03e81eb01c22d4404d80f103a606b203ec3cf0406001c395872f07e213f42ed90c70bf60eb42ac8b52802b1cb400a80c103ee01f46078c17180e01e402d83330152483c61091cf07560bcc2758c0517160be401d81a5005e034460c41a5897e3062054cc070666016c60b807903ee030c060872d0d52306431784df034a0eac17b8b8b04a602a20d2cc171832137c06080c30d5218bc603800716aa07dc05a80bb0442034406d8b8b180601040d981a484430ccc02d82a880fb01f412f41b3846601c20d2c0c3018218e435240a981a22ffa03ec07d000e2dcc1638cb080fb1cb400a80c100fa0bdc01586e30152069406180bb0dd6193c235407d802a01f412e80a90bbe1bac371872f0e621cb435f864f03660f3c11886eb0dc6193c39787310d7e1cb463a8c011a2e0eb451d865f147d06ce6488c5d0cde18cc647407d84ba02a40d2845f002a08840d982d50756117c37586e30c9e01f20d9cbd9079e12840d9425d8152069422f8015016a0304396820f043a0b9c89e8381003a010417b825c870302d405d815f00e10976395872d17b20f3c12e87d90e82253424d8c3a84bb1cb42d38c47186a2eac33681d712a106ce395872d147a28d43368c468153069400a81f70186030435486a50c5e02a46348cfb03662fd412e872d1852320a12ec3ad01e60ccc02d825904b906ce679848d0aba33d2054c01501860304352872d185218dc00a80c101861aa431786a5034a01d40fb81b30152084c2e4866f079e0e045f38c6b184a016407984df01b602c43bf87fb0f3a06b40e986388703084c0038381075a12945a9438184b2016c06080c30d5218bc0fb80b501761b6c39586eb0e621cb41c08a3d146a0aac269849f0f761edc213804d0fde1fdc3c287c101620b8414182f9244601c416190630c4e116a337c21300ea07dc6438c2718ba2fa426f80db00b60eb434b45c98e621cb426b81f10cde0f3c1c0868f075a31ac61285c917251a3e3968be317ee17245c4466f990e309c62e8b9717d212fc0eb83ad127902a631b81a508be005411080a90186030435282350c730db491140a98e6202a426b8639079e0e041d6876c8c731cac6438c5d172e48b425f83ad148918de00a80c301821a943968c29002a087410781a508be18dc1e783f1041e1cbc25346378e5e17e4395872d190e309c9168c8b0bc2297c1f78a948b93075c25f894a87e31cbc2fc80070e561cb48098b7b16ee2d5c2f08a9487031cac3968a3d146a127451941a5834a097e0038422834b1b8c00a80c318ca1bac32b80c10e5a06946348cfd0d360fc40618c6519fa08748fe41a5802a030c63285df0dc61bac32b913b225a01d40fb80c10e5a172431b82130c72097c16a91cf07560bcc17b81f105f2094c1c0866f18ce2f9c612868f187a108407981d70076033400b81a5010919be1d68bf317c62e2431e80cd17fd0e061c0916122b60e06395872d147629840d3894484bf1b8c37586570e5a097c1c08c6718ba31cc1e7866d211d18e637186eb0cae1cac3968c75180233c41d68d170c6a28ec53091df034e0eac0f889448c6f47b42e4c01501863194397820f043a0b9c253c2c7082d0fc65fa83ad147629ec1e7868b190630a453e4381875a129c1e78be884bf1cb412f83cf230d01f639787310d7e135c05483f1070201f41d681ab18d61ab4639438187021696349916a87e331d41d6872b1a12336c62384bf14890e063958a6114f6127452542e7800e2e0c0d8c74116f5005600a872d06720d9417941a597ca1dda054c73109ae1cac39690f717ee2e2401ac4bf150e0fbc522402fa3ae022200ac6eb0dc61cb400a802f241e080c1008759198e318c63e8cd117de158c3368657198a069431e81a9155d00be01a8c0f040e004c0178be0806b080c100875917de00be2b18034802b43d400380a90362483c1c08015084606cc39683cf005e31a45fa8cfd00b6096407983ad147a1a4c12ed203055500be1e781b30e561cb41f880e7005e097454c82e70cda0eb463a425d879e0fc4073802f00fa15542d28c7517ce31b412e805901e61fec6308791081605540b68c248b4b0eb4252c2c717d9128603e87d90e82102c660407d8b4e43dc1d68c6e805f0f3c395872d108228d451e849f05ce19b425080f318ea0964860815b0f2a1e4c3fa87f70ec61f0c3cf801705c206b4017807d05f2074c04d8bb0802b001c00a8423894a2da200ac6e303621bac32b8381241e02a439683cf002a31a45fa8cfd0d360eb451d4015870206c490780a9036643d41e78423002a1b8c37586570eda129e39683ad17e6300417385a488470f3c395872d08462a6451a866d094e31d2211c3cf227644b400a84a718ea31ac2118c24894f44b412c83ad17e62f8c5fb8c0105ce18f406d875c802b1b8c37586570e5a28f451d866d00290fc6003872d16ba2d4c8c58b82870306c490780a90366001c5af8c7d18ba2fa402d80f3075a056c3ca87f50f720b0c62082550549097e648872b0dd61b8c3968c810cae212c51d8a6114f60f342d4873d0c7506c60548007067e06c412f8b5483630cfc05483810362019427d8b91067e0cdc1f844a5858e32a21f8c0070e561cb45ae8b5316d2404c2534381867e001c5af825f80be039c0d884fb018d06c637186ed006a15ca054c25f0152483c1c081b107e1))) (q (ReplayFast.packedGroup 6 0x4e00a91a9002a004c855800700d22dcc6638c9917ea0afc16291f700b231a462783ad04aa0a943dd87ef0ef602a410690df219e2e8c0e980b180e6033c180803b010902a600a91b280d31cac396806900be46cc10680e50326074400d807080d3001c3978b69083201e410690cf03ca074c86f90ab000e2d8c5a990ff169e2d441948059040e00e403480850eea1fec3bf823116ed01a600382f905fa0e0c5af4015800e005415d82bd16cd00560098015041a1cac39681d10816433c01a801b004203a41208070806b001c5b34015800e108c009872f094e068c16b90ab000e1cb45ae8b7316ae2d4c19981fd075a00545c1866d16be0ce417b802720fe08640d8401580f2016c003872d067e2ddc14184df01621e043fb87b7002a0aac129825905ee2d7a00ac33f000e18bc35484fb16fe18d45b84013800e004c00a8b55057e303200ac013000e0054009872f006a01a415f841480d301a41e78035002646ec00380a902ae056415b8b6682b3001c5b1872b0e621cb45ad831b05c1055e0038157202502a60038b6316e61cbc3988b830d8a0aa2034c0132376001c5af82bf18f500d600982bd000e0aec5b3401596d20afc65440138e5e1cc400a8035181e305c60591f700f202a40098c1909be037403486c5181a3084603805b000e2d5437586e3058a30143278c1f04aa18cc1058bfe80d3301c60791f70e56084c27e85db0bde306c6058c1901ba137c0038b5501ca016c03c8c0f0e5e105412482c5180a01a41038be10ac611d46094069800e2d5484e838105f245145c54013806a305c03c8015181e301c8fb8c19181e004c605805b183a07ac3be87f90f8e03741ac86b3183d00d600a872f0e6201d401a8cc718c63254034815919a246640d98cc90d8a03740d4825b195106a66688c630dd61b8c1008bef0ac6195c66288e10c7a06a41a6425b800e2da41628c4904aa0c9c02d921517fd06ce19d815998c632540038b690e56056410984fd1992176c2f78ccb036631241628ca8836713f403a81b304022fbc2b18475198906ce12a80dd09be0c9c02d823117fe1df431787f90d421aa43e386ab068a435c1aa415998c601d43ac8ccd09d232a464a800716d20b146248255064e016c3978731199203745ff862f02b20d140d94159992a03746248c7d05f605643e74069806a00546638c2d00d246646688c9501b207e4631832700b601d437586e30e5e1cc4360864f199e0a9c31991230b522ffc34b866b04b60eae38586d6867733342d382a799a2325437586e30e5e1cc4360864f199e1abc0d5406998c601a427e872f0e620a9c0609176854f3324395872f0bb617ec2aa8cc508ee333a0acc6b3199d01a661681f900ea325406c805b064e333427480b10f061fd43f685a700d2332201ac075002a080c8fb803502b231a464c8cfd19e6016c27280dd0d6202c43be87f90f8e0d6464c4159806a005405481590e5e1cc436291f7040601d437586e3082a0a9c19d864f21a61cb41d583ef0a220d321d5c5a514f90cee39787310d8a001c36d86eb0dc62d8c62f8c9d058a31143278627194a18cc356834d167606ac1e6873d0c2a0b9e2d486d68553001c3968b5f16ee0f3c33691aa854f1cac10980071706329c63a8d0901ca0b1426f80dd18b60b9c1548bb105f20bec8a28c9104920a9c2ed41598e5e005420a80a9006a0cec3f2833b02b21bac371872f0e621b0432787411a221abc31991cb06990e0618080cf21390cee0ac91f7040601d40038b831a26064c16291f505ce2ec4020800704ba2e0a173cc5b019e0c04154415982b2329a170c2fb133d0aa68718c74854f016c39680c50f5e0bcc17c909884bf016c1534035802a1cc43968035068a0bcc17b802304c60c8405480e104be1cc400a8035068a1cbc8bf425f818e13ec37586e30e5e1cc4364833a83671b243514035806a030c06086a50e5e00541f64035802a47dc1018075006a31a4641805b04b20f3c8d981b3000e2dcc020825d032632c212ec0e50443017c03841eb81ba138c05841b399063264398872d063a2e8c17e80cf05c21efc3fd877f016233cc26b850113390696384874280fb1e0c0584035802a1cac398807d034a31741e780a9006a13f42ed81b304420c6c1628c608367317c62e8c6b0e621cb418e84d7172612fc17e899c834b005403e91f7040601d4395873100b602a401a84fd0bb617bc0d981a5079e096411082f9063607ac17082c50f8a1fbc3c28cb50463137c4ec42218082039402f9145048601c20f5c73106360b1464941a5a3ee31e46438c8901ba06920d9c4fd0e56176c2f785c123ee1cc4396831d09ae06cc1e781eb193a2e9c17e89a3133e12744ce41eb89be07ac5cd8ba901ba43045c4847522ad07ae26f83cf01ca017c39680d1097e43044ce82fd05fe2fac622817f008a01c20d9d1f718f22e5c6438c89019e069626f91f108ea320201ac0350082039402f91a9032601c201ac72b0e621cb418e84d7006a0f3c0d981a5193a340417e85a7133d06ce398831d0e561cb45cd8bab0b4e267c87582c523510696395872d097e267454382fd0b4e328201ac72b0e5a2e5c6458c870b4e00d2054c015236501f68fb820300ea001c5ae8b7716be2d8c02d80dd09be0f3c12c80b10efe1e0c3fd87f50f3a1efc3e982e105f20bf417d8b4f16b6) (q (ReplayFast.packedGroup 6 0x1d2c39c4bd58aee14fa5e9c07300ee2f4613e830697971b4c30e4bc38cf21b2222ec07900e6131a22ac455003e11725dfc6650d752ef602684cd176b10a422b4bb3a0ba1b943134bb186f60e4a5d7c6f30c292eae2e185e6975314842a34ba78a42152a5d1c09909b52e86226854a973f160c38d4b9d8ea60dcc3604b978af21c6a5c8c70316a52ac614b83a890e31d542f9484f8ea21ce2405c70310161c6a421c6f10c4e1894029842b08ad202e40585750afa21c4419c51f0a8d204622686149017202c43e810b00ea01e40398a870b62078443886d510662042405c80b172e2ac2405c52710162244085807500e607844088843109e2e440df906f0b8216e25cbc07900ee2e5a5cdc5750be52e5e4518b938d1619d25c8c3eb0e5606fc1f186e1201d210e03a919510852e363aa8249082d202e4058871171715e45b9480b821601d4039880b03c220425c4c43b0a89202e3818133200a202a5c3c1bf0b712e0e1bc839496ff18340164b7b80ea01e45bcc5c30b5d2dde03a8079150d2dce381871a96e31d4c1b9841a854f1bec1534b6d8ea61ce25b4c5390d9a1c6a419c13f10652d9e365861890670e544194b63827a152a3c2c60d0f092d7e29085b696bb06fc1b7c5270b710d761ae836e96b71b6439c4b578b1617ca5aac58b0bed091e1238237018d2d4e2ba871a96a304fc1d34b4f823a07825a2c3c108352c660c881ee95b71bf439c4ab19136229a557c3b70a012a8e03c8077152d2a6e1b284149533142c262489b80f201dc33c889b11462a5e3008676952b04fc2a34a878a2a16c21e5c34307ba0f2a522c07909d61c9251dc0e1018d28d625a912f097128ce06b80cb01aa38621fbc32901eb239407a83f693b338d431e8e289347010404e499f8bae267629385b692a3085408081c8929b1a0c26c494b8b663fc2475c0b9016e1a92470c105070a072243fc21510a705ec0b047898dee099c3c44153840e0eb40a948518a4e17342db484b82c215640d0479d85f6095c3ce4845813207c23f3c43308621bda197c077065e1f9a0d5c3ad035642cc15240f7875a03bc07b90b302a521063c784569037104439c47fb8a3e15123fcc065018d1fde02780f9073e1fd60bd81428fe308740b047ef819600c403547ed879e080c0d647eb87f6031a3f2c21f0fc91ea6116808722ca1ea23f4c78f08b51f961a590288fc3021409087270eed1f7686c822c8f8b1f1409044c18982021a3edc37d07a50c5e18b87388fb3100c39c47d7884e115a3eac02b08b11f4e1bf83d48f8f0c9c31986af207a097a3e2d0ef0f0d1f0e1a586a68f7f04a4143802c8f7746c404247b789f640323d8c04504411ebe07c81608f5b080407981548f3b0c948b782e28f3707e40ea803305051e56213845a8eb701ac3b490ef0eb51e4e88181548f1f10b421586f68e531d2c80b428185021ca43e0478d864e033c01d83010ef51e2e28484c28f130a843c2c60b00591e0e28a843f0a6d1e063dc815ba062056a3bfd13305491df6192917a8ef701cc883402f80e600ba3bac05b17fd1dce02182208ee307ec86d476d8eaa417a2b5c56b0ad91d8e03b91c48ec30ca41ac475f866643023aec72d20951d6e0fd92128eb307ec9004757865a455239fc00720251cf6247903680d7015c03541ad80ea06b2152c05b05490226039808885c701dc17141af80ea06ba042c0730109118e02e84628557016c155415b80b2056a0aac05902a9054e02c8152894701e4251408780e6021a39dc50b098512a603c84a88ddb1fdc37647298fee1ec2393c7f70f151c963fc87888d371fe434d47238fae1fc2390c7f50fd91c363fa87ac8db71fec36d40178ec6005a376c75f002d1b6e3ad80168d371d5c00b428381a6015c14140f780b603da34bc0f300b2438234ad19f21791a3e38887248cdf1be439446398df2408a31bc04f208d18b637c90248c4f1bec31343a58dfe0e921d3c6ff074d0ace03182b287c71cb41f145478dfa151a2dcc72b0b7116ee39585ba8b7b1cac2de45b78e5616da235c06508d5058603081608c4b1bec312462b8df618b2314c6fb0c51185637d862a8a9b1bf42a645498dfa15222a2c6fd0a89152e37e854a87471bfc1d143a98dfe0ea21d0c6ff0741177e37c87228b931be439343e98e5a0fa21f2c72d07c90f8639683e08b7f1cac2df40a9892e02a22d4c00718fd16960bd91da8a231c3c39045018dfe40ba253c047203912960318fe88943001c5c1449f800e2dea24dc00716f1108e0038b7687e3001c5b943ed800e2dc21e6c00716d90e0e0038b628703001c5ab434d800e2d4a19dc00716a90b860038b6885af001c5bf42a98e1a1b5a153c67f0e710606030820f03020582141d1cd00d505de107806102ee430a12dc5c50e8508c606a8b9c8417103c39c867f076e0a820bfc061041e05fc0b041eb8d060c6a0d9c203035646d411541b18d06134a0d5c20300b60eb48e340718082017c06f80708353084c2f7825082b3176c29385bc81eb1fbc3ea40a980264794009833d0e5a0ff4061872b0dd61b8c05480f506e61a9458f864f02b2206a07ac0a901ea0b5a054c01307fe3034009833d0e5a0ff406186eb0dc603d41b986a5015103d6009833d0e5a0ff410f83ff01e905663468b1882af1f5c3f440a98c9e206c34581aa80d31dcc00ac7f90f35) (ReplayFast.packedGroup 6 0x40362398fb8a00b01947e34f9b8926122c23f8f9a9f9701947e5871319d53e6e0328fc319f601947228faa9ef71d4c66446558caa1b943284ec19d5e122c2398f869d5f3dec23f8f7e9d433e0467ac4731ef9200e0328f808313019402f8ea10312143e6c8849f89223e1a0c4c189090a12442478ea10a06141c287850d19f60194030880302c6401424f8cf51c8a3a5445bc16b1db1127e24f8cfb017602cc032806300c2009400c825103ca103c200900d1d5e1bf439c88b708b23a5478f8f9b0ebe3b02806c6fb0e7219fc33c8864a00b200c0c484911d420194030900502ce3a92802cea1031212440328e72916f19ec45b4eaf80ca009400c859f08b63eb2401c1891d42143c4018eaf0922123c03280611d4a3f347398197006603bc3ad8ee69d5f12442478cfb1d5d2e8628f8ba09fd31c4c6014ee38e061d0a401c1890922123c7508cfb10063abe38e880e900701940c88fcc83133a8467d806500be200c2ba85830aee16142f18875101e35740c4883290073a8402f80651b6a3abc281850f1b66200c0b18191032e34c46ae805f00ca018469f81fb01de018c6b88bf906660c9c6ce83ff1b0d3abe02f8065017e02ec03c80751b5e353c403c5b50bb5200e0328ea100be018c6b880611a7e140c28780bb0166200c6ae82510802367410383ad06661d7c6a781e703ca3494698807301de02b2401ccfb00ca3a8402f8db30b3e018469f85071b6e120c6d08e451a62059440788030cce11344034ba38d062e8a750c50d1d4211dc23a8cfb116f1c7445b45b384aa16ca750c75300be11dc23c846d1b563a345be849f0e713a3601280190cf619e422c4e458322150c2cf4d17817e009468b4e438402433271fc5150a6d127e05f80bb00be1cac2ed849e9c3309f430f4d178cf612ca689ccff1b213446032805f1b2211dc6cd4d0f80ca017c69b84771a61342e032806100be350c23b8d3e9a13019402f8d6108ee3572682c6790c492036402880d0a0e19ec4014d01890a059c7464cff88f212147bd4cfd8d021ce267dc711195133de08b853e99eb019403084791d4205ac771480d900a14344064cf38e2233c2675c0bf017601940308ceb0bb533c603280610a3e15ba677c7090d1a1d0a675c5270add1e063c082aa99d335040b28d3299cf11c46d24ce39d5e11fc7514ce1837e07ba66ec16b02e238fa66dd19300d5336623f8eaa99ab300c4034baf975e0e82601c06500c61f0630486528b670c9c3ba44c1820a03f40f7406981a208140ec85a7098201a42d947a38a8a05223bcd02d08d51d8e05c80b70d5112c621484b08b6703c40ec81ae85c700ec198825705fe1bb43e082e2800b16cc0e84003879e0bf400281ad0006004460140058f461e848f187790ec600140424c03864a300a668c05904122392667c529086e1bda666c0fd003a0e1c0a146c38d861cd43634ccb8956267a46bc4f7086e12ca45ec8d7199622f408b895c9997044c08e88fa91af235c49a8115141533263968738998f198c83e453b888614ec368861c998b110c661c6010c31330622086670c3132ee1088c009963325c3688670995f1c0c38b45338da214cc30e4ca9878631e2653c1f103de012404f4ca58c121892650c65d193f17fc30c4bb58c4e18940298bb4993b0e2409683a6992f170c2d54c958d12180c3384c938d06026418e4c91809a028a647c70f18f1322e14783a899133cec71082fd1eb50dfe1bf8c8787de0f4a641c3011c1932063a78c7f8e22177a63ec5090d6931ee28585e498f31d3c2ef4c75869e0c22639c591202d31be126841a98db111430c4c6b888a14da634c6790e71319e1b986c898cb391472181d71bb9318e08b839498c304741ca4c5f8216312a62ec37b18b7044c1ca4c5586f60e52629c10b03e5313e2c58832989b180430d4c4b8af22da2624c60105ba127433b4c478a2a15ec08b8538988b0f1c80b4c418c121bda61ec60318770b743394c3986fe0f4a1eac37f07a930d6161841a98671bfc39c4c2f84b21a6a1eac1a707a930b62e185ac9857149c2de4c298af23fba2e4c7110b2a17221e9c2dd07a5309e13782710ded12a637b827107cd1096273842108c610942544c25877204d41d44c23842e0f740e44c2189961ce2074c0e9183f084c0634c1d9cd21214731430b86720c2c60dc26305dd306671080391cd9304e38286610e31304638287188ac314a42b084330ded301e0308c06952b147c54a4c0f8b123fba606c6010c39302e28a8538981312fc25e8de097e71c445f94c0780ca15c23cec6b10cda1e72601c2fd180530160278148980702148d891c097e716445f94c018686031a5ffc0d500d52fee10880c697f3016486543af875e47025fbc25923812fd612b82ff23812fce3a6905c97c713cc5f14bf1810613225f7c3eb05aa0f825f6c6cb0e852fae2c58456862b0c545f4c0e3013d2f9e04c81f497cb13f480a4be1878618b2456c1310745228e14783a0913704e41dc83a291231d3c39c414d81f607220a3c14d0036051a43ec68b0e890efe37483bf0745202e43e8891101622b43a688a317c121f603c807511362de443e48a78de21892451c89b10fa202c4568b7b0b22224244dc72b00f201dc451889b1726229a44dc80b115a1be43a5889b0e712f8e217846a97c31c44405905d11592f7e395873897b3)))) (q (q (ReplayFast.packedGroup 6 0x36d427185ca86ab017c03280611a7e001c6c881a91aba07ec077816502aa440c3d58db101b6062411681d303b60d5469241898bc206221aac0db00be01940308d3f03f603bc0b281550f2e1d9c81880631ae202cc02a801901360be42818d7d06aa0c3428685051b0e2004193807c8a07036c02f806500c234fc0fd80ef02ca055488187ab0f22454c0318d710176008403b832d04b22fe48e08503079208b40e481d51a9d0d56059801901360be4031806500be35c41868d87064e03641aa475f80ee096436d42098072033404341a980ca017c7c28db300c234fc07782091b62017c03280611a7e10046ce820700c635c42058d87064e0eb40d480dd0ffe02b43af80731a9e079c69247ff80be01945b783ed0a06137c2828daf1126345c5b6420980ca017c7c28db30be2162c783805f00ca2dbc1f68f0c8353065c031806500be35c40308d3f016606a46da840b080208246c38d9d1b620c9c06e83ad09c61ffc0564f8580ca017c39e8db09e1b338c39c4069807e01a23d4c1db0f513c26378854a9ab740842cf4d319ab6357c2368d5c800f34c40038f0780ca017c7838da11b62120c6db4f0780be3c1c6738daa9e0f11c42368ee980be370a772c4831b613b662368d4099cf11dc6734ed588da36aa768cd711ade11c46bb4759875a1d623eec16b0fba01aa698ced109161214698900481130c040444ed19a62001c0328ec19f5612447d84eaf8e3e1ce2751c67919493a6e0328fb09a6311fc23c8473000e3ee245bc16b1d35001e4358ea3000e34c445b901b1d5d103620687389d5f017c6994d31916e017c23c84771a6d22de032805f1a6221ac7518007800e170401280210032150c45b819108b605241cf8d110c4d18fe346863e9a23019403086f10dca15ca435c05f1d5e34444358d949a233abc23c8d109d5f017c0328d91093f127c7c04ea3800e17046034cf1817e009485684010025334e8b383829007019402f8cd51005203e672848519a5001e4078cf1000e33526e5c27d073133c60038cf1101d343e196915099e301948114cd588f211fc23e8fd69117081c906480f800e019402f903f1b6e019402f8803a07e3724032805f207e11d46e145ef8cfa1ce2230c32704aa0c04017808908c21ddc899825e8a1f009400c86fd0df6116a003c0070a1e335402f85ef1006372c66a850f000e17bc40185ed101e11b402f888b1b5622de2a18ce29117017c16b805f16fa1ce2407c5ef000e017c66a850f1b86200e02f847708e236942118dc11b2a150c67185ed0322404a2f7c0070a1e3354032805f004a00641f68db11b2236d40c885ed0bde120c6878da08bdf001c02f80651b6d001e2878cd5101e001c2c58473090a10ec0328061004200647508fc51d3e06442f78149028a3b841cf81d301a605ac0fd888b1e15001e66a8065000e06444018f8110d711fc7c8480380ca11e424f40078a1e203c66a886b0bda001c03280250032200c6878eae90073354287880f10d617bc2f688b71006162c069800700ca018401080190292051437f839f03a61ce46718ea308f23a546788f069d47034c0308e991e1233c60fd888a99c7009400c845b0cfe115a45bc00700ca009400c888f19c6150c22d8457032222da671ced308f23b42447ced908f23b6a435c00700ca009400c888f19c611e44358fb719e2343e2a1845b116e115a678c19103163b52435c5f110d5338e032802500323ebc7c28ee50a86116c22b81910be222de33f9012911f200c032806100420064069888f1f5e3e147518543032207ec0a48145073e074c4458f0c911f11e423f8fda91171f743e84803800e019403080250032200c2a1845b08ae1bec33f87390be217b4435816b19c521ae77484791dc9200e0328061100611e47d78e950bde22da401cfb71d3217bc0b58eda8a1f203c67d8897100615d42879071111d143e401850f101e33544358cfb112e017c4458d0f1b5611b46e1488b912e017c7228d0f1b3521ae0328025003211e47cd8ec10a863fa422d48039006203c67d889719e2223c330902e9007203c67d889710d615f402f880300ca40fc38e4803901e33ec44b886b0afa143c23f871c8a1f203c67d889719aa019402f850f111621ac2be88031f9736cc7d6848b1f99200e67d806500be167c0c88d9119fe200a445c50f19aa01944458fcb204a12447cd8ec0a04b3f2c28780651f6212147e34fcb901e33ec44b806500be343c6db488b8ff6143e4078cfb112e33548128fcb111633ec44b806500be21ac2be902900ca017c722850e9f97203c67d889719aa40f4435857d1f9639144014fcb99f6225c0328fcd1f961984447503d901e335467d8897204a222e226888b0cce40ba81bc6cf072940be4078cfb20fa225a812c06500be009400c84570a8640bc81290231b6140be012801908ae150c032805f2053408c6d9502580ca017c39e5023a046123c2488fcca0473f0c2498fc699ab019402f8cd51a6334c473884911ce5408628f854a9a1f19846874cd599aa11e480dc47f1ced343e333888f1fd2222a66ac05f1a1e34ca407c5dd031233ec030805f19aa15d42c185850bd2203c11183c1033d33560c485e49013203c38d90710e3a1c04404866719a9405e3048626a02b1bc4372856ea027008400c8c33029133c63898cf09f373e6c67d8e45200a) (q (ReplayFast.packedGroup 6 0x389a328c07500e601e46ff821904d2127c35e83391c6638d41788633004609c44058a8b09f21942413c07300f201d46ff8219059a017c361882189fa0d14063481f84d21ea425d809f003a010402582f106720b32407c7990fbe1ea440384bb00ea01dc27a84b3096a00ac00f8429086e10bc2da880f1d6e3ae42368ebc9033180c33b480f80ea01cc13482f505e202dc1a18345013e0f8c7008dfd1bee1ba431e8657101520363d4880709762026410868500f201cc03b8307098e19dc13a843b0bfa18a2403c6810cfa2016551889e900722c433e881e8fbf1f7c3cc4801888a20623efc7df0f511ffe08583988ffb09242fc47e3837e140a3d4c07900ee1ea433c867f10c62e4c43347a98f52217c33d889f113a1f7603c807717251ea65e987dd0d061ea23eecaa3103d1ea655188628f331e6403c80730f521f7441c47df80f201cc3eec50909891ed6331871c8f33209c33f87988f5319e43ccc837154620c23cbc70f19511e4e37986528eff0e141f1477189fa1d6e10f85da8e7b3e2c7cc866d1e751c8e2228c0c8e3f199432f866916791a8e23c83ae8be317c481f46a18be2370c39e8dc88be333548114005820e00122f7c25506660a922f6c0df1345143e02180f902f20512281c5210b71139e10c814c897b1bdc3c784a38c2200b2231c41f097a128a1f6c3e707f909a61349052870313d44034231820245a2104c7510bdd06a60198bfe831303e4429415b8e26193202ac2610565008635080c50d4500661bd86d6800f0184003805f0032342c6a040198042001c030847919b1001e010801908e611e423f80071f7100667838007803206a41f6886b0042001c02a818902ce082477482310b1a056c287806300be35cc31a88ab0cd222947468b6c82b7059c077805f0c5e17b41c085031abe36e4273842100c6017c6b9840108c6367c3ef8207075a056a2f6c05f081e357a1c0c2090a1e1ce2118c2090a1e017c67187390e3e167c2f88d5e8413017c6788380831333ec0d483ed0aea202202ac1a907da15d4003816519f6202200cc1a907da001c012801900aa05940c4880517d6001c02a8165035206243fe80db03f6008423b84790a1e018c02f84bb046234b46bb84d10bda059427082088bdb008402f847908ee0b5c435840d1b1908c601c87a880ab008423b847910d60154684850f0166017c012801919e2103c11884590e721a0404f8d2c846333c4287805f0e72134469641518f6a097a02ac02103520fb4003886b021600e411885ed189e143c012801900461c8c678840f08161ce4406875b08b212ec341820b01a211dc23c806300be01546bb8d8d02a235b23adc0d108ee11e4031805f00aa188c6bb8dbd1b1a35b425f81508e4711e468445ed8a06009405f90ad004221ac23c850f0e72103c6844503817e009426584b288c3042c627415184aa0c9c04484610eee05443bf42318a1e11e46718025017e01ec11890ad0032115c2818d090be23082281ceaf0b3d08c6012801908ae338c26b41a987da164c010800710d60fb411881a90a0611dc0cb85750b2a34240c4871d112d140e0cb816301de018c02f8db91ae6357c273842103f605543cc87e308c618d46e1420981de08220d4c50307da009400c81a90b1e115a0d4c3ed0a0608c4435819702c6001c077805f097613342f687231abe07ec0d44723800e00e411883ed10d6065c0b180d11a1207ec0c487a88bdb08c4010805f1a5211dc6964209864e0d520d4c1db03520822282c6df0db215ca1aac1fb06a9140e1188f06893f01cc03c8e088463008400383ed10d6065c0b1823108f211fc775423181de08c21f6c80300410d5606c8bf883531e4c3bb40218352019424f800703520084205835502ce10041aa806500c60fb47938fc71ed23e8419380d711150fb6032806309223c947b38f9f064e0354445435580ca01841aa43af9d8212142458fc6804306a401080651dc201942488ee686ab3a7c2488ea480430ebc0c481a90922008400380d300660d541f641898bba06221f6c06500c23a92141c1fb05050ebe0d4800700c2019474f830d81de05c4118c0d300661d6a010c1a9000e05c406980bb016601940318061004200640e981db03aa0fb47928e9f1c563b0c0fd809b03920be41e4823122f20c347858f450fa2095419683ae8463008405d81c9079201840328e9f00c63c947b38723046248343b48f9f22c6308c5fb8f4487db06a4032806109223a940d4849100ca018c793800703a606a4248850503b6019471680bb0042072c0d480070166006404e809b07da45e41868491090a01943b88797099a17b47878f4700f2140a3cbc491090a3a6a3b8c06509c6137c2f684cd0b6a3eba2f6c0651f810fb60fd802101760724248817101a6019439183ed0ee217b426f8fc087db1c8c0598019013a026c34180bb0042072c242806500be0fb426685b5101e3ebc39c85e109c617b43aa88008ee301dc03c8f4307ba48347ce472380ca00841938333065a3d7c6118f348bdb07ec0b880d30066015484d450583aa01947624503865a1dc21aac1fb0fb906a6032805f000e36447c28db3035235741aa8db10bba017c03280611a7e07ec077816502aa440c3d587990e462dbc1f680bb0166008400c80db045a074c0ed81d51a4a353c04e809b03961a0c2d087390bda) (ReplayFast.packedGroup 6 0x199c6574f9d8cea19dc54b86870bfa180c0ad8a1e89e710bc27984b29f371bd41f14f858e5a06fc2dc86df16d93d7e27b86a89e970a4c18d4f498ea6219a7a2c07500e62d3a7a1c1770ae13cfe1b282cb059a0f041104f35825600b2787c2270bd53c36093802c9e172cac7f78a689e0f199430f4ef78a8617c25b1c44f16c53bd62a2854b0b3603ec0a14ee98dfa2f7a4f8ca1913e23b3e2c18fee9d9b113c26d4ec581860582760c02700520bdc06284b89d7b042c3d94ebb834643e275cc029003e0522589c69316253ade1f583b09d670dec1cb4eaf8b121c6a455c8ab164d3a6e7f78a74817f3fbc5404025804a02fa746c891160d38ce294802c9c631c0c5cf4e2f85aa2a5a715c7510be538a608583949aef28c46bb8a1c9c4f09243aa85f8846708cc0634e25847e052270aca870216068c0f94e13836e07c2708c72d0df62db205fc0bf0971383e21d85369c1b1c4c2b44e098e26195a700c7110ad137fe08e87b29b5f10dc6d7486b867221aa6fec27104c6189a6fbc7030cd21c626dec3eb0e8936d62be8b72972f2e5c4b54db3823a35c26d7c4290c4936767f789f09b1b110c29e4d7f89ee1a926becc2d164135de4028a149ae331545414c29985224b2667cccf097135b60d183e29a9f18246924b1f985a2c7a696c5150a7922361b2888c85530dec1544d0b9a162c12693c4a505953496387864c9a171a3457f4d0992fe04745824cf384720f1420b4cf18d161a4c5804ce786d21b12671c02d071a336629586f68d430da436145f18be21a82658ccb116693356333907c9963170c5904ca195e225b4639cbd314d930b628a8c9697b31be45ec4c238ea217e2610c5151859224637c889098231a2c7714bff84c618525fbc36506412fae7f7894297a7047462a4b25853a1852558c6d3072927664c1811d1611268e34690829297114426d48b184ea0e62455ccc7166522963308b24913f17f433b489d823a0e6244bc2930c55224e2218c0c911b0a4c190488b823a14fa43fc007005921be3328cc490db14342f5486b868a1b02433c3690d910d9e1b3832090c7282c54b8a0c90bf14e4425c6d50729000e194800285c701cc1714837843a212a3dfc2950f7d0cbe101832e8ef7033c3bd477d80ee1df2413c65b182118fe384863e8357110465040f7840e03da044c333035500ee01d80888ebf016c3af480988fe339a402c68b19611e6e0b8879a8ec303643b0446389be118a1c0c2190701200e10d90e48fbf040443f47a9876e2ac20e7c72b0e5a073c01481cd018612e410b80128f331cb405e80bb004a1cac05f84b907fa004a3a0c38507c1001610c80048d8f163467946bd8e9a31ca2e4c3c50b91194610c894a86830d047fd449f8cfa19ec053849f0172028404f8839003e12da24fc67d0cf6029c25a84b31072007c05140a7901a117404f40018fbe1e643d484bb10060004404868110090006000807500e601e40538dff00ee384c3288e310cfa09a424f86bd018a0bcc1ee8e250d8e1d0471a46c780f201cc34e84fb1c66202c31a8e288d7b000405386510d7a01cc000807700f2029c709867d04d201d46ff8735016e0bc4179826307ba0dd441346bd80f201cc718807300f238bc41b8e2900ca01cc03b80791c2601d46ff87350d7a38d43638a8b042e1d04712483780e601dc03c8e130cfa09a422f849f00f201cc23c8d2700be1af44ec865510151af633e807500e601e46ff80771c261cd435e8ffd068a0f74063820d0831029e3cc87df10061ea425d8837014e202240fc4b509661484403c4290a95029e053800100e601dc70a87990f5212ec40384f709e6384423c8d1d103e3832429c4590a89207e16386c2900f01cc03b8e15096610a42178e0f08da384222ec01d003e08b617880c50965029e3cc87df106e09a440187a9097608b40628345096610bc053422d84d21ea425d82f1005612cc27b84f3014f01e403b86551032202a000c7990fbe194440187a909761174403880900021cd407085f901c6200c403807900ee19e40538f4b1e923b3c2f08aa31119029e05b826905e20bcc131881e8003200c40387a90976027c02480410142074c0528001014e01d403c807300ee214c7a58ebb1afe396c0f38ecf02e201ac3b7870d045a178426248538976027c00e826905e20ce425d809f0082012c166480f837e16ea22ec7990fbe194440187a90976203c05c84b5096600ac00f8429086a16e4403880d014607a42a588090f321ea425d80a30cf20a8422e480f90061ea425d8837229a028404f801d003e012c40784b3018a0bc422e8808907306fc400c5b90dea0f9a22ec7a90e6a01d403b867908ba20047598ef71dea079c2fc8ecd0bc22234222886c9003200421f886e900309f44004837900e200e0398077100520c603a807721f1203e00f8049174e12da406c0b701720bc401584b28ca31f7c3cc807300ee1944401c8b1100619e45e8889c8ca31e643ef880d101e194403c807700e6384c3d48807097620c407183151e9245340208f3f090a35fa418c07700f21cd436386870ce9194640787990fbe203440382690ca202dc17882f304c60dd440fc73500ea01e4039881f1bfe0f74413c41901ca0b3240fc0df059919463cc87df100e09a4407880d0cf201e4039881f0ca2209c13182a11c6601140298d270916))) (q (ReplayFast.packedGroup 6 0x24b633a90bd0cea1cb424b8b9b12661d442f98575125a06fc116492d9fde24b2499c6010cee0b5441c8c2912652e6e5ae893496d3023c0f88e2503e519d602e8f490cea2e6c5b48bd698e709f444e4bd7823a2f5c6e5872d17b227825ebc72d17b22d025b4c11d16d215d47158c4b18e52e6e02e8675092e2e6c12b8bd6912709f44494bd7823a125c62a8a790502422c5394b9b9e92017433a8dfd17ae04746628b9b16d137f608e8751198a31546e58c4b1325331608e8b690af2315453446758cea28844f7901b145d27be2be8f9e8ceb1d4c33a84ab0e5a125c5eb8a97216e0b543438bd9100220f44f6c1c506c61b12417cfef13dd19d624b84ab105e27b43858f7b0dbe1b842dc81c506c61b04343867517de1d1263ac57d1fdd2f5e3338cc4979326ec4ffca5917762be221ecbc912410b6662a8994821f020c21f84c680bb017441c810f05b2258427984970502257c21e895d1b5e12cc27b89fe887b125c12b896085b3043c2798f49092e10f44dd8ac101062f5c6d784b309ee27fc16c8aff160e1c1463a4bd79e92043c21e89bb1582020c24b8af9126f1104263443d887a043c7a48497126e095c396889115f924de49b870317ae2af655e808318eb131c38d84870e312af655e827d14870e4c1bd8a4297af26dc12bc257216d2e5e041827d12f342dc1848687069e1b0a49bc9fd141624be3008cc0821f017441c84f31e92043c497893712b224a449e89751b5e12cc27b89ff05b225e44c0870509ee0b644c090830ea23ff438d493d84fa111449e8981128f187436885ff0a6e25e42ba8510927b187c32d861d12f21b447068536926f017441c810f09e6125c49b8daf096613dc4ff82d9127a0a044be493d892e420c3a8870305022e5a49bcf4900ba20e4087892f09e6125c49b892f092e2f5c49e89f912ee0a043cb8972927b25544a3893d0c0209f42998c4186f60eaa5ebc497124e24ac3a5811a926f20e45ce8936979f09342fb4bc992aa24f45ddc27d17612e765c289f905022dcc7068972970b255413e8dcb16e614d460649379072249c5b9857902361d44492492f89e6125c48f8939125e36bc25984f713fe0a0449b492f892e24e4497893513f3111454b84c705fe1c8a087c10f087b36bc25984f71739043e7a4810f087a125c4fc4a4d81ea2b524fcc11d10c627e40418c55098e111453a49f99b962b52431c11d18aa266221ec497131642c46d784b309ee0b6421e8a2e821f01742798f49021e218c6d784b309ee0b644ff849713f229345c2828113b929361408ade93f313dc4ff89f9149a2e160418b4f03462002526c4970502420c3a88c4b159527fe80b8655056a1b0a4fcc4970502420c3a8811d18960e644e489e584ea405a431c10f1e9236d4431811d092e1d4c4a3808302362d3c26281e30346088c2dc85f90a2610d429c84b30bc642ec5954947892e0a046e588d795b2422c5694863823a1d4c24b811b13ae0a0484589d0905b020c8238b4e821f3844087443d8df61cb424b87390ea210f404184c70876189431588d704ea31d4361443d93fe15e4198cfef13c90b6e3898c408503180c3498670823742dc34386be821f043c7a4872d09e6125c08d90b70d0e0a0422284c70106263416cc74b0d7d0a065038a030e961c3c32a85df05761b0208dcbd9144902060408a96821f01742798f490792125c43187531992200437081a307c20fac08786dd0db2020408d42578d0e2e7208dca03216e1a1c326410f80ee28044c4882d0e060b6416d80830e8e077c0f084c7098a1d140ff80db0236043c21e84e50ec9020622290b70662131c39180830102095c1408bf490c73e7454b86751402262450b868701061d448518304845b40042dc405d9e9208b46fe805d10c6251c5ae8960928f0b5424b8753135e2a5c4ae486380ba3d241168dfd05aa218c4fc826905aa13cc24b894690c7125c7a482d5045a37f402e886293f326ec56090b515f1251e54b88190cea2bdc343865489db24a44ba827d06072ec44a3405d8ea626bc02e8f49045a37f413482d509e613b449c892912ea09f4181834f0d9126be0df8cc90dbe16e2276c2d5092e13b24b4cb8b12d113b666486df0db21b742dc81bf152e206433a89f912e501767a4822d1bfa11740e9814b00b903d64d78a4d04fa3aca02ec75304d20b54279849720260474053826909e60f2466486df179e2eec5eb8b850b720174276807303460f740ee8bc918aa07fc066833301e9404e85886750cee2a5c34385fd1c12404a85ecb5d127121ae43582f0a1771d2c84150b584fa42ce0418306845b009c014822c9f3b312c7ce90b19316288450284452157020c2634dfd88ba36bc2598dfd20593e766258f9ca153262c502808303bd429e025809ca14b0dec82950a3869e1b02847d08f072d426e62a8a70a13309d43155093888a3fea847c6d50a79280e5008a03211b1a4c85b508b8a2215d442f508389ee1afa44fc89f0c29312e08e8c4aa0bf2e2c4b6505384ea0e4a825c2d30bda0c82823c1a306dd40fe3a88cc8a07b13dc36250318a5e071c2dc502f892e2a5a814c7530d91409662a8a4ca04725d408e8c5514e938362ba85271c19209e4138a26a0371cb45ec50139442206450f500588823eba7fec57912d93fee08e8fc1909614f27dbc11d16d13ebe28384c29f3f) (q (ReplayFast.packedGroup 6 0x52c2908be31c013d2613e8c0c9c0316347004655857a195275bc27d13dd38be5dd8a709c4b299c5dd89c4924f0124071809a8297052c4938e1199820172706c1a306ed37f60f48ba0924324846624daf96c600b421484db03d2152a662c3e720920f8a660c6fd18e719ec7bd4c67896e10a421a8b9c985b1b5464b4bff896e10a421a8b9d00b92fd615e86c297d71b544f74bcb8a3e2e762a2854b0aea042c5bf4b978e061c6c497c5750ff510f6246848708f63eaa0a5c05d0dfa125c29087e30b72068c7bd867d0cf610f40a5893b140e289c4c6414b887a017429086fd1ef619e433e87e3029624ac4bb827d0c0227bc1bd8948829710f402e892f02961bf47bd867d0cf626cc33c849714c611042c58faf139d052e02e843d0dfa3dec33d892f092e09f45cb86010a42052c4f74a0386f627be1cb89ff0c3924be29085b90dfa3dec33d86790cfa068c4eb8ad9010626dc48a8ad9092e298c2cc892e936f044c0f0492f9656141c262443d80ba1bf47bd867b0cf21f8c21e892f136e24d2497c43d092e017429085b903461bf47bd867d0cf219ec49789b794c6263e2ba8f9e925f27bc5018a00887b017437e8f7b0cf619e433e87e3131e26dc497843c96a72d4c2a2498f80ba1bf47bd867b0cf219f429085b90346125c4c88b9d0c023304662898e973b26545138a48970b042c62a4b838c1a0a243134b7fa06e1c6a5b4c60d0516189a5a2c27d08823032563c54b0876303255ec7130ded298e2908545175210a4521c05108b1289e0418a03898e07844ffc43b13fb042c2a549ef9402020c4c449ed8b1e24524e9c2811661270e0858b82936f250c5b9837b0aea0e540858ba8932331547f7810b0aea151a4c3c52112f3014c027854a92d338344dd495d8cf236ba4abc72d1265247e48f82f080bb01744aac67b127f1d4c633405d80ba249a49ec4c3091a41f249bc3eb07c9209e5108827145d24ce33d8bd890c7218c4944931959a30b45634927896a13dc0874923848207d2490c6e90c9906ae5108a050356289a48fc60d17fd235e5e58392917b27e450348bb80a6116a0d2c693034920b621f85771c7d20a65d88a66903330b453147bb892e30b22f9c9c3185a272a2d9cb15185a2c9a24fc1a307c9117617883e0860b09f462642d98db21b74326425793da3d7a040c6e90de6193202ec08100ba19ec33c867d0e6a2d7416c8257158225844dd808315f209f4183830905aa0d3c40081a303be07841118b451181095e16c805d16ba020412b867912ba19f4491827d0be5095e18282d900ba2d7404086790e6a125c22e825704fa127c13e867b1485095e33d84f30cf219f424b89bf152e42dc12b82d50d0e349432a86f3054626441f0837b0e163ada22ecafd05022bdc38785df078a295445e8c54860b0b64040805d0cf619e4182845c893f020c4bc4305892e0c1222ec67d0cf219ec22e86011982269a22ec497136e0c163818abc85b3017433e867b16ba02044c389fd1262020c33c8a0b0cf627f424b893682970dec528408180ba19ec27986790cfa125c5ae8081029625d449c8929127a25620a5c67b0cf219f40a590b1023a372c431414b95aa288441689d28103125c16c87bb13f2017433c867b16ba052c04082d90e6a125c1408973060a25dc38785df12860dec1ca83c711790c1624b84f31739052e3dd808105b2017433e867b16ba127c0008083023a40c424b8b4f034613140f185b9100207e406d843505aa09a422e84b310320c14183814b09ba16cc6eb47bb85b2020402e8b5d0f7619e433d895504fa0e644aa8497022e22ec4148b851266256a414d08d12ad1eee04082d900ba19ec33c8c73023a125c1408db511ad0b6604082d91052247c1e48497088a42dc54b86990e46131c261827f17ea03443dd491f85b220a484980809053017433e867b16ba0204490811d18aa263a16cc05d0cfa2d740408679124e047416c410f86e61b0a040c05d0cf62d7433c84970102043c4fc8497105219ec4f78797140d043e500810f126920a648f89f91051247e33d8679140520a633c8281143d02065ae805d0cfa125c1e486790cf6247c4c48081130919d662a8a7886eb0dd436445f3976224fa02ece1100b9046e315862708a22dfa02ec6750e5a01745ec87510be615d424b8b6916e6046c57e405d8e5a2f6402e4257936e42344dc405d9e92017433a88290956125c12b8beb13fe25a458349ff9bfa27fa706c27d176229626fecc29198b09f43338c4c9853160c5764beb97d62be47cf8b0697d712ac24b8b7312d32bf443a896897af0dcc20a4257936e095c4dd4829892e017433a84ab105228344b48a0a9737160c4da4b6996e62c1a4f6d1d30d9126be8f086c8928f40c425581bf107216e437886f50eba0f8c30a8343099a114417881f116d2008c65d49418de61d7233ace110ce924ce2ca8510924b14e429f86d5087642641cb48138de6189233ac9250cea01747a4894710261d4c4d789329027251c24b8941128e12ac80d8497102625a63a98f7b0dbe42dc2dc868713d9251e7c2901b12ed24ce49c8929130209f42218946925b0fac3a349258cea24944968751172217ca496cb5d20bd249649686751e92125c49287510be615d44d7811b17d5249624b8933124a25067178838924b2dcc2bc892517762502499cb5d12d1) (ReplayFast.packedGroup 6 0x24221c0c679089a204c1c04789914e2e721c0c6790df61cb422684d9012a189431586f10dca1d740dd8788804b009427a83810bb61ed6060821f06ed00961c88024886b1bec33f8cc8817f37dc579402580ba02fc01287e3092e0a042d887b50d1624e433884b70bfa1b4c21a84290a96042c49883968f6b299458d837b127218241c984b704ea10a431445b18b862de464b81a30da21b3433b874705aa24da012c05d0fc602fc24b85b106f61ed41bd867f089a009482986148b6329bc2d88a5e804b1bc401245b18d162e4c181867105aa0fac36883e5034616c23dac395096e042c21a88068a3b1b4c1c943038d1619c43658744817f14743da80bf1792218c05f87b50a3a2f24811827d06060474221908e90330e5c183807b18a517ce2ca86388b67042c11181ee8a3b2d7424b80bf0f6a224428e85f30b6609f45d888188a3b017458289bb15f209f45ae8497208a2ba42e1851d0b56144c36886cd0c361d0c38985690d5a15d42f248918f6a233a2f1c5e313951ed647987b5087602fc02e8497118222444e5896d21562b32460c8f30f6a10ec05f867f128e01744ac89250aee10ec29f811d118217244c04925924a25663968b0520f23a324a3caf11ff625b2479c7b5085202fc02e89610cfe251c4ac8429097213dc82286fb0cfe332424b88f312fe1d3c2bb89b71af925fe83c89fc92b302fc3da842912b225865ae84b692b32bc421d84970cfe13344a38b0d0a2a385429e493184ea18a23dac931017e017424b89df0f6a22464488961092e256408e8a27204925664ac843f12fd25866848c551501224658289bb15822584285808309891ed602e80bf12621ed44ef867f149a298c396889113020dbc0d18a05169d298e33f872d1d19293633f8a4d124b15e44db8d09124929366fb8b0493bf24c405f8ca0930f1824314493196ba1ed602e80bf092e41143da898713be12d427b88f313fa24c4513c43f0e7527f65838d4f0a39277e3da86fb0e5a19fc39c84970e9e35f4583451d95d2147457f4987817e38c43da48f3963e2c123dad045092e2bc45868515150e068c3da8db5166a1c442b485750b2a14e408b8908915709045368b8503dd1ed637886f5086a1d7425b867f0c2912f6396802d071612f2197c50917e102fe19787e30a4216e40d186fd00ba125c05f87b5115623cc21d89fd0d0a277c39d898715c525fe4ac873b12fd27f621d86fd099627f44c3c74f199123ce19785210a8a152c08587b5017e16344f08dcb168122ae3da80bf065e017459989cb166a2c9c33288ab08763862455c5210fff16342a247b5817e017419787e30a4216e424b87b50ffe10ec22684f3149a1cec7008ae28fff0cbc3f185210b7202fc3da81a3092e152c2a2810b130e22ac0ee822711e6289c3ff89e091e72b8c2cd88f2930f0cbc29087e30b7202fc290867f0a96042c0d1898703c2281603d84da930f1514455c58d13011ed60d18521092e2cd47ce867f089a261c77a40bf80ba1ed405f88aa93bf2b844ef8a2712fd1ed602e832f0fc614842dc81a3092e1ed47ce8a05087641e4526cae113be3e144bf4a05865e14845ce49b78cd232ba3dac521089a2e72197c9b7087601743da832f208a147c70089fd969627845a0827d1e0d26de02e87b5065e41144db851f0a96281408584971c0227845a0827d185a0e5a4dbc7b5136d0cbe197844d09bb10a425b432fa08a125c4db89fd096a12dc06284dd005610d41978a059c022c82197c2f1140a3804197451d8b8633ba197c9e111662b8c28585c3192e2de42628f4d0d9a147403f8083065e1d1a502ce01169527f64db904513fa262c59049fd93fa152c08584971096325a4fec67f114d26de59a90451317147c70049298cd2199c59f47b580ba24a44c580bf8b0602fc3da8e9a9317319c49cc67f089a147c3128025889a152c33f80250de6183421b8cc5097203ec0618daf039524a64678929096e10d42148a6d06f61c1c1ca871b021615d42a449298e06209e22681ab0de22d4a0d5c44d01eb19fc312405d8296017407a8e11096e10dc25a84f7208a25744138a2f1a4a06aa413c05d029603d470884b712ba12d421b84f7208a1c540ad882680bb03d470884b7086a41140a5805d1272380425b8429086a24a24bac9fd0729255e2e187469273384407a8bfe9253152c0858d70919f272c59385e384fa2ec453644ed873215d41e2c10b106503d602e86fd01ea33047bd86790b16298a07ac05d0a4216e40d187e302961bf439684970bc61d2c4ab8f9f112219e41e280f511b624e450c8227215103d627689750a4203d45138929119e089c0ee40f595aa23cc08980f492eb2b344e589b712110f162cd83c50c59255e4ab85e29253042c0898ba90fff166c46745e380ba14842dc81a30fc6052c37e84971c223dec33e85e312722814513898a8bc714842dc86fd1ef619f40d187e3092e3e742f18ae31302289c4f045e38dfa3dec33c867d0fc6178c4ba89290e0609f438d85750ffe2ea22f1c5210b721bf47bd86790cfa068c24b8b730aea2ea42a2810b087629340ee85e309853e7e33e8cc89f3b2b344b68a2713953e162838bf0930f261c315451193c22eec541414b8a2201740a58f85096e10d48228e009f0b1d2c37e8f5f8cf633224dbc083136d144602e814b1ebe16342884f5f80ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171c1c9827705fe1bb43398699226906b6610882d15c629442d8870b0b860dec173866b0e8504460128a6d03a60f245238a7115a2226444a898b16222cd4532837b087e1c2c7ff86d7093a131c29e82050c0e181401c8111035a1e8400b4a478afa3fbc523878314bd29b65368a811c622baa540ce31160e212c5624a6d95762bd45298ae715e21274383871b20fa121c4314a6595a2262c5888ff51669298e0f781f301c2027a526c5151fe928b634586b4923f247c1788a27803a00ac22b4a05808e0b324fec71b0d9a14da4f9c9bb0eba189a4f4c49d0985279614c862a93bf1834305886493a715fc44144038b062bba059c7070e0a295a031c0b31296018a05dd0450ad1018e4dd84350cfe189431384490eba02ec4038403080e018a4a0c70b0e8902ce33f8025037e06dc0dd894b1282189c3128449051240b443284b90bb60184603859f09ae0f04059494b8cfe02544a549c38aee29c24a0c1bb036e06fc306860b205a250443249bb8de6183466240bb87c60f941c580ba93172c4428a8af48a7b14f457a4947928e28742bb8a10928f160c2be8a08927b15f4529406380be018c16840b383d2079c0cc805f0165220e4868577120521761e081488d8f3f5c77785e11fc10bb640383e0817b008c13982ed018d02ee05e886481670a2443240258176009422584530a3e1b1c388885b10c9009605d84530896113437d872d004a0e1409f83a3074e188c1468739081e02ca012c0bb004a14843f181bf0b7a13d41c04025804a02ec226893d1106418c42e8583128d217646e885c927b009405d84530896113428f9063127a26ec4c585830b0a237a4c5c98b127926ee33c86fb0e5a405c7f4871304ce21924c5c98b0a0e26ec5178a1510f228aa4ddc5e50b8626de7f789e893170cc4503493d943a24f446ec58911a9224630186890ce502ee01280bb0a421f8c0df85450a9617042de8575026604fc27a87ff0aaa155c42d8cc50de6341442e889111ba2564334865f14552566329864d05621a9246ec8dd14612246448895912ff30444bac9f512db1a2c4b0c70b0e85256683c8a2e912332bc518485d943a224465740bb8ffe009428f90630a8a152c2ba813f10ba02ec4418947995e224433488dd91ba401c4f940bb8cfe02ec312485d9a0a02ee28f854b027a04ac306860b10ba40b405d89418bb6344249ecb73143902f605e82f09273105c1608418924b08440f748b18cd228b2448c6691435220e5178a15140e12746bb4881900e0f8a432c807005a21860dd8cc4816707d40f7914d037602cc016480787160e3401647898c1a09ca276d045096a3b142b94025804a14840df85bd0fc613d41c0854b0a8a155c42d89c3198913665a58c7b15c50e0622684290965009601284d920a2418c2e08cfb07021e244918e31100e212c28384ed10c1212e24e85b0900f23dc5728fe709d91e267188ae31236141c276c5850bc90e0626c8cfb0b820e0440384ed161e304458844ed900e009482883810f1233ec21d84ed1095216e37d872d0716183437b484b966e2b4424e878a8f1300943c4884b1c6224f2425ce311161204e24e88048f131e24012905111220e0427688128f131ffc01287891c6222c4590478987021e2459a4779893a3eba26cc92509b22504425892310ca216c2c288610d8e1de242dc85b0a0e216c229844b08761bec26485eb00f6088c0f881f5037615042a188810d163f6401088830e1e300c25e4883910e1c4c25e488191061de4591485b889a2b2442d877890cb170c2d8849d12721134432877915c9218683189049097250449284d910962c844408778909710ec2e188610a0e13242f4807b044607c40fa81a30216212c2d64861889a21843bc8ae2928338c426c4925924a2f2c49ec7ff110e147c2a5810b027a217431482751d66299a492cbcb09b20094458c9230b86414445885b1093a249449cc68b0e861d2436589378d9a0fac33985ad093f0b5424f49258ffe2b92458c9251162142c49b48b18b8622c42d681a30bd21794111857503de151408586f5072a0f8c367892c926f1ffc57149258ffe2d2a491c6fb0e5a19e45b648f38266248a467c6090c9d23066b685ac9163144c36a897490f3127414044d9870213645878879112237dc3bc8b10914f00847c94891972e1ffc588485d8de218343058f350a95136626c844d100e13b41c088a711222b4442e877988a6112c37d872d0a3e262c2c6883302561de4388802d07161bda3bcc60d0c121de2453c44d159e2cdc24e82810f2e2cba26cc80709da0e0401284d91027204c44887ff15a12246345849d1ff20c0c33882d507d61b441f281a31fe9136633f84d91bfa18944a0862a90271ffc59b44ed870213b421d844d1bee2b3c24e8890900f0e0459989cb0f122cd43ff843b089a2b3428484c914da0dec1c983010d7632a432f870f16591ffe28f87fe8f132ccc3348807195d13b65b98b9d0aea1bc42a68629021622c21c0c72d0cf22f641c08b1118262c2c80b82751762297a1c0c0250702204c396867917b213b424e8ad118262b2c80b82751762291a276c72d0cf22f642768a71176227944e944ed8cf21e2421d88a7202e09d42768b72914f0a045658891927a2dca431c48d09851e2633c878887030e44003838090271cb433c8bd9166a2dcc403c58920c6) (q (ReplayFast.packedGroup 6 0x287426c8cfb014e2cd409f865b074d1efe7f7899889b313642c18b7309b1198e3a98bd68c0f147c40044d989b233ec05386070dfa147c2e187bf101e068c40c827d0cc616b240cc9e11336170c4b689e319822c3c4d9480f87c612a41f589b68f7f170c4fa870b0f7e0b5449683e08f7f170c3df480184fa0e641c9810b0da6277c2a547bf945e27d4300867712da12745188cc1140d198e3688bea8c0f029c67d84d9017a28544e28b2104fa299c300851f1405136630380a71716136232dc2750a3e2b1a303c13f161516c6143829500591366053884709b223fc8038a5889b3029c26c904304ea313226cc6ff0e5a196c3319043076e1d741438295074607945b8887316022c6443240a799f600940538b2b15fa2d0426c86f506f21b84379838b14f21c2c0d28b170a2a16c431d8a5e834b29e43858b41037e2e1c2de85c1034a25b43a18b3d16861a1c63984f3124113660128cfb014e2bf45a08b2b017a2c5c28a84d9144a16c452f866b188229e226cc60714f1029e67d80a7139e1efc7178a1c814f1efc67d8819014e26344f0860109b21bd437086e90de6266c4008acd1389200667d89e1037e2e1c2de85c1092e0a044ee8b0506ee0f941a2826912da195c4f18c7309e5181603d84c689b333ec05e89c50b8618141f18b05133502f60df83e70eba331413481bf07ce09c401583e307f62d7429385d70b7a02f482b84b2814f20643df80a70dc20de437a889519f628bc4fa86010e1613648c68a1489b333ec51781bf170e16f42e08497138222f2198c3c116e1029e40c87bf19f6029c1988b210b8630840d183e3160a2a0a198c89319f627d450a86050b862c141f140a7837e0f8c1f580a7145e2a0c13e8800814f06fc1f382d507c60fac053898b152e1b3c24b83310e8d029e0df83e704d233143ae880f09b209040f880a71855203e0df89f507ce09c41f183fb20ae02f425585bd101e1b7c2e089c198e625b451847bf870a1bfc40c8cfb0f7e2704557875d03462c6c59b8c7314c92c6e67d886f1669221e33d84da8f7f33ec40c89c10f7e266c30389c48f7f20644e08cfb0f7e2c8454186078b86181c83347bf90320e143df8aaf0c0a1d723dfccfb103227041c28b0b070a2abc13a86ff0e5a1c8c5648c731646221c37f868b15d219643df8b1d163314a43078abc96170edc1d14ae78b86241240cccfb137e2c2c5734801837e1c2c1bd88190e8e0b542e08800961733ec57a89c115d629742e186ff160e2c2c0d1896d161231cc5628b0f893a2de2586c70b12ad2c2e2e1877f160b0fac83349c1870a06fc3ae904280332704300851513261c1c00c4aff97762942540c44515012bbe13a8c0c95d3313435b82fb11592b9e508827d176229724f3c68713cd14d6606853507312186013886095c326d4529cbbb14a502560df84ad012a201a56ac74f12112b3628a8c409583068c0f74abb8b1a20ca543cbed0ce527e624e89f8950314fc391810b04ea0e9a537c5c307c20f9c1f581a30e8e29b636685ac94c7142c2f54a5f8b862fb452f49378b8618043458749126e1d0a52fc5c30e923084339849f87d6127a523c5c312d927ce08b839893cf0b5445649df887618724ddc68b115926de3808746931709f440c4975a06e1d1a254c72d0952331248fc4ad100d0256097809503e524261e1868e915b180433948ab893a42da44ac27d072522162218e3e8a77045c13e853a9093045c62a480d84fa1c8a34cc56d0ade13e42ed44d9803a009c26c407f83de07c40248148804b01fc67d802480ff1a6403f8385037e1d743bf83e7101a140234cc07f037e0e1466280230d3120360df872d07f6100465380b9101a05644074847877222b2421c4f509691e8614b862880ff33ec03f86cb870a4202303c60718411a661c2867f13e606ec29e89df0c4a189c22490088c0f068c1f5877e8c0b170c0d190688a7b04ec14f83a689b30524531449994c60fde02681f285cf0f1c2ef419785fe131a05fc1971631018e34686b6804b01fc01280630a7a02fc1738a31145e2d742e0897486a31cd420d40bf80c6009403f853d16ba170405f85b3037e26ec1e4860509b2181c4b68a51108e266c424850b0d1617a43a487430d7207f4365835107ee12643384607950a419c0d2870b07d62d243a183e507c61a1c13486f50dd2195c27985bc89b315dc26c4605960e2c244b68a5c8b672cd459b896d14e1130e3458742817f009403f8b5d0b82018c29e80bf037e009426185790bce088c62f81ee898718142d98c110b06130a2d9cb0514b2142c1bd85b30bd118165608c11158502fe03f81bf004a018c29e80bf0c0a2d742e08c110e061c6c2c088ab12111816537837b1fde0e542c0810b2142242a05fc07f00c602fa2d9c5b3072914f60df867916ba14f437a85bd12ba171e27a84b28a7b0f9c1f18343123d130e7f78a5a85cf01fc0318db505cd0cc62e0880e85cf38c405fc025037e26ec05f8679176a210c2de4277855e194a102c679202d06b633c862a823f0f040d0407f80c601fc0128947023e281c50887831429047e03f8063004a251c08f89b70f060cc208fc07f004a251c7f789e680ff018c03f4111887e27f203fc02514da04445c581ad14ce2c844428889138a2b242bb843f0a0e0dec29b853f0992179426186d10a2e146408f807f09d2) (ReplayFast.packedGroup 6 0x2c1622585230a952bfe3898cd895f319e43134ae19e66320c7794acd8ec61b0a563c21f07c521d60de8874955f0ce417942ef86720bba547c3850745040610a810102c12a0610b81d094df0b7487c4a65870a211a3ccc79903e207d451a80fb22da01440098a5f885200b252cc5830afa2a3a529c4b70c1610a430a49c39386263251ac02b004e1cac0e890c50186286e8568012927b160c49e48958e8e419c44a46a986961aa20dac4f908d504260da81ef041e042250cc1d103dd284e25684d2941b36247b184731ecd280e29781bd140628262e385bc940716dc2dc84b3037a40b24ffc1b90b7127e681e84b493bf40244b481290745274e2138968939720dc0cc49c393f60b7451749c188ee12446c8454f8a9e155c13349b78c4e1bcc1d049998c4e1bcc305860d074e262e094802c92d30e1c1c4802c926f273c2bb89be925b24b40cc815f03a1154e2af85530ded24b60ae819892433d447d483cf1d95220e4e988830b0a2bd248fc13f075124467f6802d0256151a47fc09909ad237609883a891ab270c52e48958e1229fa11fc0fd01fe1bda119c23f0465224e1be837b146d21962838864910b02340f848758a5e16e2432c43f0aee3ed23f5c3f90fd5218600c884b804a20f62ba87fc90471c4c32748198eaa0924403c58b0bf5009600c88070049203674c8d3d08f23a52403c58b00321ff63aa905a8f6b15bc3f885688a771bd45b181bf0a751d360df85bc8bc7001c40345a393ba09f4515453b8dea247c2de4511846e17e226cc2430bf5130e7798f050cda3bfa254c66514610eae16887b10595065e32e8b48817f092405ec3b716e100965b98024811f16c41d0402580321cb401286f50dc20e341c2808f017a1d447af87390756065c0df85bd1a2e02fa1d5c9bf160e2b145a28a10817f09243a881bf170e17442e7807f017e196a0cbc1970a2218041d58515095231044cd44a99c7e111457f43ab938a203456440bd804a023c05e4197940e28bc4c689f9142902f61bc8019014e02f42618019014e14ea05ecb0714ba2c24575860107561a2c85b85a312d9023e00c874d0dd21362012c019011e178c05380bd032e2c8428a8024832f023c2f180bd0032029c44289c515921c8c13e8a81142902f604785e3003226fc5628b07014e2bac24e8601088219dc0cb8c0c814f17345ae408f8bc602f441184a9014e023a29dc8851031052e4f1827d1461029e00c8755017a092443087fd0bf617042c9807f034641a44e28a150a762412047c87500321d5405e82490ffa174c0a587b50cf60d8c05386c50832023c3f244a9817a12a4411c4c3160d12a637f8c730f6a02f437f8c731032145400c875504921ff42fd85c10a9e155c25481a30b591ed63da89be903321bc59147bf8e1621f23dacb090cca1a2c57445e397e6006226cc59120b9130e4428b20817f02fc2fd414b836e1ed2053c67b09ae052c27a8a34804b2c1c6358ae28033130c00c8025014e33ec59584d91032285c53485358a3e264226cc4c3003200940538cfb165615f457644c3803200940538cfb1e15029e00c8cfb004a029c5a084c30af2161c57c90631221130e0128019014e29d40128cfb0032029c7f78b40834b180c33940a79c62009400c8cfb014e130c37a86f3071629e40d28b170b86212c56c8cc112da2d0a0d2c019004a33ec05386fd0349130e00c8cfb004a029c05e8b170b86212c56c8cc114de2d0c16a868b150d02565c28a788033130c26c83850032178c50c40198986136437a8019012a14d42ba85470a8a04cc21d87bf1e92162446547bf8032136437a85350aea151c099809509860e1446e453596e6025667d84c309b20e1450e86f50032273c1bc889480331efc44980a70986025429a8019136902563df8893098614d426c86f5037e16f424b86e9112615d45c38ceb014e180426186f310ca19c414080950d0e2724279864c8a6b14d452947bf814e180426184d9070a0de44f58a090e0e1efc8c68a128f7f130c26c8385014e224c504858111aa180437a81bf0b7a090424b83310ce21a2c50d44c389b21bd467d84c310461efc2ba85470266160c2c2891a8f7f1364261883d11fe0de41c9827d0f7d23fe41e84c319f6278441184d90dea200241ec4c309b20e1467d8d9d145d208e26184d9070a029c449857912d22832276c84309d9196e3a983630835130e71884c28c0f090419844c38cb6181c05384d906f21bd467d8895133627142e1870b0986212c4d944c39982130c4f1465b89b20e1467d8607142a20f405386010dea196c503849d050228ac33886871046152c21d8fae90470e341c586f30dd204f401687e388ce193232dccc1126e28c2303c0a709b20e141c6838b0dc20de437a8cfb0fc606fc2de85c10bae181c09e865b092e2254411802d095a40144d948958c023ada32dc49713ea27048028a068c0f152c0f984cd103d136644a865b09b223fc30389ca91ff225428f88ff0cb61364490899306f6199c66189ff0729248644a851f1002196a47fc65b09b233ec4e786071129230638986f70947183c25148bd87d6230244ac65b09b2178c44980a70cb61364570853510ca09041988cc7139914d613e853484ef184413b489396e6029a439c1bf07c521964da85811195196e66a865a903315d454a480f888e152a32dc4d919f6))) (q (ReplayFast.packedGroup 6 0x446eb472187c60bda323c6450c961bda321c6430c8d172e25d86e684bf003c6e984fb04be18bc23584270f01097e19380d903f6095412f87b921721c842aa8deb09c633442f080791bca41142d085ca8f9f1d442fd47819bc2120c6f642ab81b203546e9800f1a31081e2aa8dea815b12446f34011857e3772007c00f0f9e011c12e400f9bc237b42418de6801b081c02c83ad001a44d4056913300220aaa006c00d001e1e0219bc05f066d0a9600882a48f9f064c6ee47c79bb60b1c6ee47758c6a097a3abc2fb0ead094e357863304a601dc03a800f1bb237443e383dd068640ea129c32700b61dd43e7825304b20be48248dd887a30f442b94e83811a07d247cc8f91b4e11e47da48f988da11cc6df4883910615f42c4858311f137ee33e8369204931966fd8c648aa3156c2a886f69beb01541694df19be20bfc17d8df49be337c417e8e828b0f266c62a898c8af315e42c3408984aa022276ac04d1f5d27ae214845a847708ec2fa499393d6264c13e8a68839304140e44e4f88f23b526bcc4831f85359e28f8abc9a3f020c08e81e296ff044c5bf488d8d02223268ec2ff05fa393a63fc74b18fd0ebe23f83ae9a3734746b38d1b05f6347a6b3c2fd05fe359a6b2c2c50c4d1e4e37487929a3b34746b283011af1046e33f811aa0bb00ac014838ea0b701c41905057851e2372784c44d1e12204281fc0290a5a37e62de8df90b6d40f601681c7110114ee39686fd037e14ec0f88d0907c52c963408453164940de306828b10214096147831aa047199463e500596fa4014681501b921a142c47b501381ca1ec27fdc479090a3fea803c7330e6e1b227fdcffb19d9401623c8cec81af035c06a8c9aa003485c1ac435381ba0d4a7fecc9f145517de12485f69ff7337c0298fae9ff309341984ff58db21b7c2b64fe992e2047457a4fe595fa15dc5954c298afa30a27e9c0470f293ebe37d86fd0f293ea638583ef0e8d3e763438ee29f0b2454332891c9ef7237c13e89149ef3259408b893a823f090408f40e981d21afa7bbc70b07de1d1278ecf1d1d260eb47bc4f67876e198a663c34f198d3d9611f802c9ebf16f427385b69e9b0bac1f347d5803a1f527a3c27d0fe53cce34083209e1b0a4c785c6810c4d3c1e07282509c2b12147b24bd7889a1512074c4fd01d12b1e10c8ac6804700ac011801d05d91f4670a87d0808301045eb4f05943610a40094eff989e162c77ac0510a893b16345867298271a046094eb189fa3a626fdcec51d6237ea779c67f0c553b2e07d80ff0b713b160ed8dfa9c071c4c13b88c9005929b62e18a6d0e8537ee70181d51bf53ac60ec8eb09d370e7c20d4e9986961a923e6c70d0f993a5637e900e9d1b009c0a14e73847e050a079c0f3035d390e0bd87f09c6339dc23c8e729c5f0bf419283529c5b309c82a4e15a42e0d4a708c68105e11fd607c87f49c03020c4694dfd8392329600d8ca49bf308640e44daf8eaa201a196c07700ea37e20a8c32d02a132960148458936300ac014838f0f1d26b62cc85fa93571a0431249a9808605224d3c4370b7a16e4314875f8852171a0a8c75f02a1261639a831a918f19f418d46918782198a12dc69104b5205e2dc85bd09ea10a43f58880877b0ef44d986670cc219a44d589ad13623a8c33c820517060a644c288170afa16242c189a7118e26a42258f0d189d26161de8b731365232e02982a0877b0f0c63f83bd130a1cd43a589b10cca197c4d589ad0c7232942ba843b0b1a16544d38cf7118d0ef646589b31b2226ac1de874b0cca26c21dec8cb13660ef463f4d91877a0a5c1d086e90de6177c39a86269197232c33089ac874b0eec1d248cb9196199c4d549b592d200b409283a291970a5c10286691361232630784670ca50e9633c82971706404431383a5085a0144092802c886f1bc42dc85bd086e171a0aac3b1076a081c0aa45818dea1ba42b645798b02232c2bc88c88b0f26fc4e7857b11a516062c38581136935f67d08f691c5a415417e8f469aef011c1104d6d8f2e0f0c6934cc78c02331c30d4d4f86da1d4c20c40bba05602ea692c05314bd13c633e8f7a89d313a427184f11fa5345e1f186e119921a0c1bb4d11841a0722684c4090e7133ce28585e899d73c6c1d68f7699b306fc7cd4cd582ce05946b04cc7915a09d416a831a99431a047848614992f1d3c6794c8381322532633c681112d204633f88108077033c01d4b698d022da251ac72d1469317e3aa8fe498a701d4721417d82fa04021b5c36b06b6031a610c051209a0512609c293202d30460288456980f0e241d14c058b32151a19fc1150a7103a619f80e8979f16645e749af935e1afa578c57d0b062bc2601c321063e0d6c17b4bff811a0d9a5f6c0c101861a925f5cbe309a527962b781b50ad90d861b0869f0d85114633c845113c92f660df8c2a97af037c04f4bcb8c16112c3124bc984922dc2001c0cf00052ed631586270c16115a488c00712212e7633c9028972f19e45c5c45313c92db620280128c8f191c37b4b53849207d25a2c6790df6189c375884e927f19e449f4b3f8b6e16f44cf8219018d24f681f801891ab24f446a4b33841a0742596c1f503e203ec6024b1f80a2052258dc55b0fcd277e01681bb11010a7e14f89de961f17341b74383a3020e0a585c44d09b50f5e16a81a307ad) (q (ReplayFast.packedGroup 6 0xe8c1c486e9151e017c15c82c302a63c647c88f5700820c9c2d882f51e72096468787750c5e3e04032842f09a61cd433d85df032d016686e83a9052a0a3c1d18389151e39a402b805f02fe0ae416181531d1e3c647c88f5703ce016407783270b620bd475f841d1e7201d412c869b0eea00fc7ce405787460e241d481d3151e39a41c88d9500ae00cc0658e8f190603bc0908787006e1dbc03581a9014a001c7ab830b056a3ce478c8c2f0b61032e1d183a9019604040c1909f1f19032e1d183891cd2032c0b1820e81972a3c0308e691d7e03c403a803300ae0e8c1c483a904ca074c1c881210f0e336c06580d51c3a3d5c02582b5061600b478c8f39185f10746174cdb9cd20e4401981d31d7e03c466d8120a13f122484f80531ef9054e1d183891c3a2a3c734839103a60ea41d186f50dd2054c747817f03e9054e1618f5702a6058c0b290131da5054e07780cf007232cc65a81210f0e1c9c8778777010a0bf479c83411c5a3c640a98f74a13f11f42448f9d9f0201947be420f82e205841078ed29f073e347ce8f8289b31cd426c50998ea2423e36484d701c642325a8c6f50a4614942d88b50800b00142738546a11b135c91084d2a1171ecc4a948ff8a1a23fa841c443193d034601d9105228d00be068802ea02b069c8ca47ad86d22f0a26fc1b5202912fe25f87aa85230a14148802c897f440c3d6402f897e137c017507996e6237a7bcc3eb2321045683c8f79022a044c50850799206231408e88de9b9f373c48e44a98cce12a273fc43f0a0e15dc29f85eb03b61322631c37d18c5392e7258cd51cfd28fe3d98c55147d41be2e09046a0d71ba42b740af8de61ba437786f5184e2aa4057864ea0bf049c09b802c8c831c243204e4f88ee393a6b3c6fd1acd40fe256903e9c5f033c7174a03804e280a3ccc72d0f31000e1018002979f1d545e745f78eaa17da6f0c7531bc141761e385f28fc71c4c3f150578776415a463c36d118d232638988c8865b01cc1964eff8a3e3bfa824c215213d13ee37186eb0042194c27d872b208a3a640094b3f8a4e2cfa44ad06f112940ee2cc8c5e9407006c5014431884e10c42a54df59bea0b420e5c51f20c616dc0e54fcb809e41aa7e1c23908250a968819133054a054a7cec4771f293d760268429099a11627a9c4070e713d2e2da902a91f33d2c47c847d08ea11bc6d24f4b9f963d2c24484811b613d2e7d5848f1b41344e6898f809e7b04e45774f378b1a390c347468d8cbe1a3279ac67d15b53bf646d8018945f19fc2268bcb1a0a1bc4306854b16c63cd24f8c371048a106a2ceca2f0b3a27c2751c373178531a637d8c689b3b098c0574a2f99f628ba3e0c6090f8219341a48e808b3b167477e48b18d062b6a2cec59d116241f2560c515181616b40858ac099fb1824408468d8d1a1ad23dec24d0f79311612185f891b71a0c66448358df633f22cec59d145e3a8c41a8e2a8b3b367446d859d188936765f98a2f0b123672771c1a3161d3a8e2ba8d9c94430a2458a4835906a1d4435f868717e628bc2e08ee2931f11347514835906a19e4510875117e628bc4c785fa906b17043a888350426174c1b18f3707d610541e18a2f1f3a1b0a79bd06f1dfb2fcc5174efb8d020d947a54ef98cde12941f04ef1823a0772711cf3d1c460bf47ae4e339c662d243498b4a9c671a2c3468b469c371c4c2b746418c061a4c32049ff8bb227fa184c083061103a607486c89be7150c7194df19c3637c46f94ee9a0ba1f9a75cc56f01f21ed20a4c0510a8641340a44c6d859219be1a382b282a309640a845978b2e19ba2ffc5ff18d9390e28f88330a8a014422c8029084e15a4721856e8c370fbc4d2451d8a3a186a745c69303493a167788efd075a3a12740c4fd0d49339e221844115850a0e0b5828293a71d2c673406580ca274a719c0511d72116a70dc07b1be23a041808e8a944f009c0158a270236116a70bc13b0252128a3f4c0510fd1381607080a09bdf1d546644ded87720e826f5c1f1009207ba6f4c2dd1121379e07f8e329bcb174c2fa4de384da00b26f0c67d1dd1377e07d81ca8e3f1bfc4b48a1b0ded065e38f81970cce198459d41978e3e065c5a145d18ba227fa0cbc6130e3e065a17ac02b05e9360e6c18f57090a3d4a622c74b188937762b1899c9bb70eec46e4b158f0a18a2427c67b109d2c4e5898b1490cf1d4c33e8866874f18a437983a69bb3113c2a54dd78a52119c2b747e38c1e1f8a6eac5891f29374e34183209ba300a400f8142983f13d460f40ad815a386c70282fb1c2d373e4c181131461346639a841499073a3c73481671b292fee1be827d14de0b745e881d9072d2f5e28f8bd695df163c41948ff8d12197c35a48e58d0218523e3c43b092e320a3dcc43b15dd1d860168fed101d0aae341801884bf1cd426942538d0623fa103c34b17f502b60568f3705fe3bea056c30105fa3be2055c04d14bd00464418e6a801f13348a6400d9bda00340568d18801b1f1c6f380111bda00346e784771bc615742468de8801b37b400684771bc500360078dd303f60c9c02d8ded0d660aac00680ab1bd2081c47287670ec2377c6ee8253058a37bc12f8dd4840f138c10340ab891a37b2006c0791bca01d46e880771bb202ac19382ab17c618bc00683cb1bbd1e061e58412820f041408386468023) (ReplayFast.packedGroup 6 0x380a176c00705d90dae003836a902f001c40b43a5800e0e92494c0071369238600389de915f001c59f489b800e2662442c00714bd0a7e003829e8fd7001c3f54881800e25a232dc0070cb516c600385b09073001c44044bd800e12f208dc007023520de0038cba903b001c54547ed800e30021aec00706b91f960038a3a848f001c12347e1800e1f921b1c00706c51f1600390088f4f001c80540c7800e031a3cfc0071fd91e1e10480248eef0e141dd88a28eeb236c43045bf892e16fa3b7c497216d1dae0d182d521f11da613e851c8e7b0d94186469b876e0d94147869a8e4f1a0c04c831e8e4b331c35b46ed96ce1c62356c67d13a51a8e36a83d28d37322c169903308351a5e66c874c8d131bd43a64659871a0e140a1464b8b1e2ea2047c007011d191e1a783c1082517ce0038a208bbf001c41c8b8705d603c22e5cb3303e914be223854489df001c09d898a89bf11cc790429b85361a044db44c3877213063aa824d082d12a633d8ada88f71bd483544578eaa22ba20fcd2f1a9634846c78d9300d2366220ec16507650fde2398ee087db04fc2a5436f8d022b6a1a2c49710a10d0608b8fc0861b02646e9430b99d63a4217ac13f0a961bd41d142e3852e0b22132c6890d6909661228884847701441fb42338a423fc2107c665166d080e1e09076821304246e1900d1f8d076e09c889b0dea151a084c6a31c9e36da076c6fb0e5a216c671405f8dfa08fc2a08fca8017002c3248bf480b3164c11d402d8d5a1acc7b8400b80be01b415780ed005a0ac415e806f0c8a192c324810708d214ac00580c700b2080c0848ce30c8e017c0ed82330981076e15c85ed22e61a0c554831a821314ac39b86e10212076a101c06102461cdc0edc4d30bd9016603682af08d2017c03782b1018e016401640ed855e0ac4037806d00be11a401680c701da016602c904481db0ae432482bd08d2002c157806d0c8a192c02f80ed04d22aa46718737064103b615f806d0572192415e85f3055e041c4c380ed03f2076c33383190cd227542618e2315c20bec10141db8572041c4c382bf0be6192403682bd055e03b40fc831903b62d0c4eb8e2315c21abc101c66d1ea9076e15c8107130e0afc2f9864900da0af4157805f01da07e401681db0952199418c89e304fa130a0fcc929168219945a540ed8632017c01680ed015a3dfc7108f3b0e7a3e2c7818f99103a107c17141db824a25a41d1400b8016286a0eccb170b862caa0d4c0830019041e15f8047084e0ae402f82bd020e06a425281b508d62f8c06280c30566009c1358a2703960fb45778187082506a608382bd008e0ae402f8469084e070c32586491f5e147c2c781d9024e378c0058f04820f0af40238faf084e0ae402f822100e202e4072903508d6192432282af035201840ec8555020d076641981c2835300247824107884e11ac016852b1f5e06a439581070b71070e22d8457035f19fc80b41a9884e11ac0d4845906a2405a0d4c4b906a2135a0d0c4711af105fe7dd8fcd08da3f5a0a9cfed0a95048622284c881ef2cac5a18b41100a2c5a078c52f0a5a00b2069c18d1f21033e220878a8197409c41140c9842e0f6c0e440a580ba2d7a043cfbd1e8219b47d9408589be409a030c05f00863d9202cc1c30bb20dba02bc1971f2900fe4f189a313b900e668e800c806f3d3c71b82fd1ed9005e7ec86af1ed500564ee89e30cb2275a001ce69007e2a3c02c89511d7e01841c883a907460e240018f5722f20c2c15a8e1d1e723c6401c81d904b2016c00a841d0b61005607880750dda005c3cf80370fda04847ba816322d1000e1d4828f07460e2402c80031eea086c0b081630dd21bd41d48e69007e2a3c4a88ebf01e20e446598cb500ae38b470e8f390072076406782fd0fc1000e1d18389075239a401f8a8f00b2254475f80f100ea0e4419482031916015c70e803903b2033c0018f390682306c78c80c1068a016c0b08f9302c604843c38727002a1c945228777035e13bc7c480870b42172c7c0405980b20ea4147805680b30ea41478e6900b23a3c54780851eae0c2c15a8f391e32029420280f71ee902961618c82810b39a470e803900b23a3c01f8a8f07220d3c04282630682306c82a8f19016e03047ba83ad014a3afc0ec80c902c609443aa8414819303bc3e28696814b00fc47083a2810b38747348059007e2a3c1c88f39010a076475f8d11020a0e8a042c2fd019e39a401c8e8f01de02143bb87270242058c8098c8280af00fc0258057013501667348e8f1da600fc1c883a900b238740258057051e026a02cc1fb02ca03bc01c81db019a425a02bc03f01c23b4c73480df1b2a05c401980c9151e0e4402b8e8f12a23afc07881d503f2425a02bc0e101be3b4c734830d1b2900fe1d183890752074c7348391052a01643c380a500ae05fc74780ef01963df401f812102c6404a065c6e90dea129c032856e814b01643d3876907520a3c1d1838903a62a3c7348ed3014a365402f82c302a63e447ab804101b216c40f780cb1d1e05940fd822a819704048248185095a3e346ee847b1f01029601980d302e201aa02cc3a307120ea413281d3151e39a41c880591da602946ca803301a605c4035876b212a048407780f11d1e3afc0308101209220dc0d0899d0aba349475040a5a1ba0ea414a828f052e)))) (q (q (ReplayFast.packedGroup 6 0x100c417c661015e234441786610cd202bc7f78a5714fa3fac4fe8275087606b2468c6610cce230e7f78a7287b31984333897315ee22946258a1e817f069c1ec40af815e199c33480bf1286230c5b98589182629dc4898c4f03b6042c62a8a229187250c0578819017e19a45b9848d0b12121c4a18667015e230c0d5891303b6258a461d03b11ea23445f888c292c729dc29a8a22835718240d549439286304c4a180af0c1206ac05f866916e6121c2c4848d0b06258c485496f852e376a4b1c9cd159e418c5f8896e928702fc3338b290cd23b3c53b493586261b0a404c6fd16cd0ebe1d788091dca3682483c9c11b2a11fc7c046438b1e352a26cca2715dd02fe433893f017d093e28f85b70b7a364c2ec81c8817f136412780bf049e02bc26c8f3d00320dcc05e8f67076e08d44ea424f89b202bc79e864306e602f41db823d049e1a8c480cf6d018d190e0578f3d06e602f47b383b7042240e408782070d4603941fe82d305a20e146cc864289b302bc5b9857509b21ff43d0c5830b12199c831890689b32dcc2c1848d090e15d433384d9131224d450b8bf101d2280226cc66716e612342438575015e13640748535132a250c5f88a4889b3160c2c4866714d2241c4e38b2706f61a441f58f7107a62a7a057c0af182613623bbc8830e35136605789cb0eee19a426c829714b61c1c4de87a11bb63abc48047a18cd20a5c80b867f158618243d0843b14b61c1c4b18bf1091a1c6a26cc9cb0eee19a452d8a0f214a02bc3bb89cb0cd2296c4de8a55130e405c21d867f158629d44b18fef0aea162426c890094eb2fc42468fee94ab3b3c5794a4f97da0ff20d7c297035d28e60a3800c939715f43bb8669015e18244fe843b087e03d47f78a4e91f710ec4fe47778ea60dcc5e180ae86c31d4463740cb87761bfc42381310dde272a057c36101962dcc333866911f615f457d86ff051e1ddc1dd8dfb015e0e82505c43f15ad0d861b08f6493ab0ff4351c0b705620eaa1b0c0cb141619a433383bb0d46121c2c185750afa295457d8a9115da0d8407483ef08aa3dca351c7150196282c3348667157a0fac351836103f2275461c8aaa86c302f411c836107f91a8e3348667132a295453a8a77147202f47fc822314d21a8c70b4abd8e2a19a43338f6703f229dc4ea837f1555282e1dd86ff0e5a0e142808a8f050e0a5409284a31579032e7ab8b730cce15d41f5857d14aa282c1bd80ca9ee30dcc3a982030fd63db634e86c29eaf3d5c7b2c66716e623ee2c4857d11f53d7e12480189eaf2dcc33386690afa1a4457d465b87720fec3f5824b0cb506460c58191082d26e633089b89eab112407a4f4f847e051208dc67f023528a6334866114510e9e14b83a69d433a847a785449a4b19fc5d08ef3025634927a7c5230a4a3c627a0c36508ad3ce6340900e9e330a64144887e9e0b405c5c1829910fd3bd607f8b1e9d4318a43788544874f18a41d3860b0c1a3482602ca2718093a467148d2597961bec31286f10dd61b946924e4f8ada087c34c4acda17e038c56644038afa100a71bc0f90286013c7144e2d8b8e0172715d0a7063938a631586271c47114c3c24d0590fe1e142248d04823718ac224811a935b2f2c2268ba10c4a183451347878b1e2f5a042c60b01091afe396878684871d4412189ac84af1d4435f867b04ae4262452c66711492ce68e18b389c2f17ac24185369c0715840da4dfd8a3e15ca6f3c50309ea374a0dcc2350372329a4ffc52713fd378e3a98d190d8137765d38dfd0a05374e2908f5e809b01340fa4d998eba00641194d938dfa1cac29086f68c87190c3614d7985d60c6a321d07b200e190a690c1411a41352e6a585470a8a111c5134d4b8a461e7c513844f0a99214e3e788528d7f1d4433d86be8f9f3bd42a340e98ea219ec71580e90f9d34be77f858b08b21fea692ca3b0a9528160298a04942f199c50b4d21825a21fa675c3710825173e2e78e26965319a459449b5876e2a3c1c29043050e0a5466386ff0e5a26dc55e88c1136a04b40928cea957b26dc55e4d1d8b8217d2688c5291181343e127907499d70e1482183b7052a1d7454780fb0289338e049845899b710ec2858bf099b30f043924cc7870a0edc4514cbb8e26390a5c2cb85189d322e1f78b0c93970e244e54c6f8cf61b22617c58b0ff5307e2c585f69397090c0fa8209109e01044e58c228ad715c42b5846717c51f4e1f790670b821f4c0d18502983738a46274c0186ca21563aa885497ff0edc64547258eaa31ba34dc68b0e49053e1db905719160a3c1b2869b02760b4c39a8bff0441032e38587470b820ec41d987450546053c34380ca97eb3cd400c41db8b32076a54dc3c115352d9e28f88c096a31e7c2a345cb8b9607ca59fca8108312c5609f8a8e951726c422c4a5f859e0b2c522c0e704410cde1658337059d249610b892485cb0dc4172405f81c60282003c00700bd054e00381529043001c41040f1800e03c2076c00701d928ee0038fca945f001c5a84291800e0a42513c00720bd03a600380e89443001c5174a1b800e2c524efc007183d274e0038a26936f001c6f344a3800e128a460c007118126d60038e168e3f001c38f40ab800e02aa4ccc0071a49081e00382068ec3001c3b0498b800e40f229dc0070a751e16003878485cb001c1724969800e) (q (ReplayFast.packedGroup 6 0x1d546874907920e272a4b1cd13138e33d46ca45258a860ffe2238962811f0ffc2a28547088e04b4292808e939b19fc56d4017802e3f8c7b786b11fad272e6cd8f9108f23e1a307c6f30c1e18444e4cd2107451fbe2838ae4866b3e5c6cb8f591e36387c19a80d520021fba4e3ccff08da363a4e0c0c5226d1c867198720937b38cc7bb49b98a1210fc5f84187830e30d24d6cf911b2a122c7be4619888614dc368861889731cac41a41539e12113433f8b0509b6012c0a99037013602e425c9050932f14844af84290b7926561868c931746094c13180530852266447088751d811c5e21d87fa816702cc38b4437837e10da4c8cf09089a40dc14e81528ff7163c3fd49898f0a26aa4bdc4530f0a2be24b9c44d174d25be0158369052219f46bc496b91361f1408d49638a4a0e8a4afc5211412140a4a2c4491425250e3048d66926f119c48bc59f0f69243e17a844b048523f645281bf00fd23ee815805c91e33c2440888e3827a04ac3c248cd98260a4c3408d2706351c860108f9687d31c841f443ed945e0fb2292c6f50a490216304808491871cb45fa48bf8a823bd202cc5d500b122960148a029137182c7aa480f8a46203a44bc2f91af921463888f36905f00744e947d189223fea2bec0d50fa10a7e2be893684870a7c12148278ea23e7a3d0cf7f1f0e11b47c8457d8afa2e6a1b3c68301220d9a38ac7130de61c54440414d9ba612cc061814d1bcd1de60618ddc8eef1bdc3c7854118211c6e55782ca8e2b119c32b4707852a01441d447059a4216c41d4429b8052119c14d4525870e34846ec888088bb02bc83e43bb8776220438243ff876e1bd42928523011d00b61af83ff08b9005e016801684e70abc13941b9816a06e2382c929004e023a330c21f233516ee0de8b0e86270c4c5f44589852a3092139c2eb04e5160e0858ba68a7b0d9466c4529837621fa277c4a5063511460e284510b761bd45634451838a16f2176c67d1c56231a0e0c02900360bb441c82e90382031a1d3c05d0b750d266ef875c81671b3438387050166292c6358a7280ab0dcc16982d100aa0d241a38de2842f032410b814d07450e968a681f483b7090c14a828703b50a6e29487b484af1bd41c487b484870e841d4813b1101076e27788810745044610f821b0ae103a606082f107f61d02065c6f50b6d02be05780cb0e2a065c12186690cc229f4074829b07760442074c0af019619a43308a7d04861c540cb80e912de0442074c6690196198405789db14fa1c540cb824312f6095c59780e91602076c088cc0f122d03a633480cb0cc202bc1218715032e03a456e857d0221095e334866101d22b742838e7f17e22c0421d83a681d319a43308a7d052e3bcc2268c751601032e057824304ae03a40658679052e226c57c86f30a79032e33380af0cc2090c12b8a7301d2160c065877884af19f46fd828f06d2129419082cd05960eec03840e984ae090c1d280e90cf22f2c5c18d21189d0e9612b82430b060a5c33c8c9d1c51095e3308243015e095c33c829720222be421d86f3074a11442be858911f9114638d89fd0165095e22882570cc2199c0578af712e62744569843f15a642ac24b885116711146057825708a2090c14b8af90de61c541d288830cc23fbc52b8945149639fc53544518cc2199c57b897315a639fc452425788a202bc12b44518f421c1c33d858304861c542288b831a0a0e241d287768f4319ec2c18661048602bc38a88d514ae23ec80845838cc2199c0578582898b06ec470840903dd0f6621d90aa848702bc3338661048628a449f8a1e8487198433483d9015e090c53e8707098a1c6c2c49063122d14d62268d24898b02bc3308669048629f43338b3b07b2131478686f11321131605786610cd2090c4bd8a7d0cce2cec1ec89db098a15d42438ea114ea113456e44c58cd2198412180af105d090e49f84c507b214d412186610cce02bc5398779981e243a29ac3d9098a02bc29a867917962e2c51087790aea2e0c488477997162f2c3308b8310fe04ac501815308763fbc5358a7b14961de453045358cc2199c05787a1118513161ec84c5104e1d443d686610cce02bc29a8a72904f02bc41388bf0cfa0da444b8293159a0c8245fc67d089a225a413c6610cce160e5398ecf114913161ec80af01d219e42628583104e2e2c5e58661090e16242468b830f3e301445f88f117e22332413c0af07b203a42628fef0cf22e2c5e58661128a2e0c3cf8c0511c616245bf45838ea219e42268c6f09b645e40d644c581d219841ec80af098a1c1c4138943090e12342c1896b13922fc4565494387b203a40578fef0989209e41383d8898b19e45e58661128a29ac53d89970b062e5c5c18b7f10fe238c09389ad1496141c0418bf1098a10ec24e8ba714c103a63308667015e274453989730e0e2e7c4528b730aea121c0748a7515a5100e340894282bb057404243d9815e19a433083d9160215f441743d9880602bc1ec895f0ea21984333898912c61eb457b49898cc2199c3d68a1e92c71d443d6857d0cc2199c7db897287b3100c05783d912bf36d433e86610cce2bdc1b4829312870c34190809317690f6620180af07b223461b48b9c905f3fbc53e4403880602bc3348661105e15d42be84870b1212344dc8b0111fa03a455f8bf10c0e257a201c0af0cc2) (ReplayFast.packedGroup 6 0x3a4014919b00b20512127c3b71359085e1af8031076e271c14b804f0eaa130c20b823d018e174c5ab81450052116c4d6419180620edc0c883a10dd21bd41d4875508360cd40bb81af835e0f420c8c3b700620644202835f0eaa17e42ea8a2e83ff275c33289e283230d7c1db83a9074200c44e386e90dea1d5420b8177047a0f440638469026900c61db80350061060e1b983831ecd02a600983f107060ad40544031876e3204018414195e20f5206acaf107a62962035c977162e2ab480a8a788063060c0358031028206445f183b701aa0a5c14382950f2a097c1d7419183060edc233819107520e8c1c485b0835f1bfc169804f073a0a1c530864505a105060c18031076e05041d483a322f20e2403284d5085e16c20a0c03100d6060c0c88be306ca249c0a08297052a1e5426a419183061c4c0358031076e1bfc0d7819107421fa41438295042e124a0c8c18308ce01ac1db8065110216243da418b9f9e272c6e64141876e062c06a408f93aa2a0a035c06b0062147c79e83b70dfe023c292855b1ab604b40a0819114760e743f341919e7a0edc1d0838711ea062e1af81348283119c0a0406b80620edc0478525021100c61db8c81076e01ac1af83710062060c0c8818b050e0a540ff87d7042f1bfc2cf8551086624a20ffc3b7073a220423287d7018e167c2ae8239033106760da846b149e15b20c8c183076e064414382951392109c4d64191806201ac1af818b876e04d20c1c3b7120d04d61d082cf070e0aca018c3b70062119c0a08135052e0a1c14a845512521ed209ac3b707520e846088881026a1ed20a0c60f1ace0e241c38704806300c41db814103060a5c4da871307520e8437a83890102245c80b87c10e6a280c0c8856883071154084414180d60edc3078d6707120e1c382801f02820ad44b44141876e183c6b387131e7a095c1d4854312c501ae1db806b0282060c3d484551359060e1db80d5052e11546fa82d1068e104c80c8492828301ac1db814107520e8c3d4829508aa2204233896282831bfc06a804f073a0a5c14389b7118204942cf888314d103561db82d280d700c41db8f3d00d60ea454782870282035447a4141a072270420940d587520a541d18881050e035415886a50fc503561d183890de61ba454783a91e7a1c548108999049e03542098a0f0d490356440838922d21dc2035c06b076e0e74169406b825a050479e83b70742202414388f4806333ec1b9803080d31c4c251865680cb1c1c03240318ea60edc20d83591e7a1054108834907fa0d2c362867908aa0edc1ac83490ea6106c20a824b138208441fe834b06860bb405083470646085c79e81630d560354018818300d6258c2aa84f30ece28cc3638a0109d201a46298eb480d338f42718e871d1201a473d406b80d6056420f406b89e6258a018c16311f20ee40ce856309e6062c018806a83170eec6958dbf1b8e36ec6d38d5300d234d206ac24b05da028419681630d56062c0bb88f9077213cc0ac80d5077628cc0ff43bb94b60a7a1a4c7530836105410883850cb62a3c2808135031605dc1a4846507750d262b884fd0bae1a841a447678062000c6c18c1d064e340403544e39d4e121474b441f883e000a1acc753076e105420d8211141e0d641fe448982ee301c0b04359876e26d402a41ff83fe0c9c1ac876709c612242478f7c89c736542408d3d1b52138c66843b9877229d4244848f1ec529d66c484811b090ee61dc8d8a89372a54441849a94e7285c22d43ed87da1ed62cf8492817741143da8029017513b62768029096d284e7ea8a131ea129ae2a18c2088f33bac23c8ee694ab392c0b8816b1c811f5e2f887d7092729544e98493090e12346d24a5b94b612046bd8d8505fa348a534c45513a5298657f8d1110fd296e6c48d2905fa360252bc48508f23d8252ac9d314aa12242408dc294ab36ac2478fb881d31d5407485cd0bf1293e06187ae949700a422d4a49963604223b8c6e90e2a119c3b88dfc916f3b7445b8daa943f404c50f4a2f8a020ff2288c21f0a210ffe09f83fe823f04c408f49d393a628bc24184851b9128be6df848b1fad28a666a8d42895312a422c40e9870a33140748dde94471cd48868d1892171c1c21489c891eb0b441d78df50cde1d5451148ef91ea242c28488ee944f12bc06349d593022adc80a8b20901b20344ea8a268d8f1b1c7954a279db234fa511ca0f0825272644089c891eb141c28688f49443111c69046c79aea121479141ff83fe35cc2448f2083ff123c2408d6e819b3f843638e3b1ede3f5c7988eef03fe138c039832700b60332432cfe715ca2c244328b36943f40cc1d449d39f763ed42488da6877338547b5418787721d4c1618187083610545478239232e1b0a19ac3a1070e274a06ac3730d560cd2066c0cd21a101ae06a8359242e01aa1dfc3b90c5a31e40c783be89bf137c76843d593022adc1ea8b20942f109c2f84a138cda3f8a507c0b701820942504c67f08922eba146c99908520a3422d4a038696293a26fc4df090a11e478f44df89be3c92500ce0b090a381a018c033006200324fecd8508da361a1d7c2d10cde1052084c3af0211276e6bd8dad0cda368a330c6610bf1275624284731d3d274e636841493a30e0c20a49cb88f23f7a4d6c9ad139612442418d8e9397366c2428f7e938f))) (q (ReplayFast.packedGroup 6 0x33a2127c0391c99090e7188d36842f2f8c7018b5e840f34c4447848507ed076e16a8890835f10ec19741a192da239a0ccc2af059906566f881671a35062e48d868b1239061e7de8fdf08da3f3a0bfc4551106167c22e817e830729545148d3682ff21940598fb482b3166c394414f808e05161ba822082832ab416e89d6827713743af8779103d04d67ca8ed702da3a4a098cce7030504a66788d0a824b14fc2998536823f02dc05c86a6822301040ca81f481d330a47f240d581d210f406a8fb908ea3ec2074c17f03423ed423b8fac81ab12042378fc6817b1a2c58440b3816602f457e40cd8c3e30340fc40bd887e110c56c40b38882110c56240a99f0a19a43338912811f1cd426d408789da10e2037d1db13821d6c2b9406b888a2c22032c9ff144e22ba02cc41103e1011680a8ab2806f278c5a58ab906fe2a12018c045006e00c41db89c700b23cf43928593049a0b0c15e835f0ffa0ea41d0850f0b0237942ea833680b31ec4110804307510116377872f00620edc82183a3058640cc74d4037876e00da01fc6790c2900de01f80370062076c0148045048229941df813111ba415c16182b9082607d446483eb008207bc54084ad133a170444a404583b6007c0188a1f044202dc05a8371082628bc1fe828f003100fe05e80312066287c0c383a8806f00dc01886ff21020a5c3d487a70dd21bcc1c38061007e063c0bc856f00ca18a201fd03300863d3c110844b06e20d4430a4037806e00c437f828f11460d946638bff0dd21bcc1c3903300c2106c20987350596412c1909025138219bc1b380710fda119c0c78110806f00c402c82b90586011413a9173050e32040438a8f07461bd41bc86e90de60e2444088c9032e02a479e806f01d20fac0649055007e01945f184d500d6407401b8f9480d732040cb917317c613546fc80cd033615d4059808f189a01aa066c163030a158c0668037853e03544328036807f00fc80f901d0add00fe82a83eb1902065c8b989c10f86047c0cd85730aea087c2ed8159207e10a4059803f1c66225c01b846d1f79047e8b9815f030a15a42ed811f207e1152074c4131f86407c80e856f0d322f8c6fc40a980620b0c0228a1f0442421c209408780620164640828705720b0c02291730dfe40cc1ce89b70836104c39a83eb01521b94389819701d2058c79e806f031e04944948179025211945f185610f2a1fac3e18df9019a447414f88d5006e05042408086825300c4161804522e604442b8811f08aa0a34846411f87d605fc21c829f09ea1fac3f6889708ea00da074c71322e608848ed80b901d2156c2358029084e15140a240e9832e1e8407484d7144227aa074c19714d615c42e08f9111de37547f387ef0b6502a60188059008a0a1c4db839d0dfe02a40c7892902f21f9c2b740a98dfe00c402c8045050e26dc1ce82c32066104c640822123b602dc05a80b907fa26d40cb80a9139211ac2cf856e81531f9c3c787a080b300c437f83a90742010c37486f300b21d3c2e4868f1e9d01661d080310752010c44083870dd21bd4819850100b20b2c209866f068e200c1fe84672271016628083a100620ea40218881070e1ba437a917301ce0af4177822111923cf40c78179032e16042b78f9517ca01945f184d51f222194240808715e100c60188059076e2e343aa851100620edc02c8457171a0cf44e380c70ba6389a02cc3b7006201643778847074604fc640859f0935016602c814f0061016602c86cb00b2364401883b700b2090c48780a9046a0904244859f052e42043d48a090dd2160412b81e509f213cc0ac40a980620edc02c8243003e00a43d380e90826106c39a80a903ea24940f783fd150202dc4a2809e815300ac4878131015219bc17140e980620edc02c8243003e00a43d3896b01d204c446e831303e903a601883b7121e02a41af8297026902a60148713126d016601883b700b202a43a984150836091400c89c1040e1b0a054c031076e02a41d1813b027e211c640859f14e6124a054c05900620edc1c280a9048204c446e811f0332104c0fa815f0ab2012c0f783fd110224b405b899d095a027a054c3890dd21bd401883b70152320448b806507d902a61c3838507121bcc3748031076e419409f82f5152a242c1ff8065093215d40808dfd043207444cf8959032e00840c58caf1c6501661b980a901d2016401883b7074604ec09488470dfe076c6888c811106167c02b41918f6e17c202cc0a901d201620c1ca0b15f501661ce838507121ba401883b706be0dc414a8c7900b209040cc815f03ea031c1898ccb143103a601883b7027e0bd458a83a30e0e0ffc22c842906be0dc41c48313115e172a054c3b700620e84374891f11ba0ea40948c7900b31ba437a88830b3e245c03289d280630edc02c86ef07420a5c1db80310eaa016437783a113a202a402c83b700621af40c1872b208a1bac371835f1afe0b5c326819680b30644147819100621d541db80590e4a106c11e848901d20e8c37a86e907120e1c1e88755076e16c423383ae81d300c402c8191009e0edc3928755083608f42448287136e0ebc38981ae80b301641db80310746271c1af8191071216c40748405151e1d5433040e98dd21bd43aa84c3082e08f4063848908ca0f4202cc191009e00c414b8287042e10146d7824f08b6) (q (ReplayFast.packedGroup 6 0x87e0078c448337066c10f8b03170a29fa10fc19b14fe07dc424891883ef164c3fe419b93ba29fc5a3801906fe2aca0cac08306120d3c83981e283232ac4339418f806228aa0c3c85504921d546f581f101c6061c5598c0107ca027c19c8d16830f28ac1248ebd03dd057622e811482a3261c01041338322124a094c949023a2972091c0310b3904460c78543163d036e0ca80398072093a044c01d1d1900de23c803708fe11dc6af40379dc212446ae400f86e60d7c740835f06e60dc41e0808900da036c15e800f06ca00c432a81f70186048c01b87fd01aa044402088f3209a00640994111878200dc044862d06e6036c32a82c30222065c33f862702ba046a088c089078200dc7c883c101b63e1c23a83c101b63e0a01bc03106e60d941e0824101120af406d8655058606140888037023604a45c684170e9e065c7c88f1d097e3c0a094c35f06e60dc41e0824100da036c1618365001e19540fb80c300620af40918111006e046c83f818f03ea06140d185c1080e066c67083dd0b2a065c094873919da2f6c67c8bfd18ae31c46468d15084218f4077803d02a104a60cb873709a20aac3ba8599030e04a48348b128337030c1b8835f026722bc0e84037831e09041b283c101b619541b9811103ea00dc268867f0b2a065c3d0403786be0d941e0800f00da036c32a81f7018600c41b9837104820af409181111fe606f408281bb030a15d41a784d30876466c5c684170026165439990630aae1bdc2fe8133015e38cc01b849b0cbe144458141339e3a32bc719852e82470b0c120913f0246063c0f741238482066c06a8123026620bc8168ca708561ff4316811b03e2065c00c82f309a2087c20383bb0add087e2a789210616284c51e41f786e60dc41e0824100da0b0c15e836500620b9410f8219043a325c5c6841720c601640f7809f0246063c08d854f032e0c2c7eb84bf1e2d036e161806d06be0dc41e0800f06ca036a044c0890782241a06dc4f901b6087c3fc40db89f2090420b8735018e418c10c805903de027c091811b0f2a134a044c241078213e4172821d0aaa067a007c241078213d4172821d0112019c0cf8219043e105c02c836506e2003c2aa81088113090427a82e504320f0410f841703de2e341b9805906ca0dc40078031192e418c39a821d02c6172c06d82c3031e18ac0fb854f1f463ca47548ec701123c422a7c8d501d20a7c4a3827d1d0907de0fb84bf061603a414f827d128d12fe4c9850d054b117454241f79d0a235478040db86ca074c1e0824109ea0b940fb821f0432087420b837100b2003c2e5816301b6153c69d84bf1a8a35346a490af054a1eaa25fc4bf215e35640448d568a9f35cc6cf8d410112354206dc241078213d4172821d033e0d9410f8219082e37ac1b88059013e003c0f781230b961ccc39781631b2a074c06d85f30a9d036e6b48d631a72351c06d8d548be71e1407a454f8062153c15045cb857a26b2008c59f002116ce2c98c5e8b63065c73645a5886626322bdc245018d0a762bd8baa833b147c2c687110ffe151c225819d1d710a2e14e828b10fd11e623c8d608b37186c4cd458987de23b22b9c1f503e203ec4d442f380320bca2b0c72304ea1a844f388c68aa31b841f345338dd63c32297ca831336006461d8a408a4b3aec615450f84fa143a291c755054d144671f86b9091a1ada287c03113e9140646982dd11d90f6e1ed838e836b13e40da9035119d13a600d8a4a89c739246af81671cf9136e62c871a89ab0d94149830c898b3dec46940f7852a03da261d01b1239026e14883188097026c00d804b0235126e7198b21163a271461e8a9c891345cc02f8bb705a506a60d488d2890309343aa87430b8217e20d4c8f7028e045405081a9118911be349874288d71434346445b8b8617921a1ce230685113e44284d6887b260408e8b0688732c0c08e897c886726fc08e892a885f1eec129441f8d16408a208ccc30f8e19c201cc00d00720c0472c43ff9256044c46943f79106167c059845507b23ed21f6c9cf11a6089c49543d18c2610ec0cb83d0847704f411d854a870f0e1c488844f027a15321eccfe70fde2cda1eac96f10fd0f461e88c9f13b90f4670c8ffc878f013c150402385d6008a1dfc2e5083106ce1b2834881b7036c0d943bb8dc62d6a1a4c3c106910ee6204807e8463169411881ee856b0ad441143b78faa232a1d4c5a10dcd0e8e2a387cf0a8a32940a142738c2209ca1c4c01d0be50a961d682a482b30f1c0ac43878a4614ba1bac72b208a2db400984f90eb61cbc55a43379c6e051a139c38b04e50576304815c86671cd428842a586660a920a6c43b185d04ee290814d02760cda1b7c3cb03e10d9e24b8a9886c71d4c461435986c61fac20a412f8eaa1ef2026c12f00990d2e3758614810b021457c43498482106a1a1c6f111c6152a19ec40f0802004c1b74337829a2e9a19aca6110fe1bd423385728223063c088432f86ca2332196c91110fe150c262432391ca238c650431381e2205a073c0e7064105366e8814c85eb0fac3ed42ef87b230ba176c4fd10e10b8e70285fa852f241424e88f6852b2b6458b849d16810a3e562849d160d054e4b98152851b283c20c42878cca186212fca0d14ae27f20a7c14f059904ee09d8ca51bf101ae0358ae4828305045a0425799ba) (ReplayFast.packedGroup 6 0x317463088e902b20eb2287c031177627da223c45d154d0e1e47486130e1e28dc37c851f0b1a2eec62e89a1129e1ffc2a386391c86111c0958909070e1a0c04c82910e5e139e613831e89a31c3c83083ad088615d482e88e9006233dc4fb44cb806227da25fc5210b7a132c4cb44bd91a6263408b89be896328544b38c5d14cd09c6138899a88a3044c4b843d5812223ea1e8c071206607c216dc3d10aea0b6c5f080af11bd0b6e1e8857505b623643848be10e32237a16dc79705b50f4667d907886bb1a2c2ce43579362290a16dd07d11bd0a5e14b891a858724142bf8aea858304a44fa40358ea219e43648b4505820b0c01a8c6884c7182c30a422d8f9a0d5a0e1c8f71c022312048c753012219ec0e1826304590a867b48f271d4a3b9c7d087591b6d09be37d82da84c71cac0df87390dc21d72116c3d104de070c048872b0cf630cc1ae82a11e9608b4131886a84df024413743d181221cac33d8c3300ba09ba1aec72b18d10c3e3f583e084df19ec84741c384de024433d81c3211e06fc2a8893c84e3143c53c426f83861cac33d8c3300ba16d4116c5510e71070e33d830f03861cac2da87390dfe01720e1c091061e19ec256822d10d612ac36489af04e209bc00e872b0bb220740718d670386221a116c72b04590c3e33d872b0e7219ec26b86df0e9a024433d90912119024633d83d507a211441ae8369061e0c8418d809110421b12187c3d10cf61cac1ae873907aa12c418784d689630da4370867b063a0f8404887e10d810d7639983d1097a024422883d509a2031c04c8097096219440e3872b06ba230434f87e30bc50d7625f83d1097a11441ea84d10e5624cc1ae81eb08ba01142e089350e121a1c3a144d187a2267a25fc3d1097a114404882e9133e031a258c5bd0dea3d3407843d187aa19ec39585b509560f4425884bf0e7112c63708369158e0f8c1f387ed012212c225fc36907a212b433d829109530c844c2809705d621fa1e8c3d5095a12ac2da867b004e006c1c6898b158e0f9c3f6835d01220c84443875300361cac63483d087ab12a481885b70a5a12f404b83d4897b19ec26b44b18cf60c74190888705d62662254c03100b9126e34483e6853b1a2c14e449387960c72240c5d716b911e608a8a3888730dcc1b0442b80e215ca210c6fb1e71105e17483f907c910462258f18880f012407d81e902850f76120809903e20f041b287811925092e04c824b0e4d0a86015801f05410f4625488ba875b33ec1d643bb84223c1a1d6c45d15e90e4e7968fdf0c7a3f1a19ccf2f0c6a3f22115c0d904550c2e7a185f480a301440f280fb097a139a07fc147028603fc2a243098b16051a171c5a109610aae5ee8bdb0e710a76300841084b7277c129424b8ed607ca119c30d1b3a324a08dc89b1e32046a10ec9d9146108361c986d3088218720c7c49d0605011617180311456061c4be8a7f18ba24641e0818f1566011412d82e904660a740c3820d12fa29fc0188a2b043a2cc462e891908263f0c12580c71c661c2c3a185c319962c7212dc233006228ac106804514fe42940f5423386ca0112106c20d043b061c4be8031145629fc62e891920762f4c581420d831e2acc14e8b4716922b7c598850b043a088c10685e907c60f942e086f505aa204c5c985bf163908760c38b4915be25f4598850b008a2d1c17c8a7f1152202c71980210e1621f412d86b91dda0fcc1fa8229213908360d18187006228ac4be8adf16922cc42858223041a298c77881dd0aea2c0c08582331752152458e843b13d22d1a0c3cb49053a01140c3835b10aa2cc40c78ab305d2324c56f83e5037e2c744098b46830f0a745a48031031e2acc0228021055606dc11a81871662211456f850b031e2acc14e81b707ca1294018818716620f8c37a8a7f1c663cbc7d383ad1d5a08745c38fdd0b862c72155cb4705560c2414e8b49031e2acc0228b31100a2c7443981bf0dea09645c385d7018d0c2614e8c0100890aae14e818f1566011424b8697168e2c7424e825315bd0a7653f870b07d60aaa0cdc2270539063e0cd8b490ea601143d6818e83371aac0cd418f831e2d24171c8670089063e0c78b3d160621bc5a3424f8c0a07c20c7c18f033726f453f418f879201143a9836d0cfa37840cd89f9049e063c598424f8dfa403c00989c10d5200220cdc04506da063c1b08b30831f29fc02283ef0e1637844ab8b1c808b29fc0228b31031e093c0cd8adf19822acc64587d31639066e127875303363a8c59e419b808a2cc4283844113ba066c5f8897c849f29fc0cd80451662063c5a4824f15be142c0188a2b13ba25f456f8083099210ec171424f831e066c4be8a7f049e2cf40188a2b07a20b8e62e87fb1231093e0c7819b12fa29fc0188a2b18ba1e1c48c418f831e066c21c8c5514fd01160188045167a168c53f8a2b06f6066c4be824f05c6044c81d891885c700c45158a7f06f6011459e85a3072d093e21c8396808b093c58e8755033625f44ee83090b26011456f8083061619e409782e3168e00847198843093a38d2185c24f163a0c2c55986fb1bdd0c2e0cd897d034e465453f4045849e2c7437d819b12fa29fc33f8def00890c260cd897d14fe00c45158c5d12310aae7198744849f1cac0188a2b0eaa066c4be8a7f18d238cc3858c5d090224620cdc19b031d))))) (q (q (q (ReplayFast.packedGroup 6 0xdc3978908806f1ffc8318abb0a3e1c442c68eb9084e04ac832802304761bf443f825d1476309c393835704020672011d0630a3e1bf40808023027a04ac0f481e5006e163438887ff0ade1e64213848710fe28ec39a84e6806f0d9401181e903ca00dc2098351092500de40c802303d20d9409f81e5025600dc04d831d063200ac3988735058a106414280ad0a86285a056c51f0dfa29242a24037804607a41b2813f03ca04ac1e584190e6a2fdc20f8291056e0b144648037036e0ba405680eb018d02b601181e917ee04ac14882c508ca3bdc011812b03d22fdc1488465058a042201bc38f05ee03040e882170be239140844023989e008c01480371bc21d4c1b68363082900de28f854b004610b4213844b101e007c0148031189e418c08086fd02ce02b46278023101e418c28f85470a96007c0c3842708962aec08081d3032e00dc12281e706ca0c642528f3e806f090c01b818311de3c4c6e18eab007a0a0a0c3c4a70442037c0fa40ad8a3e152c011842d084e112c407801f005200c42a385751576313c8318101030e02b43d890131d05061e83181010dfa059e3898dfd043241fc6b38a8b037e461404040ad83a6065c019c243195e0f646e18eab0066059c14188f7121a298c48e40238a3e152c55d8c4f20c602b41b2802308b224fc149868102023ccc22e808f03ce0f646098187037a2434235891c837b095c271402380460d9428f854b012625e402385a2815b0d9428f8b6301321a0c011841f10fe06f46498ec104a5008e28f86fd0e5a06ec011868316c602645f387611036107a011c1bb0e5a313c28f86fd015a024c073887f0d020a2c17580231ea60c6a056c365037602b41488320815b07d41118abb189e0d8c28f85470aea1a045b980ad07b217aa26bcb931239121e458883510a1107e8ee8320882b2ccc59f43f7947e14a21ddca7916562c5c15ccc8b1559097643f85e31e9905163a98f3481ff32fc16282d681cf338c2a540ad966a2b4459b841f1655023e03880e70441010e3f982da807304541cc402380460062008c2bf0072004415e87530836039420a834704222402008c03900860af415f803117c202b415880ff0a9a00443fe815d1cd6398c2438e6c802315345f0808f002210ac0ae40118a9a0042047c14507761054038808e828b03945d18235018e3d7c038822103e6006c6658b3281ff011c12e8071008600e415782bd057e02b41a880ff0572405c02389eb09ad02b601c8043057e0ae45f082af015a1ff407f81450e6a27c422e851107ed051607f845d0ffa2f8480b83f6815b0ae401c857108ba0af415f803100860abc056804117c2051407f815d08f239747358e51060215e20a2c039055e010c15f803117c21d540a28587978a2f1c39c457185720af415f8031008600e415780ad06a2039434285119aee261a056c0ad0a2203fc3fe80ad119a2f8405783f68a232f8482585ed1a320d4418c80ff01ca084441b815d1e0e39741768e6f0d5e0c96294829b98aa0a92056cbe11cda02b40a2c0ff02b902b67ca8be10ffa03fc44140578e260a6a01cc2bd0572129401c8071063100e622e851100ae00742528043057a0afc01882b917c200e40a28071032e02b42d841458ea619ec0a240398a22129402182bd057e00c415c8be1008200e40568571032d02b60568e211eb63cec60c88d3131a0c94089877a8ae3015c00e82bf04ba2dc201cc0390b0d144602b801d057a0afc5c1825d06a1015e15e82bf05722f8433782b3082a346433180b70eaa0884023862b0a22015a083c3ff131903fe2a6804716a1010e15e82bf20660d4415c905b08ba0afc15e80312066104c8ed80430ae2051c07f8089117e041c70d866e8ae30afc15e80312066106c3aa810b17c215c42e5d09b040915c681982bd057e00c420983eb08361d548ed810b17c215c44fa839506fa0064520457182162f8462a9067008617042e18571142a041c2938ecb0f45172622e85868b7f1fac1f145b58fe6152205fc2d5017d0dbe1b783188a9f153c65245a386322aa41664599806214a22cace9d1b5a05ac76f45738cba275a2a8c45d1335126e0df849a8a9f009c6a584e88a9333ec297c45d11d903fe07f854c8a5b170c3a443db8a6627321eac3d51c5908ae0fe822a82a306b40a84285820a0f6a02ec4f500b9085e37e82168403182478540f3840203ca139c28504e50e2601383888a53117451843358e260cd2066c613019914464978882842f1cac10b450f8a523312268cfc1087624c41cc44cb8a3e1d54627858b16aa3bfc2fb90410ad9111e1b28efb052635b21c3c3ef0f7d0b9e0b38eaa840b117467d8a1c82b30e1c0ac8cfb154e29640188feb13ed05660ac8aa5088e19a467d8aa682b309d41c38159040a2a841738aa714b241c2173c15904ea00c44fb8af90dca06b421d8679070e0eb43a58bb305ce15d467b88e8888f0e1c67d8aa714b21c721c3cad5154e0e1c7f78a36870f1174553857502b20e1c26588e9146e242439a8c5d17062f2c5c58911129d0e1e22e85c9154d05662238a9f006227dc2688159154a19941c38aa115aa420c1d644d1806227dc54f8a890a1e2a9c2688387a0ba0e1a268caa115aa19742ff83ac870f0e1c268450f95122a7c22086670dd90566223803113ee224c51b850f13421ab41b48233129e) (q (ReplayFast.packedGroup 6 0x23c0d480a300be02e400f84b31ca60bec72f408f8062045404784cd01e63bcc2624079806211e44698079011e133c2668307123600c444f84c4811f00c40a381150056167c4418e7480f300c40a381150352028c05b80b9003a007c17884b31cb500ae0188079013601fc05282970056234c0e1808f022a051c0d48479016e02e405180e3096a007472f8e5305e20bec72d408f8056234c04d80a5052e01fc46282ef11ed00ae04d80a5052e241447b807f118a01e4073808f122a00ac33e80cf123900ae37e87551d2a33240e78549034e0cec60b85ed096e00ac601408f8d02108452986eb07e22c9404740e780fe231401880ad85b6240c5e988e6814b01fc04d80310e5602b448e8035014a13146f08209022a051c22a80b317990296056891d006a2454018807f013623dc48d8723120604ec2e680a4815b1cac48d87550d16039c41a80ad1229039e771807f0136070c46988f7118a00c416d8b4f03c2240c0858521035e152a03fc09b00f21d5412480e701d612e445288d3037201fc29085cf134e00c416d88d3123606fc2a4837d07a60fac1df407f80620b6c48d807f034606fc537854881d7039c01a891d013601e448d829701d632540a0c987008903ae04d829701ce00d448e88f708761e2a073c0e7029a039c48d803105b603ac29085cf0ba205040d181bf0a9229bc469836b1ef221520a0cb0f01d7092404d88f7052e093c07382490346026c14b89050eaa16bc2e08b5481cf039c0858915013623dc481844501d634b448240e79236092404d88f703de068c0738023120603ac526890481d7173471340e7849207bc0d1891b122a00c416d88d314de212c297409b80f200c416d809b0e7a234c075891510c2039a075c07901361d5437d82a70cfe2f7c375890510221854481843b107a38fa04dc03105b603ac04d413381322d4a084c497087606c203cc03100f20b6a079c03107320b6a075c0310216313c08a40e79e8e152206fc6cf06f21b4c05dcec517de21f203cc27500f1010e2a48031008502c6085824a815b0d1485b409b98aa239a043cc13008901e65d888e680ef281c49d80831319005e03b839f0112013c0a3879f0fee37442a1844d002e1b8c39584b71c9e004a00bc39f028e18842a18077009e050c07d86fd1ba2042c11f82c50c461bf438987d9081a20e4814827507ee04cc00b8399040a161416d4077806a0b1403c862300ee021a03cc39f028e0224027879f00f2151203bc2b700ed021e1cf8e95028d01e61cf830880ef1b8c37582d709f602bc3278e330941000600080770e06000203bc0af0e32000203ac95d07a901560a386fd1ce500060008bf300a901ce396852280ab22d40008aa3114200d43ee88b8800301cc02a800116f62222000c03116f61d3c37c882b000220c4664884c80e7015444c887b17c216345bb83ac80ab33ec018883f010e22d40188055102a01d403c8019037e105c12c87dd117213c41d386e1182a2b1c27a80c680ab0154018883e80ab01d40398077104a2d3c43b81e100aa160a03bcf4510ee01e403b8de111722e4c45a40879062216202ac43b00f201cc03b8bd1114242ac226886880770fe4146401186e6058c0088b710cc60fec01d893f10ce1b0c00c82511e0e1d8c16882d3055e19244658962807700440b1803b138e2dc41b98c8f0c5a41b402a86e90756407400e8ef88077058c00889c71792198c1fd8b7106e61d4c43383610d86122401d814702ba39b47348359015e1a7427b82ed00aa399c2538c0914a23154503403b86e6219c4e38bc9006a313c0448773078e0b4a01bc6fd0b3e220c65b401180220dcc3a98163006e1b043518a22806f00441b987530d3e288c364401180aa31fc0b1806f0022404c5b8401182c601c4433803718fe0dcc3a98bc30596004401d80af0ae62b8432e81408077058c7ad8e211e76322471787c922ca3c0c22e89d7007602c44c684bb03a6044c2208e6d14d63dfa037c45d008900de13484da8067109c5214023810e00c40198713004601bc0f9809903de147c2a5823b0dfa10042078c131eba004c56d8a8b06220f92019c02300de07cc04c90630a3e151c11d854b030e15d40f78c4f006e074c4cb84dd046a021c200840f067a004c79a80e7194a065c21881610065021e197806f0a3e008c0f9809901ce10c483185470476152c0c3890680df147c037854520c6008c11d809b142e147c011823b025601bc43f8545015a05dc04340ad8a3e008c11d812b00de21fc2a280ad046a021e4228086815b147c011823b025601bc43f8545015a257c66584bf01320dac20f40ad8a3e008c11d812b00de21fc2a280bb0ad602b205dc51f004608ec095806f10fe151481580ad84a6021e5b487d480df021c0378144810f150c5d180ad0256147c011823b04ba00dc2c58b9107b202b42a190630046147c11d812b00ca021c0108e331fbe065c3408e90810f1c4c2518467010d019612c841700c902b6037854300460964831851f0476026c09f812b0dfa04242ad8ee910fe28ec1368f3e813740cc11080df03e101be01190630a3e026c2c5854301361cac371872d07a202b40378013174613b2056c3cd06761cac0e9845f0aba155482285a9069a1cfc07987a50846055c231409b8e561b8c75c80bb002642248ed87730ada0dd43f08cd2806f) (ReplayFast.packedGroup 6 0x2f0418082bf031a0aac0a781fe810f11740578015006e1be437e87370dfe03940c982c520660884038801d008e0c840c684bd20b2021a0c6c737006e0c8437d87330df20aac5dc8bc1179a003430b830113ad035e00a86fd0dfe06340a340d1802a1bec37e8fd2815f005437d86fd196632f4241847719563f4c6564015802a014e01b9006802b005401b82cd0df61bf402980af16d62dd445d842716de11dc5be40af80a62dd42418b7c80a7014c0578cd70342340a057c053015e339423f8d02815f1bec37e8015006e28143ca40538fa2070c00ac053006e02bc64d81d1002a0bec2528c84802b00dc02980af1a06078415b873709de0052057c05303b602bc25281af006e328c62b82fb191902be02984a503b600dc06880d700a61cdc18d80151946315c6469005034e2f8c68a879d19f1005637d86f9015e00520f0c1db006e0b4a0edc2b704c2014c01b8733075d034606882b716c903460298b7d015e1be437d803716c22dd43598b430dfe1cdc5ac84ef0295014e0ed805303c207943248d031a2a034462b82b719790346358832b0df61bf42428cdf08aa3b5425d80d117590796029900483c3014c5be41db80a600dc6514053806e014c5b084911935014e0ed80530d5e1acc683864908fe3392029c05303b5074662882b71965014e37d86fd034211fc2488ce519ae1e5432484551daa014c68384bb174a074462841db8df61bf45ba86b3034211dc5b58b6f08aa3b543ca864909762d340298b8116b2074619580d0810f00dc0438b99171e0bec5ca40bd817a2c1a0e1c037059906c63d98aac8343122c2418b7480db1bec37e87371a062df42368cdf08aa13a44178047089d00de01b81a103621b7436c81c305ca06c41b986dd17da208a01bc37103621b7436c86f9057a0b1c3298cbd00da1dcc0d4803700e22d4a036c6fb0dfa01b43ca8cb3090632aa0d4c7330df21bf439b86ff028e06a20e7c2d51375070e23486528373315413841b183720dcc0d886f9004238cc68a41b9a0fa06c61b981af8df61be40cb41a982ba161a0d3d00516fa340c3db848519bd068615d8b65197a1244659419d82260e620c5c70910f9060e1be839514de1fcc08581a304ea37a40229017130e19fc24c416798263bec0ed804482c326040158c5d1505055e3f98ab682a71144102414da11624ea0a2caad04fa27ea09dc2e71b8503be09d839281cf03bc073400f801e0d2209dc3390c6618c4792407d83fa0ca4115870d00f9042622582628207299c5d88a1481e714cc21040eb8cfe2c2a000c0010ec9039e000835481c700045fc40bf80021b6a03ec00100f902b6000909c815311541ec80b31ef902960df825909aa10dc3408efb111a0a4c17580930626185204dc3c10055023e15c8b2a810f021c17f830118ed021e61f82fd188501e6081818080bf15747c04043983e16642fb8b090086045c2c9802a808700c42948c551509009601a802500fe00d4059804300be15fc5628b0710c6330a02fc57f15f900960128afd15b21e0c58b40438afe0a3c161403993061a2c4c0402b8056243402f891d0086130c47b891b03161ae401c84970e762a645c990b70ce210ec17e89150bfa26ac46940399236017c48e803900f22d7c2e081a080f300ac486805f123a010c47b891b1026241202fc04311ee00ac486891b127e2454300805f120a0a5c57386771ffe0b543668b7912ae068c1f583cf07ca14ba02fc93f122a00e401882db0a42378440088d2808700e448d80430ea6330402f8915131e0114301869307b61404339405f80620b6c01c8043198215241be867b0ea6246c300805f20063adc4f788d304ea0db4186405f923600c416d8039008633042a4837d118a2fec46987f31bc20db413a8905017e07aa021c91b00620b6c0c58043122a017c1828cc3216e0424469405f8152010e48e802b123600c416d804309aa234c00c854906fa0f4c2c488e68087246c015890d007200c416d815302160e6447f827519fa011201cc031007202b446240398086246c01580190a02152401882db0072125c48190f9034630ac48285a700be088c4418ac080bf00c416d802b1236010c00c85490a02243487c8039092e068c61589050b4e220c2f340438072125c018804309aa0a5c25c88a51df60b5403c852f037e0ee434b4043808600e424b8252808700ac021891d122a0be401c84971206246c01882db11ee130c14b844500be01e45ec852e80f300e424b80310a4a0b6a02fc60103a6125c16a866d0936152416f861d099209fc3bd86b8808724541b68039092e240c48d856111ee026418687b9129900e602182d50072246c02f891d0ea61eb4047405f80860b5401c891b152e22440438914808700e4481802b008609d4463805f122a0d940f5831911ee130c03d812080bf3bec01c404380723bec01c891506ca246c481803105b61c8c47b83991926045201cc02b123600c416d88d300be010c28082ff0071010e48d80310056240c0218079098a19dc3688603008a261c4418e0e80f300c416d80790b69010e01882db005609d401c82750085023e54b891480bf234c48d805f04ea023c2808306811f09d403cc03105b600ac01cc0190071017e015891b00be006428084d700620b6c48d88d3005600642808bd1127e245202fc8d3006204540a3847900f2))) (q (ReplayFast.packedGroup 6 0x174029820b011e0256053802a811f29e402e8095011e00744bb8aad041603a475e864a812b0174029c0530775017602e80310129017602e802b0062289407b80a7814e25da07bc031144a017401580f714f221241bd8c1b15f903de00c8b2b0062289402e802b01ee007202ec5b3003a2cac02e81d9041a2bf208ac5ab0c761d0a07bcc4703c103a60188209144902560298977144a025401580a7822619d204ac05312ee2894104816313da289404a8ba880cb19ec3a9811480a706a40298b2b014e0064556405380ca00c4029406580620194074824117ce042c07b40e9955a28940fd87b280cb1a0c04c819b165606fc29d884501d2090448a4053944a2b640d8852700a62ab40df8b870e9a01942e340538482066c59581e916860d941e0841306a20fac8c88053034601ec1b385bc8363149c0158a2500462bf408b8217036107a63a981e8842f06fc5c3874d082e09644ef88fc84073af40fa41fb922a045c0f0c02315f906a601887550352087c66c41a9944a245453c8755049221244038afc833729e45a0819b03c22d0c60083eb0f7d066e556819b14f200c4512837b00da0be43aa82490bba074c5a181c30cfa353c1b681e907d627e414a870b193230c406c83b3076207ec193822d045d066e5a0838714f1029e53c870b07de17741e49195077641bc3a340258e5a06e40f080a70ffa162c2c9802481ef06c451240e98bba06ec0748099003a02bc0df841704b22114063840909561a5a074cafd033610bc4bb405d8b1e29e4385872d0a3e076402e87fb0c861f3c2a7838b035201142378b4080bb03dc0188a250d220174303897680bb1d4c1c88a790e160fec1f580e915fa1d1c2e08bcf0782080c0ec835900ba2d7a074ca790e160fac29887471ff2076407480910166222a106c515168241a42d581a314f21c2c586874307d619ac3bf8c41144907a633e81e8841700c4512420995fa047433a41ff8d06053a0feca8307de2ada099c133165902c66bd89db0eae35aa028c7f30f6609d4058400b801601420f9c00b066907c6005877683d3002c5ef41e78016154a0f2c00b16310786005882683b7002c3ec41d180161afa0e1c00b0411018600580608377002c77e41b98016213a0d7c00b1bdd06a600588c0834f002c68441a1801621020cbc00b047d064e0058cce831b002c6394185801610320a7c00b201d0526005826c8267002c18b41318016082a08dc00b04cd045600587388223002c37b410383720e62073c58b1f29035e3aa8457171a092433040d187821302043c023075901b600582490eaa1a0c03381331fee02644228a3522da24e4601401d803a1c44654801c80a707c41eb831c803b11740438053003a2c5c591866500da2b242208cc31641014e0368ac9003a2c5c220827500a619f41b4832100f6132428386c90ea22c42029c031142a01b4564801d162e2714016c27d0419007600e88d11642059c591401d80a600c450a89c5003a2a7449f8b2303062c8200ec93f1646007459087bf14cd0076029801907d63d7c5c68a67003a1bcc1c2838b142a00b45758849013500b63aa89390c52114c22588e0803b002c02983eb00321d547af8b8d10aa1cb4807806d005a007418a81f501a223cc09f85fb02920e22068c00b00a62154036872d201e0c540fa83e303762e34018885c80db034454e8a6700da2c8c0298b2101ae0dfc4e240d786da08cc35040d180a601b4591893f162e21840188369061a09d4081406d80a601b458b84d50cfe252c068844901ae178c5c1850e81af2c844e28a9d006228541be8c8714cd0346590868b00a601b458b894b09aa271406885fd0de6182c306850f18762a72068c06d01ea2c5a043c82901a101b6332805300da021a068c031142902be11a8e1280db0a7459040678016236a029c05300ce33ec0368b170cca02bc590868b20462b24341869a815f014c67d806700da2c5c3328087806228543b489c480db33ec03380871592014c03689c500622854533889b023602bc54e837b190e2c82057c01b0e5a178c2918b1108d614ac1378044810f019c67d806d138a259c0188a1500a6021c5888a6718ba00ac2858bf1087626e4575851f0b1e413a043ccfb00ce259c029806d138a00c4258802b207626e4575406d99f6019c01884b100560f0419740679bee014e67d805308ba2c8a029c45d00ce014c67d8b1710ce33ec712406799f6117449f8b2280a700c467d845d142900de222861c802b0a74430400b815e021c00a86dd0db2002c06882bf0c9d002e04380370e661cdc362800b0df61be416c819719da11d4681400b810e00dc39987370d82002c043801500ce1bec37c8053030a01c42ae82d9032e33b465e82c500d9014e04380150df61b7436c86f901ad002e04380150df61b7436c86f90016014c06bcd0d032e193c15f8cb68017002c04382d9006e1cdc39986c1002a1bec37c86fd0dfe065c68a8bfd1946340c676832b09ca11b466f84e9094e044461b82ab02ca039a005c5551fea021c00a86dd0db21ccc37c86fd0a0a0344233864f08d2002c2cf85f905620afc12381a881a3034404380370e661cdc36286fb0df21bf40cb8be31a2a328c6818cdf09a61ac40984087815e0f04043845d015e005401b86fb0e661be437e87370dfe0b14038842b0642045406b84791772) (q (ReplayFast.packedGroup 6 0x12c05040cb8196219c29440cb8d56029c12f8053000242dc24b860104c6064c385896d1eee17040ca80cb0175098e000825f003a014c34590b7093a075434186650d3509865de898884bf219c294825d82ce000212ac001032a0dfc0c9425387d625040c9424f98aa077a125cc5503a9091e0b083ef019d09161be837b01c5090e62a8550847f075413e81d88477330c00042338ed2014a118c45d1fd101b622e806c80d3117403440bd88ba02f2029c45d00a5009622e802482071174081414588ba05120a6c45d0299060e22e818282cf11740b3415388ba054a03bc45d00ed010e22e8042820f117408340a988ba02a2117c45d058100ae22e802a845b11742e5422b88ba09c2114c45d0979089622e8478843f11742d2412988ba04a210ec45d0b35085e22e821c841f1174390420d88ba0fb20a5c45d0295082e22e83fe84131174219420788ba2762101c45d07b101ae22e806a8167117405941fd88ba083a0fdc45d1b9d07e622e8e3283d3117441d41e188ba2b120efc45d14a1076622e89b283ab117450341c388ba2b920d9c45d15a106c622e895a835311744b8419d88ba260a0cdc45d1255065622e89fa832711744fa416b88ba28420b0c45d14b9055e22e89be828311744f1413388ba273a091c45d166d046622e8a70821b117454640f788ba2692078c45d1571038e22e8a40819f117454940cd88ba215a057c45d12a5029622e898c8137117449d409188ba2522022c45d12c900be22e8b0880031174022801d00022adc0178981202a2a0a017c45d008a0074099805d166a000407b8ab680031174022801d0266000402e8b3501222b8c416802e812311740998001008a007402e8b35085e00be0118b0680031174018859d130204cc0488c5d0056000429e8b3480031174018859d13020244022813318ba00ac00081a30e1600742e189570e860fac34383e3071600bc21e81d50bce15d46a586a115c633cc5a5400180621674048837b00020e52017c0310b3a3154048400188ba2604018859d0266044c015853d08ba00c42ce8981008a04cc089810d0232024400e82f911662cd465880010e16077c4ab8b790bd20fd41f9802e800311741bd870b003a22cc59a8cb1044a08a44ab874307e62ec42d68b790a3613ac00080e304aa0ed2048c45d1505020645e9066808b048c22e808102c2117405280811302026c0298141008a2c1c0488ae3015e424c2ce40af870a37b2048c45d008a2c1c04d805302821cac09981ff01222cd40748b4a808b11740a0872b026637845a580af15c607fc59a846b008a09cc32140af88ba3cf42ce81331bc2058c04d805320762a0c59a837b015e11745a5850b0136014c2d0813305f207e4220846b019e2efc63e8425065615f424a40af872e042c5d3843b0199029622e80af026602946f082750136014c0fc87170c3d02be22e8081130200c42ce8275033a00aa052c08104ea048c22e8b07113a2602040c141026606fc20b82590102024c0578481018d02060a081330102126c3a682eb01e1020622e8133028206fc20b81e90bbe3a042e08259169613d44ef85bf108a13cc67780810089026e0a08133014a055c22e8981026600c41b2888d05263bec609859d150617b42528c5d01360b220abc45d026600c42ce8d7108ba135408589910879050622e815702d600c40a0859c82d7117455b816b006204cc028859c82d7117409981e91696055c02e8b35160e2adc571850b02d60904018859d040601ec26481210876319c029416b88ba055c5838ab70056318c091415788ba2adc3e98a8282671174018859d13c205ac029827d0266055a0b5c45d02662adc018859d02d600d45a58a8303fa1c2c1be83b113463ddc15180450d0e1824411416b88ba04cc55b8a8303fa11743858747232a17048238cb0828310f43d98ab6826700c422e8133166a05044c08a830b3a05ac015884918aa1184583416b88ba2a0c385875520c60d2406880391b79053e22e8861086a014a0a0c45d02662cd4541859d08ba050462e802b207600e466c414188ba1c2c3a283eb18ba03440154133824611742ee8019130204cc583845d1b6504ce22e8a8306f61c2c2ee80191302278428f813318b600ac2c7814116962bbc085839704fa014c5eb8ae319b615120a0c45d0ea6248c660869100a62b8c1f5827d032a1d1c085864b196104ce22e837b0bba00644c083c118b600aa07bcc8b150503a62bb828681631174541868b150900e622e803106e6029c1b280b10072014c13e80bd08860332058c45d13c61a2c4f0403988ba0dcc05e80391c66182401884d1014d00e622e83731c661a1c3048031014e0d941b8810b023a045c01c802b04820ad480b89870cfe0e92053c35d0a51025643a801c811f148400e407d81b201f2046c5b7003901fe281801c80db16744c6820513f6270c49d8a0700ee14a4859850b099209d421d8de9028101a65428a831026294202ec0f300463d0402e824906ca215411883c30eaa00c4036845d08aa10ac03f80b3079a070c0a7813306660dbc04680930622023c74c80c70b2a1ff471383471c6615542ab84df0c5e3824034825f101a081c379816b0b76064c058408f806209242158455078602cc029807f0ba6010c33288b680bb1d540d9405380a606a44bb820b0412082c04a903b00a7) (ReplayFast.packedGroup 6 0x2394653828d011e33341cd838e81df1fec3d780c10a3e15142ae81ef185e2b5413781e700de183415981970cfe19e4010820301dd065e07c8e288237147c3898943032e046c1ce838e83ef36e42d38dc083df1cc41a541e380021a4c6e241d18266372c10241cf840638720d2c1a500dd073605283c904a90726057811d019d06860cd815717a6154200dc029003606843af828b00fd06fe2bb845a834b00040fc81a48377200429441b98c0e00aa0dbc51f10a5069e05a8237036e329a0c7c6650a39053e39a8015029d051e039809e8213111446b40f38aee05aa058c1af013f005400c4087818e277c1088f9b003901a611a857a80b3111439d401580ba00540df80b0802b219c000801500d2048c15281c3093a027c02986010e1630b40794015802a0162034c01500b2027c02980010d1601a445581b280d300042e1881312da077a00ac1a3002a01a40d98087000101a600a836510ce048c04f80531926073c0004015813e014c0d188670062032c000860100d2008c0848665002904262e19069005d01a600085c300d21c2c1bd896d01e71b5c28a8023005d021e52680868163105c12c82670162007204cc0310195016604c81bb108a105c12c80590812096c4ca40d1a05e0a1a058c26d04e2031a04fc0b105260d9404f40b185260d9420140a3838606cc52381de813f1a04190809306360bac3968adb06460424196408f84060ad47c44083814627c404f407383ee00e2020c49d000100e6007875517e60104021808f00e6004c004803907d61064111808303c500e60048bf3011e01cc021802b001e31741ca83990d9e08ac01a80b10e8900265f980310086004c047800900821d540798e0500721062009cbf3011e0024020803100261d540d383eb0832088c126401397e6010c068800f002503ce047804300122fcc018875500ee2d5c112408398aa154404181de811f0024713407397e6023a021c03117e6032c0078867004b31541ca8113054a1b4c1bc86cf01760002004cbf3006200240658bf3001203444338042801300240398bf3001e090c01a8dcb00a500265f98073006a014c004803103aa02940008269093a03cc0128c49032903ce0ea828f00ee131a039c03117e601cc0c9870b0b82029c3a1407397e601cc020800901a2170404881df0aa2020c007875512ea0fac8db81e280e700240208bf310aa0fac00080d1054a077c0c78268801310e45f98041028e00c40c9800f0012004e1cc8395045601cc122400983fe03cc004801300a60004058876e828f00c45f985c101a2029c4b0400983fe3ac40044043801e17041ca86cf01621d0a020c755008208f42ea85f88083010c007875505ca010471385f910e2102c018858b08d2051c7348e6508ee39b20a4c2550149044e1228394811f00c4007809b18aa0242021cbf3011e010a068c00f18a9023e03783730062003c031c65f0649010e5f98373008600840fc87551f32102c403404386e62fcc0fc802100de018c021806f06e6003c62a8cef0549010e2e08373069e00c45f9800f0d6e010c0a38e7880c70dcc1a78bf30062018c294400f97e6003a01cc3eb034d003e0188461001e057466c80d107d608bc38580390e89022e134812e801f1d5412485f9021609240f787550432003c2e983be8083174c172400f8eaa003c018808b021609240f7805d16a61184879810117e600ac0478041037a044c08b81e10a1200ba089c5290a120752047cbf30eaa003c015803100ba11841148523029e014c12a827d022e1fcc067408b8eaa042c5a98249011e0dcc20d88550ffa044c04587e10ed9044e0858b5300ba09240f7808f06e6215408981b9013e421c2ba803503a21644029411384321a52047c249184501860ea811303610156300861d198619940a540079aee001c3988d652109001e003808f00a9001e6bb80e500e21e6404781f50896114c2a0800700c2052452f408f9aee039405a80b708a629146b2873507fa106202ac45300620aac22980551aee02e41c080e5016a01c42268001011e073463281b1033a12742848f88811f00ac6bb80e5016a01c4226808f0222151c0e48c6500fe06c40ce85590a1239a474781651da50ad67c785a71d7d0aae55d89090e5e0152153c71f00a9066614481988417029410585c8852f303400042958b82023209ac06f0cba014a073cf91026a366c24780e6826b3e442cb802b1aee03942c58f950bea04d423a85631f0d07660ea876903b10a3e0ea80350882014a126c12f0eaa2d5c015809b02d605742bf853918160774289828e834f032c14a8297054e01ec0d387550bf2093401588710aea026c05387450d9a1c0419f84cb02d5069e43887550bf219ec44384a7055610141c181a6855721c43aa85f9110e129c17081b8854f1d5414a85f9049a21c404d81e30b16057214ec0a715d10a5e3aa8b5700ee07540b5843f0eaa1ef4112815d028e32447028e46852b088c61181930e16029c3a2429184ce0232147c1a300390a362d084b48517168425b41cd8b42073200ec5b900390a1e2de801c850712ac00e41c5838a007213fc4af003909ce256801c84e3175c00e426d8bb20072134c5cd0039071e0e3801c837f06fc00e42678a4e0072131c72b0039059e223816684bf1c4c6eb4011806200420f9cc2b0bb5028625181f28097)))) (q (q (ReplayFast.packedGroup 6 0x2c2ba800c80432b54001803f00a5005e7898ad50006014c00b83a90042163c013803f8852006c2208fb8804f0a2c00b40219f8e3f5c06a847d085211640238dc2802f00c47e880171e262b540018053004208fc433903b01460002010cad50081005e00b8f1315aa010400dcad5005600c40018053047e008c0308dd11ced005e7898ad50006014c69780050aea163c0158f910062002c006cfb9088206cc11f80231e1e06c2005cdf3194a116473b80471b8604ec0b881811dd500160db8003800a2bbc56a8005189e2e8449f82030a3e000c00d8071058a0b1c15f888d0a9635dc072800b001a39547308e571c920c043c681d30419002e28f80050036152c56a893f1742313c0058575006200ac21d8453089635dc05c84b3030e054c01581fb00c231ec00b8294803700144198005189e2e8449f8ad5040600c401585750036095c01085eb045900860108ad5000600146278ba1127e080c015801b037a155420582570aea108c018802700de250c0cc8c13007e408424c8453020a028201fc5eb02a5008656a8003000a313c5d0893f040600ac00d81bd0816108c0188021004e01bc3898609128609dc609815b0f2637f415b82b1042613f43f282f100d2036c0834027800a313c5d0893f15aa080c015801b0276095c2ba865f0bd6048a00dc00315aa00146278ba1127e080c2af85590aba006c010cd331cee11fc738401b820201fc211802b00363f6c7648dc31f8e169c3cd84731fa23bac7dc82e3081e40e441a8498803701fc00d847108fe36946a8844b051607da00dc4231b623f14761848b02e2169c7d58ee11f7e060403c801a80072b540158005189e2e8449f82031f2239a40018c831b2a05d423f805f1f19000e56a8005189e000c0728d771ab61532001c07115aa00ac0028c4f174224fc10180031cd23e44769816502e63a3c7c681010ab2157475f81ed00fe3e3c7c081fb02a601842d384710e75005e020873a801720cc002c93f15aa002c0158005009e005c33f844d004206ac2f980f500de2fac01380f90dd600fc3d082c5030a0adc0ed8293026203ac45b82a1009611b4239811f03c500fe00b844d0356001402785f3025a2b54037800b004200ac32f82a5033a317429440218a6a005e56a80050216008400b813f025600fc61780491d220d0c39880190236018c037404995aa00fc61782031f222b5401f8c2f0406147c2a28017025604fc0108005058a0e247dc80ff1b860064239838f1f8e0d0c2ad8110807f005c09584110009005e56a800b0056001428f86370092112c2a180170c4600fc0368139091a32e4137820e80db03e43e28336809300140108bb7001618dc56a804f021630bc0188089028603ec662806c807f005c07382031f210086149800480171fec22581271e320016002803f0016150c042400b835a001656a800519fa01bc0009051092e0a02003cc5d0339001656a804900560f0456a804900561fec22581370b1e00c4003803f0216317c0108581001640cc2f685e3000a05da005c03f15aa0124015858f0042160423d84f90a3e1fec22586e913ca317c0cf82390016112c2e381f280432b54024802b0b1e2b5462f820315aa147c65a80208093058c01c8ad50a3e080c09e8cb500920086137802080932b5401f813d00ea150c018800702c602246e8810b0a3e0de437486f301fa0e3c07688e5009201dc0e7413d95aa080c0b18031000e042c0a68543130e04f40af815103f20de4379865911ca012471c8077872a01da036c88d022601b20afcad5029a150c0008163130e07bc1018031000e0224085815103f23c540af84071c72223403b820b05fe06420afccc507c61a040ed414d8062001c0b180891ba2147c3e7814301fa03ec09e872d10720f9c0ed83f91c2104f656a8031000e080c085822d0b0a3c3c0a64075840604e2003c12b027a001c2a18a1a804307e4453400795aa24fc40c812b027a01d401188f104061e14831802b007e147c2a2844b10fe04e4003815f15aa0abc03781f90042078c756816f1fb1057e166835f155e1e242c0847b1d0206d2003c221057e02dc00382f30dd21e2209cce8f1f1a05bc0b68d9520663b4a03ac0231032006201fc03f02f601d401190630f5e069c00c4075807e05f409b80f90f0a00fc0be87fb0896057c09b81790272163c0bd872d01f22b5428f81890bc603b413785650ace072c03a84b309ee07e418582031f92371423e8fd883132b54000803f02fa04e40bd872d0216147c0c4838b10b609bc2b2806f00fe21e40cbc24f03a906263fd844b09b105f607c810123b61ebc3bf80c10112050c22983e90de623941bb417b81f219fc408878500923b320bbc203039e053475f81d71da503be609808f85aa069201fc03f089a114c0bd8177011e421c675408f82fa00fc226845301de05ec1d0808f02f20b3c56a844d08a6023c831895102be05e407c8785089621fc15782ad018e07e401084a103e215942b3807f051613fa047c17701f204043d78143016a023a0bdc17702f61f7c3d780b50062023c3fa417d81f225ec01f40ef807e1134229844b01f21e1407787af02f2062443f826b059d03be37486ef02ee147c05a80c3043608540af82a7011f008c653403f82ee03e456a851f185e15143fd817d0ab21ebc03f80b5018603bc3798811007e) (q (ReplayFast.packedGroup 6 0xb2c3c882a302aa064a006c09103360dfc0574007805e001c0918017054a1c2c00685c30a2a02041bc81150001003600b8005054a009c011800b04ea00c40068528802f1664078802f003203c4013801700a2166200bc01700a603c4018852902961fca00bc02701e2135401885290cfe1fcc13a901700de00940004007800e03c401880170a51009e0e1802f0002009c0298723005200c40a54029806200bc013805300d614a41a0804300560f0405440278002009c0778efa804b050474582dd0049009e0a082a506fe009600280f08047053c058401d9f52099c0d185c10039008600280ce803f058464583ac803709d43f981c9073100666ff819c802f003c3d9401381c602bc5e980ce801b085c759400b8016071405a80c30b7e1bd41b283fb07ca000416a838b0de607040608287092e021c20c8735064202ac4728a9700a5002e00580b706b60ba40f580150632027400f83f9063634643a080c5061e0024006400b800e00c4005801306ca003600b838b0dea00540108735001a0064142801a80431bd418d83df0031006e54d82510831006614385c70039004e1b2801f00161bd400a8019001a031c04e827f00260c62006c86711d6000437986e90dea005400680530036261418c80e108320324143849709e60a04326806e80371bd416a83df01a1006600586f50d06005c139828707be0d9418d401780ce1a0c1c686f50bc612a404b836b063e0a0c009c3df050d003637988e507160e3437a8efb111a0f7c0558286801700c4005801510ce000c10b801a8017032c000800d0402014c300868b002a22b416a80bb07c21c2c1f580030252002c0b0400d8002219c17c806f001a014c32f868100021a2c35b834f011e0c6a006c06f0c061a2c332818b0c82313413286b70c7e016c193835301ba13843e580ad22660fd42f7400b8e8a1b346c6400780860016002807300310016003800b000a19ec0d74005800e002c0028391001e065c01a80030342014c001827d001a1b4c1bd803702c10036029827d001e0e5a005c007000a1cb4001800d0026248c029800b002e00b40ab4017888a042413e820917aa04ca005c3910016092a009c18d000d003604881610232003403281de801b154468f8223044e0cc40154007800e0a940018005040e3152004c3c10071001e00480070001002600480008017078408e81b080130014001800f04620e440ae822f0d1625b42e182670b821c2c1e080090e8a01bc1f587130a1a1ae41a784131a32088c046801d0bd6125c2ba90b70ad2014c23381c71e0900263018c950552125c2898cef0b82170c046400781be0e54002c031000a001c343810e800f000c00282530ea6026c1b98663078210640ae80090076088c70681dc800b0014001816b0136001c10281930e16002c2bb80290bc9002e113802b044614a42f080a70e8a1ae41f58646800f000c2948005044605ac007800b1816001c2ba8d1c801709a40978038800b14a4002824d0b82001e4bf8000800b0814294886d01e6000e00189550019000e56a8003000a147c029800b0cca00c400b4005800a002c56a800300a6199415280310a52163c0158023000d003656a80050b1e00ac2c5800300a6002c33280130062070c220802100460032010c02100a5004e56a80050b1e162c2ba800300a6002c28f8867002600940198031052e09f411f80270a0e0812019c031041500960158013028e00c40128551014a0ef410e813306f61c2c2838395083a17aa012c053028e00040128c0d06fe0512012c8010325004e02984410c2e077c0188bb103a9001628f8b8915aa0004012801315aa000c029800b0cca00cc0a0804100220dcc002802a80832b54012800300a6002c3328955028100ce0188ad50006014c005866500663d244aa852880672b540018053004a00c402a80330062000c28f8373074600160018ad5001604d4002825f0062009400987fb15de0edc0bc82d28067000c56a800b026a418c02b8004804b0f1456a80310196000c00580530cca0092009c00315aa002c02986651066042c018801301960096433829a80272b5401880030016147c00985450876014c33289550043052c14b401783760502009c00315aa002c65d8134801b2b5400180530016199443381fd033a080c012400b95aa000c0058275002d002e0108ad50066008c01880cb001a002c009802b008207ec14d40418a1a054c62a811880672b54005800d004200cc01fc1410a1a04ca019c00300622b54005800d004208cc014c2050a1a14a2010d03b00710036018875306e631bc56a800310ce014c006844103b1002e005801380061fec21d8ad5001b08ec029400b801600c456a80030026003400b802910ce0082014cad50006014c013c02b041609f4102809b004b1614787402195aa000c0298001198610ec810810b0036082c081829d0295006e01280ca802f014c6268000801b2b5400580310006008c28f8f1316c6051c0068fa5028e014c8438221084600040328a2d02950036115821d07de0512005c0031e26005c005858f15de1fec7eb80331f8e11f40698dc280172b5400180530a3e00ac0188039001600a400d8021088202347dc87f11d5600347eb83a30b0a05a401181d0801b3aac6f98e77027605942538eea80172b540158f91007200c40018053000a) (ReplayFast.packedGroup 4 0xbe4332817f002202cc22a82030d760f04120827b19863b6c06c877d05ea104a00cc25d000d002603980190002002400d815706fe0582004c0010032001c3558009030600fa00dc0190002006c099837f0231006e004809f0722006c304801918c600ac2bb85e50b82217c085802305320a240128625087638fc13180951e320e3c0f2402584820f0439a867f010607d2011c2410782405c4c3867f06a207d402683148037001c346806e8033001c04f81d3019e03dc0ac80cd0aee14342f585e5037e17042e28267011a125c000868b06062e4c35c807d05f627ca00bc1590a160432004c0090023001c0c780528013051c008800901ad0046029827d000e055c0748132800f001c43380170022027c00c801b02ae033c3f9827d127e014a00dc0190046001c00881170371004601880110036008e018800710ce00140a4800710ce0014089401b8782057200bc0090023008c00b801100360062011c00710ce0012008c007002206e200cc00710ce00140188195000e219c0e64017800e0044015893f0032005c7fc8053088600c40038867128e0a7c13e82968033001c43380050c0e00c4029816b02ae01140678bfb0001005e0038011005624fc029844310ce181c01883730a7e087c0928537007a09f413c86cd0daa145c28c81e9017e))) (q (ReplayFast.packedGroup 3 0x4a007c043001e090c00680210722001c008800f001a00e4002808b048a038c28a8d2d072e310421d8275028a17f44dc86150cfe0432008c009001a0014057400d86fa00341ca8009001e08c2006c5dd07920034123801f02c200748c8400d801200446ff83c9001a0002008c01900a6001c355850d01d2199405e86b48013001c004805d002a00440ac80cf003613544468017012615dc22d85e504ce1704046809504c1006e00480150022033c02e8159000e014c00d810d002e15dc2f285c100b2170c24b82908037002400a8011019e0d94186827507ba27cc01540118012014400480070d56017400c805306ca) (q (ReplayFast.packedGroup 2 0x140a4400781320006008800d001203dc0078007019e00041b2816700a6004c4dd827505aa0c640f5807b021a005c0904009801e002400583ad03522f4c08c400b802a0014003800101be414c00540158b860004003868b0a5a29b424f8a8680230be40028010802700340678009113a02ba008c00d0012) (ReplayFast.packedGroup 0 0x19f6000c0188001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40109 : (runProg 6 (evenMask 217) (s40109,get4 s40109 0) p40109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h96 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40109 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3947,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),Z5367,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1638 96),Z6232,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2512 57),Z6931,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z265,(R Z4634 u117 117),Z265,Z265⟩,⟨(R Z885 u20 20),(R (R Z5503 u91 91) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1829 36),Z6468,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2816 126),Z7203,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4865,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1088,Z5780,Z1088,Z1088⟩,⟨(R u36 Z2031 36),(R Z6680 u104 104),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3018,(R Z7527 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z578,(R Z5052 u117 117),Z578,Z578⟩,⟨(R u57 Z1253 57),Z6026,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2258,(R Z6824 u104 104),Z2258,Z2258⟩,⟨Z3385,(R (R Z7749 u28 28) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4243,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z754,(R Z5404 u117 117),Z754,Z754⟩,⟨(R u1 Z1672 1),Z6292,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R (R Z6999 u28 28) u116 116),Z2596,Z2596⟩⟩,⟨⟨(R Z297 u69 69),Z4687,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z915,Z5567,Z915,Z915⟩,⟨Z1888,Z6524,Z1888,Z1888⟩,⟨(R (R Z2872 u117 117) u127 127),Z7274,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z461,Z4926,Z461,Z461⟩,⟨(R Z1128 u94 94),(R Z5833 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6721 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u116 116),(R Z7607 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z598,Z5228,Z598,Z598⟩,⟨(R Z1336 u94 94),Z6076,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,Z6856,Z2295,Z2295⟩,⟨Z3446,(R Z7780 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4313 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z796 96),(R Z5429 u91 91),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u36 Z1724 36),Z6356,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2635 u179 179),(R Z7051 u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4747 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1007 84),(R Z5713 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1937,(R Z6568 u28 28),Z1937,Z1937⟩,⟨(R Z2926 u116 116),Z7370,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z486,(R Z4959 u91 91),Z486,Z486⟩,⟨(R u71 Z1167 71),(R Z5858 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z6759 u104 104),Z2171,Z2171⟩,⟨(R u63 Z3231 63),(R Z7665 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z637,Z5285,Z637,Z637⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6126,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2401,(R Z6875 u104 104),Z2401,Z2401⟩,⟨Z3521,(R Z7821 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4538 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z840 65),(R Z5483 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1771 36),(R Z6412 u28 28),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2674 36),(R Z7123 u104 104),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4799 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1044,(R Z5747 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6628,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R Z7469 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5017 u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1215 84),Z5986,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2232 107),(R Z6791 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3322,Z7705,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5308 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u94 94),Z6172,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2463,Z6893,Z2463,Z2463⟩,⟨Z3649,(R Z7849 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4030,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z723 7),Z5375,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1642 96),Z6248,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u121 Z2535 121),Z6965,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z4643,Z270,Z270⟩,⟨(R u84 Z894 84),Z5535,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1833 36),Z6480,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2826,(R Z7222 u104 104),Z2826,Z2826⟩⟩,⟨⟨Z436,(R Z4885 u117 117),Z436,Z436⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5786,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2042 36),(R Z6688 u104 104),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7541 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z584,Z5202,Z584,Z584⟩,⟨(R u121 Z1271 121),Z6036,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2262 36),(R Z6834 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3413,(R (R Z7754 u28 28) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4274,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z773,Z5409,Z773,Z773⟩,⟨(R u65 Z1692 65),Z6308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z7016,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4701,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z942 u20 20),(R Z5573 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,(R Z6536 u28 28),Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7283 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z472,(R Z4933 u117 117),Z472,Z472⟩,⟨(R u7 Z1137 7),Z5840,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6726 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3123 u116 116),(R Z7623 u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z615,Z5261,Z615,Z615⟩,⟨(R Z1340 u94 94),Z6088,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2313,Z6860,Z2313,Z2313⟩,⟨Z3470,(R Z7792 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4363 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z800 96),(R Z5458 u91 91),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1744,Z6368,Z1744,Z1744⟩,⟨Z2658,(R Z7077 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z334,Z4774,Z334,Z334⟩,⟨(R u84 Z1017 84),Z5730,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6584 u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7390 u104 104) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z490,(R Z4964 u91 91),Z490,Z490⟩,⟨(R u71 Z1174 71),Z5866,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z6766,Z2186,Z2186⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7673 u104 104),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z646 u69 69),Z5293,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1447,Z6134,Z1447,Z1447⟩,⟨(R u63 Z2415 63),(R Z6879 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3546,(R Z7826 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4547,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u65 Z849 65),(R Z5488 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z6428,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u36 Z2683 36),(R (R Z7132 u28 28) u104 104),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z368 71),Z4819,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1051,(R Z5764 u117 117),Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6640,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7480 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z550,Z5036,Z550,Z550⟩,⟨(R u84 Z1221 84),Z5996,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2236 107),Z6797,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3351,(R Z7716 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z683,(R Z5319 u91 91),Z683,Z683⟩,⟨Z1499,Z6188,Z1499,Z1499⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6897,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4103,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z739 71),Z5380,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1652 96),Z6264,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 Z2548 121),Z6975,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z4655,Z289,Z289⟩,⟨(R u84 Z902 84),Z5545,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1837 36),Z6492,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2833 63),(R Z7253 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z450,(R Z4890 u117 117),Z450,Z450⟩,⟨Z1112,Z5821,Z1112,Z1112⟩,⟨Z2054,(R Z6704 u116 116),Z2054,Z2054⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7557 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z588,(R Z5212 u91 91),Z588,Z588⟩,⟨Z1288,Z6048,Z1288,Z1288⟩,⟨(R u107 Z2274 107),(R Z6841 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3424,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4291,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z783 u32 32),Z5415,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1700 65),Z6328,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z7024,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z317 7),(R Z4711 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z950 84),Z5578,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1919 u69 69),(R Z6548 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2888,(R Z7297 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z478,Z4942,Z478,Z478⟩,⟨(R u7 Z1145 7),Z5845,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6741,Z2136,Z2136⟩,⟨(R u126 Z3197 126),(R Z7628 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z623,Z5265,Z623,Z623⟩,⟨(R (R Z1363 u28 28) u155 155),Z6100,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6864 u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3491,(R Z7801 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4405 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z806,(R Z5462 u91 91),Z806,Z806⟩,⟨Z1757,(R Z6382 u104 104),Z1757,Z1757⟩,⟨(R Z2662 u116 116),(R Z7085 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4781,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5736,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1969,Z6600,Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z7446 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,(R Z4975 u117 117),Z499,Z499⟩,⟨Z1198,Z5960,Z1198,Z1198⟩,⟨(R u107 Z2217 107),(R Z6774 u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3304 126),(R Z7683 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z651 u69 69),Z5298,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1464,Z6144,Z1464,Z1464⟩,⟨Z2431,Z6885,Z2431,Z2431⟩,⟨Z3609,(R (R Z7835 u104 104) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4571,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z856 65),(R Z5492 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1821 36),(R Z6442 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7153 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z392 1),Z4854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5770 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1997 7),Z6652,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z557,Z5040,Z557,Z557⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6004,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u107 Z2240 107),Z6811,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3357,Z7729,Z3357,Z3357⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5323 u91 91) u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u63 Z1569 63),Z6204,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2499,Z6903,Z2499,Z2499⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4215,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z746 71),(R Z5399 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6276 u104 104),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6987 u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z293,Z4667,Z293,Z293⟩,⟨(R u84 Z906 84),(R Z5562 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1874,Z6512,Z1874,Z1874⟩,⟨(R u63 Z2840 63),(R Z7267 u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z457,Z4896,Z457,Z457⟩,⟨(R Z1123 u94 94),(R Z5828 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),Z6713,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7592 u28 28) u104 104),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z593,(R (R Z5218 u91 91) u117 117),Z593,Z593⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6058,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2281,(R Z6845 u28 28),Z2281,Z2281⟩,⟨Z3430,(R (R Z7768 u28 28) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4303,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z790 96),(R Z5425 u91 91),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1706,(R Z6344 u116 116),Z1706,Z1706⟩,⟨Z2630,(R Z7030 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z322 71),Z4723,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z999 84),Z5584,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6556 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7336,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z482,(R Z4948 u117 117),Z482,Z482⟩,⟨(R u71 Z1158 71),(R Z5853 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6750,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7647 u28 28) u104 104),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z629,Z5272,Z629,Z629⟩,⟨(R u96 Z1432 96),Z6114,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2344 u110 110),(R Z6869 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3503,(R (R Z7810 u104 104) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z5469 u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),(R Z6396 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2667,Z7107,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z342 7),Z4794,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1027,Z5741,Z1027,Z1027⟩,⟨(R Z1975 u110 110),(R Z6612 u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2949 121),Z7461,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z5008 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5974,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u107 Z2222 107),Z6784,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3318,(R Z7693 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z657,(R Z5303 u117 117),Z657,Z657⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6160,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2440 107),Z6889,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3642,(R Z7845 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4622,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z871,(R Z5497 u91 91),Z871,Z871⟩,⟨(R u36 Z1825 36),Z6452,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2809 126),(R Z7172 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1076,(R Z5775 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z6666 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7510 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,(R Z5047 u117 117),Z574,Z574⟩,⟨Z1235,Z6016,Z1235,Z1235⟩,⟨Z2254,Z6818,Z2254,Z2254⟩,⟨Z3376,(R (R Z7739 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R Z5336 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1581 96),Z6220,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6920,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),Z5368,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1639 96),Z6236,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u57 Z2518 57),(R Z6936 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z267,Z4638,Z267,Z267⟩,⟨(R Z887 u20 20),(R (R Z5504 u91 91) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1830 36),Z6472,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2818 126),Z7204,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5781,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2035 36),(R (R Z6682 u104 104) u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7529 u28 28) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z579,Z5054,Z579,Z579⟩,⟨(R u57 Z1254 57),Z6028,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u36 Z2259 36),(R Z6829 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3386,(R Z7750 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,Z5405,Z758,Z758⟩,⟨(R u1 Z1677 1),Z6296,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2605,(R Z7000 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R Z298 u69 69),(R Z4695 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z917,(R Z5568 u117 117),Z917,Z917⟩,⟨Z1893,(R Z6526 u116 116),Z1893,Z1893⟩,⟨(R (R Z2873 u117 117) u127 127),Z7275,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z467,Z4927,Z467,Z467⟩,⟨Z1129,Z5835,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u116 116),Z7609,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z599,(R Z5231 u117 117),Z599,Z599⟩,⟨(R Z1337 u94 94),Z6080,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2306,Z6857,Z2306,Z2306⟩,⟨Z3447,(R Z7787 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4351 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z797,(R Z5454 u91 91),Z797,Z797⟩,⟨(R u36 Z1726 36),Z6358,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2652,(R Z7058 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z331 71),Z4748,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1008 84),Z5714,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6572,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7378 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z487,(R Z4960 u91 91),Z487,Z487⟩,⟨(R u71 Z1169 71),Z5860,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z6762 u116 116),Z2177,Z2177⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7667,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z638,(R Z5288 u117 117),Z638,Z638⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6128,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u63 Z2404 63),(R (R Z6876 u104 104) u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3522,(R Z7823 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),(R (R Z5484 u91 91) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z6416,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2677,(R Z7129 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z363 71),(R Z4808 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1046,(R Z5748 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6632,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z7470,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z546,Z5018,Z546,Z546⟩,⟨(R u96 Z1217 96),Z5988,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2233 107),Z6793,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3323,(R Z7707 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5310,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u94 94),Z6176,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2472,Z6894,Z2472,Z2472⟩,⟨Z3651,(R Z7851 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4031,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z725 7),Z5376,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1649 96),Z6252,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2541 121),(R Z6966 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z284,Z4650,Z284,Z284⟩,⟨Z897,(R Z5538 u117 117),Z897,Z897⟩,⟨(R u36 Z1834 36),Z6484,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2827 63),Z7227,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z440,Z4886,Z440,Z440⟩,⟨Z1103,Z5818,Z1103,Z1103⟩,⟨Z2044,Z6692,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7547 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z585,(R Z5204 u117 117),Z585,Z585⟩,⟨(R u121 Z1279 121),Z6040,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2269 107),Z6835,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3415,(R (R Z7757 u28 28) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4283,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z779 u32 32),Z5410,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1694 65),(R Z6312 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z7017 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z310 7),Z4702,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z943,Z5574,Z943,Z943⟩,⟨Z1899,(R Z6538 u28 28),Z1899,Z1899⟩,⟨Z2878,(R (R Z7285 u104 104) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z473,Z4935,Z473,Z473⟩,⟨(R u7 Z1139 7),Z5841,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6727,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7624 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z618,Z5262,Z618,Z618⟩,⟨Z1352,Z6092,Z1352,Z1352⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6861 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3471,(R Z7798 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z801 96),(R Z5459 u91 91),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1746,Z6372,Z1746,Z1746⟩,⟨Z2659,(R Z7080 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),Z4777,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5733,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1956,Z6588,Z1956,Z1956⟩,⟨(R u57 Z2939 57),(R Z7393 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z491,Z4968,Z491,Z491⟩,⟨(R u71 Z1175 71),(R Z5869 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u110 110),(R Z6769 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3301 126),Z7675,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z647 u69 69),(R Z5294 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1458,Z6136,Z1458,Z1458⟩,⟨(R Z2423 u43 43),(R Z6881 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3547,Z7827,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4562,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z851 65),(R Z5489 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),(R Z6432 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2731,(R Z7133 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R Z386 u104 104),(R Z4822 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1054,Z5766,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6644,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z551,Z5037,Z551,Z551⟩,⟨(R u96 Z1222 96),Z5998,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 Z2237 107),Z6798,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3352,(R Z7723 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z5320 u91 91),Z689,Z689⟩,⟨Z1553,Z6192,Z1553,Z1553⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6898,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z740 71),Z5390,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6268,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2560,Z6976,Z2560,Z2560⟩⟩,⟨⟨Z290,Z4662,Z290,Z290⟩,⟨(R u84 Z903 84),Z5549,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1838 36),(R Z6496 u28 28),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2836 63),(R (R Z7255 u28 28) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z452,Z4891,Z452,Z452⟩,⟨Z1114,Z5823,Z1114,Z1114⟩,⟨Z2083,Z6708,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7559 u104 104) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z589,(R Z5215 u91 91),Z589,Z589⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6052,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2275 107),(R Z6842 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3425,(R (R Z7762 u28 28) u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4295,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z785,(R Z5420 u91 91),Z785,Z785⟩,⟨(R u65 Z1701 65),(R Z6332 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,(R Z7025 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),(R Z4713 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z969 u91 91),Z5579,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6550 u28 28) u104 104),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2897,Z7308,Z2897,Z2897⟩⟩,⟨⟨Z479,Z4945,Z479,Z479⟩,⟨(R u7 Z1146 7),(R Z5847 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,(R Z6743 u104 104),Z2145,Z2145⟩,⟨(R u126 Z3200 126),(R Z7633 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z625,Z5266,Z625,Z625⟩,⟨(R (R Z1364 u28 28) u155 155),Z6104,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2334,Z6865,Z2334,Z2334⟩,⟨Z3498,(R Z7806 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4406 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z811,(R Z5466 u91 91),Z811,Z811⟩,⟨Z1758,(R Z6384 u104 104),Z1758,Z1758⟩,⟨(R Z2663 u116 116),Z7089,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4782,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5738,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6602,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2946 57),(R (R Z7448 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z514,Z4977,Z514,Z514⟩,⟨(R (R Z1203 u20 20) u32 32),Z5964,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u107 Z2219 107),Z6775,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7689 u28 28),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z652,(R Z5299 u117 117),Z652,Z652⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6148,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2432 107),Z6886,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3610,(R Z7836 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4578,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z859,(R Z5494 u91 91),Z859,Z859⟩,⟨(R u36 Z1822 36),(R Z6444 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7156 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4855 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5771,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2016 71),(R Z6656 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7502 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z559,Z5042,Z559,Z559⟩,⟨(R u96 (R u84 Z1226 84) 96),Z6008,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u107 Z2241 107),(R Z6813 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3372,(R Z7733 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5324 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 Z1571 63),Z6208,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6905,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4221,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),Z5400,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6280,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6990 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z294 u69 69),Z4675,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z908,Z5563,Z908,Z908⟩,⟨Z1876,(R Z6514 u104 104),Z1876,Z1876⟩,⟨Z2848,(R Z7270 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z458,(R Z4899 u117 117),Z458,Z458⟩,⟨(R Z1124 u94 94),Z5829,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2100 57),Z6717,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7593 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z595,(R Z5220 u91 91),Z595,Z595⟩,⟨Z1317,Z6060,Z1317,Z1317⟩,⟨Z2284,(R (R Z6846 u28 28) u116 116),Z2284,Z2284⟩,⟨Z3441,Z7769,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4305,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z791,(R Z5426 u91 91),Z791,Z791⟩,⟨Z1712,Z6348,Z1712,Z1712⟩,⟨Z2631,(R Z7032 u116 116),Z2631,Z2631⟩⟩,⟨⟨(R u71 Z327 71),Z4740,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1001 84),Z5710,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,(R Z6560 u28 28),Z1924,Z1924⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7337,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z483,Z4950,Z483,Z483⟩,⟨(R u71 Z1161 71),Z5854,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6754 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨(R u63 Z3228 63),(R (R Z7650 u28 28) u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z631,(R Z5273 u117 117),Z631,Z631⟩,⟨(R u84 Z1434 84),Z6118,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2345 u110 110),Z6870,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3505,(R Z7813 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4522,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z825 1),(R Z5470 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u100 100),Z6400,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,Z7112,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z343 7),(R Z4795 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1030,(R Z5743 u117 117),Z1030,Z1030⟩,⟨(R (R Z1976 u104 104) u110 110),Z6616,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2950 121),(R Z7463 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z519 u43 43),Z5010,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1210 96),Z5976,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u107 Z2223 107),Z6785,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3319,(R (R Z7695 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z663,Z5304,Z663,Z663⟩,⟨Z1485,(R Z6162 u116 116),Z1485,Z1485⟩,⟨(R Z2451 u127 127),Z6890,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3644,(R (R Z7846 u104 104) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z247,Z4623,Z247,Z247⟩,⟨Z873,(R (R Z5499 u91 91) u117 117),Z873,Z873⟩,⟨(R u36 Z1826 36),(R Z6456 u28 28),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u126 Z2812 126),Z7175,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1077,Z5776,Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z6668 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7520 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z575,Z5048,Z575,Z575⟩,⟨(R u57 Z1239 57),Z6020,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2255,Z6821,Z2255,Z2255⟩,⟨Z3378,(R Z7741 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),Z5338,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1582 96),Z6224,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6922 u28 28),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4022,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),(R Z5369 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1640 96),Z6240,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2524 57),(R Z6957 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z268,Z4641,Z268,Z268⟩,⟨(R u84 Z891 84),(R Z5506 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1831 36),(R Z6474 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2821 u117 117),(R Z7205 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5783 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2036 36),(R (R Z6684 u104 104) u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3020 57),(R Z7530 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z581,Z5197,Z581,Z581⟩,⟨(R u121 Z1268 121),Z6030,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2260 36),Z6831,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3388,(R Z7751 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z762,Z5406,Z762,Z762⟩,⟨(R u1 Z1678 1),Z6300,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2607 u116 116),Z7003,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4698,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z938 u20 20),Z5569,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,(R Z6528 u116 116),Z1894,Z1894⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7276 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z469,Z4930,Z469,Z469⟩,⟨(R u7 Z1132 7),Z5838,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6724,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3120,(R Z7613 u104 104),Z3120,Z3120⟩⟩,⟨⟨Z606,Z5233,Z606,Z606⟩,⟨Z1338,(R Z6082 u104 104),Z1338,Z1338⟩,⟨Z2308,(R Z6858 u104 104),Z2308,Z2308⟩,⟨Z3449,(R (R Z7789 u104 104) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4355 u91 91) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z798 96),(R Z5456 u91 91),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1729,Z6360,Z1729,Z1729⟩,⟨Z2655,(R Z7072 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z332 71),Z4749,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1010 84),Z5715,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6576,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2928 u104 104),(R Z7381 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z488,(R Z4961 u91 91),Z488,Z488⟩,⟨(R u71 Z1171 71),(R Z5863 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u110 110),Z6764,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7668 u104 104),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z641,Z5290,Z641,Z641⟩,⟨(R u96 Z1439 96),(R Z6130 u28 28),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 Z2409 63),(R Z6877 u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3524,(R Z7824 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4542,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),(R Z5485 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1802 107),Z6420,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u36 Z2678 36),(R Z7130 u28 28),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4809 u91 91) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1047,Z5750,Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R Z6634 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7471,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z547,Z5019,Z547,Z547⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5990 u28 28),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u107 Z2234 107),Z6794,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3324,Z7708,Z3324,Z3324⟩⟩,⟨⟨Z679,(R Z5316 u91 91),Z679,Z679⟩,⟨(R Z1497 u94 94),Z6180,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6895,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3663,(R Z7852 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4038,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z733 71),(R Z5378 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1650 96),(R Z6256 u28 28),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 Z2542 121),(R Z6972 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z287,Z4651,Z287,Z287⟩,⟨Z899,Z5540,Z899,Z899⟩,⟨(R u36 Z1835 36),(R Z6486 u116 116),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u63 Z2830 63),(R Z7249 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z446,Z4887,Z446,Z446⟩,⟨Z1105,(R Z5819 u117 117),Z1105,Z1105⟩,⟨(R u36 Z2047 36),(R Z6694 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3033 57),Z7549,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z586,Z5206,Z586,Z586⟩,⟨(R u121 Z1280 121),Z6044,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2271 107),(R Z6837 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3417,(R (R Z7759 u28 28) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4289,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z780,(R Z5412 u117 117),Z780,Z780⟩,⟨(R u65 Z1695 65),Z6316,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),(R Z7020 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z313 7),Z4703,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z944 84),Z5575,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1902,(R Z6542 u28 28),Z1902,Z1902⟩,⟨Z2884,(R Z7286 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z476,(R Z4937 u91 91),Z476,Z476⟩,⟨(R u7 Z1141 7),(R Z5843 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z6729 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7625 u104 104) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z620,Z5263,Z620,Z620⟩,⟨Z1358,(R Z6094 u116 116),Z1358,Z1358⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6862,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3472,Z7799,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4391,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z803 96),(R (R Z5460 u91 91) u117 117),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1755,Z6376,Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z7083,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4779,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5734 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1957,Z6592,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7399,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z492,Z4971,Z492,Z492⟩,⟨Z1177,Z5954,Z1177,Z1177⟩,⟨(R Z2188 u110 110),Z6770,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3302 126),(R Z7679 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z649 u69 69),Z5295,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1459,Z6138,Z1459,Z1459⟩,⟨(R u107 Z2428 107),(R Z6883 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3548,(R Z7828 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4563,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z853 65),(R (R Z5490 u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1819 36),Z6436,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2735,(R (R Z7135 u28 28) u116 116),Z2735,Z2735⟩⟩,⟨⟨Z387,Z4824,Z387,Z387⟩,⟨Z1060,Z5768,Z1060,Z1060⟩,⟨(R u7 Z1995 7),(R Z6646 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z7482 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z553,(R Z5038 u117 117),Z553,Z553⟩,⟨(R u96 Z1223 96),Z6000,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u107 Z2238 107),(R Z6804 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3353,(R (R Z7725 u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z699 u94 94),(R Z5321 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1564,(R Z6196 u28 28),Z1564,Z1564⟩,⟨Z2486,(R Z6899 u116 116),Z2486,Z2486⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4115,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),Z5395,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6270,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2564,(R Z6977 u104 104),Z2564,Z2564⟩⟩,⟨⟨Z291,Z4665,Z291,Z291⟩,⟨(R u84 Z904 84),Z5559,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u36 Z1841 36) u164 164),Z6500,(R (R u36 Z1841 36) u164 164),(R (R u36 Z1841 36) u164 164)⟩,⟨Z2837,Z7265,Z2837,Z2837⟩⟩,⟨⟨Z453,Z4892,Z453,Z453⟩,⟨Z1118,(R Z5824 u117 117),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z6710 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z7560 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z590,(R Z5216 u91 91),Z590,Z590⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6054,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2278 107),(R (R Z6843 u28 28) u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3427,(R (R Z7764 u28 28) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4298 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z787 96),(R Z5423 u91 91),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1703 65),Z6340,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z7026,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),(R Z4715 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z997 84),(R Z5581 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z6552 u28 28) u104 104),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7322 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z480,Z4946,Z480,Z480⟩,⟨(R u7 Z1148 7),(R Z5848 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6744,Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z7636,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z626,Z5270,Z626,Z626⟩,⟨(R (R Z1365 u28 28) u155 155),Z6108,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2336,Z6866,Z2336,Z2336⟩,⟨Z3500,(R Z7808 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,(R Z4407 u117 117),Z88,Z88⟩,⟨(R u1 Z814 1),(R Z5467 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u100 100),Z6392,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2664 u116 116),(R Z7090 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4792,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1023,(R Z5739 u117 117),Z1023,Z1023⟩,⟨(R (R Z1972 u104 104) u110 110),Z6604,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2947 57),(R Z7450 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z515 u43 43),Z5006,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1205 u20 20),Z5968,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2220 107),Z6779,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7691 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z653,Z5300,Z653,Z653⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6152 u104 104),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2434 107),Z6887,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3611,(R Z7838 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4582,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,(R (R Z5495 u91 91) u117 117),Z864,Z864⟩,⟨(R u36 Z1823 36),Z6448,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7159,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z404 1),Z4856,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5772,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),Z6660,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7507 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z561,(R Z5043 u117 117),Z561,Z561⟩,⟨(R u84 Z1227 84),(R Z6010 u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2242,Z6815,Z2242,Z2242⟩,⟨Z3373,(R (R Z7736 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5325 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u63 Z1572 63),Z6212,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6906,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4237 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),Z5401,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z6284,Z1659,Z1659⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6996 u28 28) u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4679 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z909,Z5564,Z909,Z909⟩,⟨Z1879,(R Z6516 u104 104),Z1879,Z1879⟩,⟨Z2857,Z7271,Z2857,Z2857⟩⟩,⟨⟨Z459,Z4901,Z459,Z459⟩,⟨(R Z1126 u94 94),Z5830,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2102 57),Z6719,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7595 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z596,Z5224,Z596,Z596⟩,⟨Z1322,(R Z6064 u28 28),Z1322,Z1322⟩,⟨Z2287,Z6849,Z2287,Z2287⟩,⟨Z3443,Z7776,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4306,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z794 96),(R (R Z5427 u91 91) u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1717,Z6352,Z1717,Z1717⟩,⟨Z2632,Z7040,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z4745,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1002 84),Z5711,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R (R Z6562 u28 28) u116 116),Z1925,Z1925⟩,⟨Z2908,(R Z7338 u104 104),Z2908,Z2908⟩⟩,⟨⟨Z484,(R Z4955 u91 91),Z484,Z484⟩,⟨(R u71 Z1163 71),Z5855,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6756,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3229 63),(R Z7651 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z632,Z5274,Z632,Z632⟩,⟨(R u84 Z1435 84),Z6120,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2346 u110 110),(R Z6872 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3517,(R Z7817 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4526,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z828 1),(R Z5471 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1764 u100 100),Z6404,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u36 Z2669 36),(R Z7118 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z344 7),Z4796,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1032,Z5744,Z1032,Z1032⟩,⟨Z1977,Z6620,Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R Z7466 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z523 107),Z5015,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1212,Z5980,Z1212,Z1212⟩,⟨(R u107 Z2224 107),Z6786,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3320,(R Z7696 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5305,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1487,(R Z6164 u116 116),Z1487,Z1487⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,⟨Z3645,(R Z7847 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z259,Z4631,Z259,Z259⟩,⟨Z882,(R Z5500 u91 91),Z882,Z882⟩,⟨(R u36 Z1827 36),Z6460,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2813 126),(R Z7197 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4863,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1079,Z5777,Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z6672,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7522 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z576,Z5049,Z576,Z576⟩,⟨(R u57 Z1242 57),(R Z6022 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2256 36),Z6822,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3382,(R (R Z7743 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z5363,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6226 u116 116),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4026,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z5371,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1641 96),Z6244,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 Z2525 57),Z6963,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z269,Z4642,Z269,Z269⟩,⟨(R u84 Z892 84),Z5534,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1832 36),(R Z6476 u104 104),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2825,Z7219,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4883,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5784 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2041 36),(R Z6686 u104 104),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3022 57),Z7539,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z583,Z5198,Z583,Z583⟩,⟨(R u121 Z1270 121),Z6032,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z6832,Z2261,Z2261⟩,⟨Z3412,(R (R Z7752 u28 28) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4271,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z771,(R Z5408 u117 117),Z771,Z771⟩,⟨(R u65 Z1689 65),Z6304,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),Z7010,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4699,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z940 u20 20),Z5570,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1895,Z6532,Z1895,Z1895⟩,⟨(R Z2876 u127 127),(R Z7278 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z470,Z4931,Z470,Z470⟩,⟨(R u7 Z1135 7),(R Z5839 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6725,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3121 u116 116),(R Z7616 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z609,Z5258,Z609,Z609⟩,⟨(R Z1339 u94 94),(R Z6084 u104 104),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2310,Z6859,Z2310,Z2310⟩,⟨Z3469,(R Z7790 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4361 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z799,(R Z5457 u91 91),Z799,Z799⟩,⟨Z1743,(R Z6364 u28 28),Z1743,Z1743⟩,⟨Z2657,Z7074,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4773,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1013 84),(R Z5728 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6580,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7388 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z489,(R (R Z4962 u91 91) u117 117),Z489,Z489⟩,⟨(R u71 Z1172 71),(R Z5864 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u110 110),Z6765,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7671 u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z644,Z5292,Z644,Z644⟩,⟨(R u84 Z1440 84),(R Z6132 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 Z2411 63),Z6878,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3545,(R (R Z7825 u104 104) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z4543,Z141,Z141⟩,⟨(R u65 Z847 65),(R Z5486 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),Z6424,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u36 Z2680 36),(R Z7131 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4811 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1049,Z5761,Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z6636 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z7472 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z548,Z5034,Z548,Z548⟩,⟨(R u84 Z1220 84),(R Z5992 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2235 107),Z6795,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3326,(R Z7713 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z680,(R Z5317 u91 91),Z680,Z680⟩,⟨(R Z1498 u94 94),Z6184,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6896 u104 104),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4042,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z736 71),Z5379,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1651 96),Z6260,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 Z2547 121),Z6974,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z4654,Z288,Z288⟩,⟨(R u84 Z901 84),Z5544,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1836 36),(R Z6488 u116 116),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2831,(R (R Z7252 u28 28) u104 104),Z2831,Z2831⟩⟩,⟨⟨Z447,Z4889,Z447,Z447⟩,⟨Z1108,Z5820,Z1108,Z1108⟩,⟨(R u36 Z2048 36),Z6700,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z3046 121),(R Z7550 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z587,(R Z5211 u91 91),Z587,Z587⟩,⟨(R Z1282 u91 91),Z6046,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2272 107),(R Z6840 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3422,(R (R Z7760 u28 28) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z4290,Z35,Z35⟩,⟨(R Z782 u32 32),(R Z5413 u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1698 65),Z6324,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z7022 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),(R Z4709 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z947 84),(R Z5577 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1908,(R Z6544 u28 28),Z1908,Z1908⟩,⟨Z2885,(R Z7290 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z477,Z4941,Z477,Z477⟩,⟨(R u7 Z1143 7),Z5844,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z6738 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),(R Z7626 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z621,(R Z5264 u117 117),Z621,Z621⟩,⟨Z1359,(R Z6096 u116 116),Z1359,Z1359⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6863,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3488,Z7800,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4403,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z804 96),(R Z5461 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1756,Z6380,Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z7084,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4780 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5735,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1960,(R Z6596 u116 116),Z1960,Z1960⟩,⟨(R u57 Z2941 57),Z7428,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4972,Z493,Z493⟩,⟨Z1182,Z5956,Z1182,Z1182⟩,⟨(R u107 Z2216 107),Z6772,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R (R Z7680 u104 104) u116 116),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R Z650 u69 69),Z5296,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1461,Z6142,Z1461,Z1461⟩,⟨Z2429,Z6884,Z2429,Z2429⟩,⟨Z3550,(R Z7832 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4567,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z854 65),(R Z5491 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1820 36),Z6440,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2738,(R Z7136 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z389 1),Z4852,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1070 u69 69),Z5769,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1996 7),(R Z6648 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z7484 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z555,Z5039,Z555,Z555⟩,⟨Z1224,Z6002,Z1224,Z1224⟩,⟨(R u107 Z2239 107),Z6810,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3355,(R Z7728 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5322 u91 91),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u63 Z1566 63),Z6200,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2487,Z6900,Z2487,Z2487⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4210,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z745 71),Z5397,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6272,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2576,(R Z6980 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z292,Z4666,Z292,Z292⟩,⟨(R u84 Z905 84),Z5561,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z6508,Z1871,Z1871⟩,⟨(R u63 Z2839 63),Z7266,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z456,Z4895,Z456,Z456⟩,⟨Z1121,Z5826,Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R Z6712 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7562 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z591,(R Z5217 u91 91),Z591,Z591⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6056,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2280,(R Z6844 u28 28),Z2280,Z2280⟩,⟨Z3428,(R Z7765 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4299 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z788,(R Z5424 u91 91),Z788,Z788⟩,⟨(R u65 Z1704 65),(R Z6342 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,(R (R Z7029 u104 104) u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z321 71),Z4722,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z998 84),(R Z5582 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6554 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7335,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z481,Z4947,Z481,Z481⟩,⟨(R u7 Z1149 7),Z5850,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6746 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3204 126),(R Z7641 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z628,Z5271,Z628,Z628⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6112,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2342 u110 110),(R Z6867 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3501,(R Z7809 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4413,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),(R Z5468 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),(R Z6394 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,(R Z7102 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z341 7),Z4793,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1025,Z5740,Z1025,Z1025⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6610 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7451 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R Z517 u43 43),Z5007,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1206 u32 32),Z5972,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u107 Z2221 107),Z6780,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3317,(R (R Z7692 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z654,Z5301,Z654,Z654⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6158,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2438 107),Z6888,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3613,(R (R Z7844 u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4583,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z869,(R Z5496 u91 91),Z869,Z869⟩,⟨(R u36 Z1824 36),Z6450,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7165 u104 104) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z405 1),Z4857,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5774,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),Z6664,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z7509,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z573,Z5045,Z573,Z573⟩,⟨(R u96 Z1228 96),(R Z6012 u104 104),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u36 Z2253 36),(R Z6816 u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3375,(R Z7737 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z705,Z5333,Z705,Z705⟩,⟨(R Z1574 u32 32),(R Z6216 u104 104),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2503 u110 110),Z6919,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4239 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),Z5403,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z6288 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6997 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z296 u69 69),Z4683,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z910,Z5566,Z910,Z910⟩,⟨Z1885,Z6520,Z1885,Z1885⟩,⟨Z2858,(R Z7273 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z460,Z4921,Z460,Z460⟩,⟨(R Z1127 u94 94),(R Z5832 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6720,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3116,Z7605,Z3116,Z3116⟩⟩,⟨⟨Z597,Z5227,Z597,Z597⟩,⟨Z1328,Z6068,Z1328,Z1328⟩,⟨(R Z2294 u100 100),(R Z6851 u104 104),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3445,(R Z7777 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4307,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z795,(R Z5428 u91 91),Z795,Z795⟩,⟨(R u36 Z1723 36),Z6354,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2634 u179 179),(R Z7048 u104 104),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z329 71),Z4746,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1004 84),Z5712,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,(R (R Z6564 u28 28) u116 116),Z1928,Z1928⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7357 u28 28) u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z485,(R Z4956 u91 91),Z485,Z485⟩,⟨(R u71 Z1165 71),(R Z5857 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6757,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3230 63),Z7661,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z635,Z5275,Z635,Z635⟩,⟨Z1436,Z6124,Z1436,Z1436⟩,⟨Z2347,(R Z6874 u104 104),Z2347,Z2347⟩,⟨Z3519,(R Z7818 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4531,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z830 1),(R Z5481 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,Z6408,Z1765,Z1765⟩,⟨(R u36 Z2672 36),Z7122,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z361 71),Z4797,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1038,Z5745,Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R Z6622 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7467,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 Z526 107),Z5016,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5984,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u107 Z2225 107),(R Z6788 u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3321,Z7698,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5307 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1490,Z6168,Z1490,Z1490⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,⟨Z3647,(R (R Z7848 u104 104) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z263,(R Z4633 u117 117),Z263,Z263⟩,⟨Z884,(R Z5501 u91 91),Z884,Z884⟩,⟨(R u36 Z1828 36),Z6464,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u126 Z2815 126),(R Z7200 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4864 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1082,(R Z5779 u117 117),Z1082,Z1082⟩,⟨(R Z2024 u104 104),(R Z6676 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7525 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z577,(R Z5051 u117 117),Z577,Z577⟩,⟨(R u57 Z1248 57),(R Z6024 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2257 36),Z6823,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3384,(R (R Z7746 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),Z5366,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1637 96),(R Z6228 u116 116),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2509 57),Z6926,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3915 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40109 ok40109)
