import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 891794097059708948) (lf 57349)) (node (lf 14966841503) (lf 1144034160575987723) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021381) (lf 8412697187890150195264) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 134703731245130) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 3424627) (lf 747685506053357600) (lf 352267)) (node (lf 3691372583) (lf 126454307012636) (lf 3691372583) (lf 3691372583)) (node (lf 14027448523) (lf 14630469718) (lf 14027448523) (lf 14027448523)) (node (lf 16040943823) (lf 6272613635771236352008) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879587985) (lf 11543863340) (lf 118759605190694) (lf 11879587985)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 15101272277) (lf 1117019159478976598) (lf 15101272277) (lf 15101272277)) (node (lf 136905708437688) (lf 7305793433487435923464) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269787) (lf 136347495497735) (lf 118760813297738) (lf 1269787)) (node (lf 104466222563482) (lf 1008922871206674486) (lf 104466222563482) (lf 104466222563482)) (node (lf 1144036915530023070) (lf 1103472078591655956) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326231) (lf 7453277316283856453644) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3391829) (lf 747680008495218710) (lf 1335431)) (node (lf 123708011454623) (lf 1117021358502264843) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 14227767368) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 7305541231908302716936) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 6494001601647080685604) (lf 6346382602072256233604)) (node (lf 7046750217) (lf 8412697168098940895260) (lf 7046750217) (lf 7046750217)) (node (lf 12396644407632502259728) (lf 136354475212896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1704112) (lf 7674584199774221926408) (lf 1704112) (lf 1704112))) (node (node (lf 12013756563) (lf 1138742) (lf 936839988938145830) (lf 12013756563)) (node (lf 12819226795) (lf 1053936877918928940) (lf 12819226795) (lf 12819226795)) (node (lf 121510733439179) (lf 9371981937213971415130) (lf 121510733439179) (lf 121510733439179)) (node (lf 69826438225983) (lf 936823496263729160) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 15033524320) (lf 118760007335998) (lf 18143888236557)) (node (lf 11732696719070564040734) (lf 1053962166686400566) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123709622460577) (lf 134702523744288) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 909804097522712588) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 6125039693076896153626) (lf 4630618117)) (node (lf 6644097059) (lf 10469425180) (lf 6644097059) (lf 6644097059)) (node (lf 57729259986953) (lf 123151745466440) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 8191020976244990836744) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187975) (lf 774704907143184412) (lf 882806693040783396) (lf 1187975)) (node (lf 129204227498147) (lf 9371999917527620468764) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 1144030862041071700) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 8781397851398063046664) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 139646432886795) (lf 118759605272624) (lf 954848892909928580)) (node (lf 12953460909) (lf 9150611975841031946284) (lf 12953460909) (lf 12953460909)) (node (lf 6510321693) (lf 9372063007504822370404) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 7231799293808627335180) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 116554004594699) (lf 972891882009526342) (lf 103914654638229)) (node (lf 106115691421857) (lf 1144050653250650166) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772459235) (lf 134701181108260) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 6272613642368306118676) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3424615) (lf 999900282681540634) (lf 188423)) (node (lf 368677) (lf 9150449837458353291292) (lf 368677) (lf 368677)) (node (lf 981897982089117834) (lf 1035953265466703944) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742821) (lf 675614717875765256) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 981870490002604060) (lf 118758262505508) (lf 2214731789)) (node (lf 11068532857727317475340) (lf 8043645201829859950636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307415701) (lf 9150639019429028773972) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 8781442887394336833544) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805747849) (lf 1116998270033264704) (lf 936853188446388286) (lf 10805747849)) (node (lf 11437260579116744491030) (lf 119852807815222) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451415) (lf 1103463281961631756) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 7305631306099873546252) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 123154631229526) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 126456722931776) (lf 5570601027) (lf 5570601027)) (node (lf 59930162274341) (lf 134703329247300) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 8191102047635353419796) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3244363) (lf 999880488116797460) (lf 548871)) (node (lf 53328528777233) (lf 1117015860944044043) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 8486511185782886891584) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118569510) (lf 16443441256) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1400971) (lf 3408249) (lf 936849888300892192) (lf 1400971)) (node (lf 56628540203047) (lf 8412670146501176623132) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 15704342614) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 7231844327605877866504) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 7305766428382346068006) (lf 1543675923)) (node (lf 7449485359) (lf 139649520484396) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 1144050653250650198) (lf 1794139) (lf 1794139)) (node (lf 1007723) (lf 8191237149027105013768) (lf 1007723) (lf 1007723))) (node (node (lf 10404368998033136959498) (lf 139647037456456) (lf 1071971072872398928) (lf 10404368998033136959498)) (node (lf 1581245) (lf 1117009263874179126) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 101165002874900) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277083) (lf 118759604977676) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3539285) (lf 936849887629803542) (lf 1597579)) (node (lf 106113677893777) (lf 1144050654123114616) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 15301640264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 630578721601978376) (lf 8121032807) (lf 8121032807))) (node (node (lf 774704907278172292) (lf 3383707) (lf 7674593222366639472676) (lf 774704907278172292)) (node (lf 7046832137) (lf 8486511165991677591580) (lf 7046832137) (lf 7046832137)) (node (lf 1728595) (lf 136354743648356) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8781388844198808289288) (lf 974899) (lf 974899))) (node (node (lf 1946329107) (lf 9060401206) (lf 8781650069469870669862) (lf 1946329107)) (node (lf 16040583343) (lf 8412697176895033917484) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 8486529217773582450784) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544365527102) (lf 999873891047030792) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 51129505521677) (lf 15436144742) (lf 972886384317087812) (lf 51129505521677)) (node (lf 140200686117039) (lf 1035951066443415606) (lf 140200686117039) (lf 140200686117039)) (node (lf 1013431976446263456) (lf 134704671227936) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457321) (lf 1071933684510949388) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 7305631313796454940698) (lf 9463472261)) (node (lf 12013838499) (lf 1008892084880850972) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 139646433149000) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261609002) (lf 6051207670890045292552) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302667) (lf 85770967253020) (lf 101166076461092) (lf 1302667)) (node (lf 8633859947400709554314) (lf 954857684640120876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995625029) (lf 8634058127770183745620) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 7674611221371986198536) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 12885426187) (lf 855780693203468336) (lf 10256632915856606773254)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 1103464381204840456) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 6272586616372495335436) (lf 3416479) (lf 3416479))) (node (node (lf 103914386137229) (lf 1026937269984591883) (lf 1071975471858434118) (lf 103914386137229)) (node (lf 106115557171377) (lf 981890277923422272) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 1103490771497566246) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 7453205263087864905748) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3441003) (lf 7674737332057157451802) (lf 1237127)) (node (lf 6778363941) (lf 981870486714122268) (lf 6778363941) (lf 6778363941)) (node (lf 8634058124478159274122) (lf 1117019159478976584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 6493947543058389352456) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 1035913685262712860) (lf 765703203097755686) (lf 3288473609)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 1026940568519524438) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 909828288926007304) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563844233) (lf 116557292929096) (lf 909834889216999492) (lf 14563844233)) (node (lf 11437512784544503480342) (lf 128649974579254) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025195727) (lf 1103475376589717516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 6125057699778824273932) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 136348502523990) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 954868679890862144) (lf 13624713411) (lf 13624713411)) (node (lf 13134568224772871192612) (lf 16443441336) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506497) (lf 891813891221798932) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 6125039690877872898070) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 1035953267949748324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276495052932) (lf 8634103152771341254720) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 5682227753418909384712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 855771897110446112) (lf 80999653353768227677749252)) (node (lf 126455045701766) (lf 9371900838335818137628) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714439) (lf 125358956118106) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485263) (lf 8191075019440519381000) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5570224147) (lf 1053936877918584843) (lf 8781505954281794551846) (lf 5570224147)) (node (lf 4228243495) (lf 8486457131592242069548) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 9150593986731289870426) (lf 50033349713947) (lf 50033349713947)) (node (lf 893021) (lf 972886380290555912) (lf 893021) (lf 893021))) (node (node (lf 120407060603027) (lf 14228217940) (lf 130854232637544) (lf 120407060603027)) (node (lf 12953559197) (lf 125351037157430) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212113) (lf 134700107366420) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490077) (lf 7453340366678639755276) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7674728322658879438870) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 774704903586414620) (lf 15100813457) (lf 15100813457)) (node (lf 126457193447558) (lf 17046683720) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047258185) (lf 6124985639985762959368) (lf 7047258185) (lf 7047258185))) (node (node (lf 647185) (lf 3506559) (lf 8781397866791225835556) (lf 647185)) (node (lf 1333122667527847944) (lf 8486529180390187106332) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5704933395) (lf 139653412798566) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 7010510420318724866056) (lf 811091) (lf 811091))) (node (node (lf 5704425477) (lf 119856096297014) (lf 101166479114282) (lf 5704425477)) (node (lf 4362477615) (lf 9371927868729675431980) (lf 4362477615) (lf 4362477615)) (node (lf 999920078253801626) (lf 9371981940512506298464) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140203773386943) (lf 6272559594774731063308) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10478164982626875768844) (lf 15704342539) (lf 936856481612562500) (lf 10478164982626875768844)) (node (lf 1144019871287591070) (lf 1035953265466703926) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7181475939) (lf 134702523777060) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 6272586620770541846548) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 972867689800564762) (lf 10000375941)) (node (lf 15235080355) (lf 1116978477548355612) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1053962166686400584) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 828744803935240200) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433735) (lf 10469212171) (lf 855774096133701668) (lf 1433735)) (node (lf 24741897609229) (lf 1026915279751790636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531274456545771540) (lf 8634085149367948017748) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2007269) (lf 7010555456314998652936) (lf 2007269) (lf 2007269))) (node (node (lf 86871553228934) (lf 105562176667712) (lf 891809490222497840) (lf 86871553228934)) (node (lf 1466531) (lf 105558888153142) (lf 1466531) (lf 1466531)) (node (lf 1008927827197329564) (lf 134702523547656) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178761) (lf 7453178237092054122508) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 1053958870366240852) (lf 8191291228506517274698) (lf 8117414157133615939732)) (node (lf 869299194305118384) (lf 1053947873035092032) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 134701315325990) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 7010501419716539875348) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4899020805) (lf 3211631) (lf 6493992592248802672672) (lf 4899020805)) (node (lf 94569074278532) (lf 1053928081825792028) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 14227783764) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291535) (lf 7305604282303086018568) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 1116978478555529244) (lf 972874287675736102) (lf 5436219409)) (node (lf 103915728511141) (lf 1026915279751938092) (lf 103915728511141) (lf 103915728511141)) (node (lf 47834326425623) (lf 1144034160575987798) (lf 47834326425623) (lf 47834326425623)) (node (lf 139654621749478) (lf 101164197412872) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14564139169) (lf 119856096297032) (lf 107764488405060) (lf 14564139169)) (node (lf 12819341467) (lf 14630469686) (lf 12819341467) (lf 12819341467)) (node (lf 140202833862815) (lf 1103489670241091596) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326223) (lf 828753600296828940) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 139647305891926) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8634031095177303195712) (lf 14161600707) (lf 14161600707)) (node (lf 134155788370084) (lf 1103496271069052996) (lf 134155788370084) (lf 134155788370084)) (node (lf 3227973) (lf 855765300040679444) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 7010501420816051503126) (lf 1335429)) (node (lf 106113677910173) (lf 1144039658738401380) (lf 106113677910173) (lf 106113677910173)) (node (lf 47833655337027) (lf 9150620994035402981440) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071983720075411622) (lf 6272523563778688778248) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 891800694129475616) (lf 9887652997285959254020)) (node (lf 2617548809) (lf 1035913683047989276) (lf 2617548809) (lf 2617548809)) (node (lf 53331750363153) (lf 139652607492186) (lf 53331750363153) (lf 53331750363153)) (node (lf 1949904) (lf 6493992579054663139336) (lf 1949904) (lf 1949904))) (node (node (lf 14161191059) (lf 9060286518) (lf 8191246172719034187814) (lf 14161191059)) (node (lf 11879702695) (lf 981879282807259180) (lf 11879702695) (lf 11879702695)) (node (lf 104576584816600607743361050) (lf 9150612001129799385178) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1810621) (lf 7674755336560062316552) (lf 1810621) (lf 1810621))) (node (node (lf 14698111123) (lf 14630469643) (lf 891817186803892286) (lf 14698111123)) (node (lf 35738356211743) (lf 139646433148982) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025113761) (lf 1103472078994309146) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 8191246158425383026700) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 936831192845123606) (lf 2483101701)) (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1053958868151468104) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030211084363) (lf 7231790284410349322248) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647199) (lf 9060286475) (lf 7453277329477995986980) (lf 647199)) (node (lf 10994736874783047434250) (lf 8634112140179386712092) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 1008922871206690900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023669) (lf 7674593206973476683784) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 126452897726518) (lf 118758665158698) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 9150593961442522431532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321755) (lf 9150621013826612281444) (lf 6510321755) (lf 6510321755)) (node (lf 140203706269886) (lf 7453151215494289850380) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 121506572230805) (lf 16643981323) (lf 999906876395864132) (lf 121506572230805)) (node (lf 175926223028256) (lf 1117019159478976566) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024067) (lf 1103496268921569316) (lf 6913024067) (lf 6913024067)) (node (lf 3391789) (lf 7453178241490100633620) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 7453277323980437848090) (lf 13221666949)) (node (lf 1351717) (lf 864776896133988380) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1035951066443415624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139946) (lf 7453160220494521352200) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695919) (lf 954848888546885643) (lf 8191246171619522560036) (lf 1695919)) (node (lf 59926403915789) (lf 1144008871808253996) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307530437) (lf 9150611997831264501844) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 7674638242969750470664) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942551) (lf 1026926274868150279) (lf 118759067811888) (lf 14563942551)) (node (lf 169328146415636) (lf 1035933474257109046) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332690001999) (lf 891787501265010696) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 6125039685380314759180) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 1144030862913814612) (lf 122060287049822) (lf 1302559)) (node (lf 869298094524989600) (lf 12885606464) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 55531981545509) (lf 118758665314346) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522871) (lf 828753600833699860) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79174032212100) (lf 3342703) (lf 828753601639006240) (lf 79174032212100)) (node (lf 1026915284114751620) (lf 10469687324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 126458065109076) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538449985582) (lf 8191047997842755108872) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14026940557) (lf 1144000076588236828) (lf 882806693175001126) (lf 14026940557)) (node (lf 792728653582860428) (lf 116559775957036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672326) (lf 1117015860944044118) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 25233924214) (lf 7674701293364533772296) (lf 25233924214) (lf 25233924214))) (node (node (lf 972878685320429716) (lf 125353654517832) (lf 999907981276201030) (lf 972878685320429716)) (node (lf 12819259547) (lf 15704342582) (lf 12819259547) (lf 12819259547)) (node (lf 1008928926708908190) (lf 1103496267310956556) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162391) (lf 747674510937079820) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 1035947770391609434) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 1026926274868330560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273482311) (lf 118760544362566) (lf 57731273482311) (lf 57731273482311)) (node (lf 3260743) (lf 882786897804951572) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3490121) (lf 972891878654083092) (lf 90117)) (node (lf 1318945) (lf 1026943867054456843) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 8486484164185122619456) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798918) (lf 134704671621200) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 614411) (lf 3506547) (lf 828759099197227040) (lf 614411)) (node (lf 6912598055) (lf 128653330300956) (lf 6912598055) (lf 6912598055)) (node (lf 14027448519) (lf 15033172054) (lf 14027448519) (lf 14027448519)) (node (lf 16040943791) (lf 6493974564656153624584) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027071633) (lf 954857684640038923) (lf 999900283486847014) (lf 14027071633)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 16711885013) (lf 1144040757645852758) (lf 16711885013) (lf 16711885013)) (node (lf 1121531563521802424) (lf 7453367386077380771848) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404098780955983101962) (lf 136348502523976) (lf 111063023288394) (lf 10404098780955983101962)) (node (lf 104466222497946) (lf 1026937269984591926) (lf 104466222497946) (lf 104466222497946)) (node (lf 1843297) (lf 738671711003901972) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 792710507210866700) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3424597) (lf 7231916392896497319958) (lf 1597575)) (node (lf 10805813393) (lf 1117021359777448042) (lf 10805813393) (lf 10805813393)) (node (lf 56630687883331) (lf 704584) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498697) (lf 7674476113383164837896) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 702640716170477700) (lf 3506557) (lf 828753601907441700) (lf 702640716170477700)) (node (lf 3288637449) (lf 8486484144393913319452) (lf 3288637449) (lf 3288637449)) (node (lf 15101206735) (lf 139653010145376) (lf 15101206735) (lf 15101206735)) (node (lf 1007735) (lf 972867688592605192) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 116557292929078) (lf 999917875672891430) (lf 14161240211)) (node (lf 16040452267) (lf 1116987273641639980) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 9150639022727563657306) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902529118) (lf 999917873659625480) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15944730714125) (lf 15301927012) (lf 999903577860980798) (lf 15944730714125)) (node (lf 12953575599) (lf 1117012562409111606) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 101165808181280) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309863) (lf 8781559983183671934988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 6272613645666841002010) (lf 2483200005)) (node (lf 87650737709102135901454371) (lf 954848888547098652) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 57729796874309) (lf 125351037157448) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 666607518621007880) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 85765531074571) (lf 891813892295540772) (lf 1302673)) (node (lf 15772000427) (lf 9372062967922403770396) (lf 15772000427) (lf 15772000427)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 6494019600652427411464) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 105562176553024) (lf 999900284157935664) (lf 1237015)) (node (lf 11879686289) (lf 9371972904725949218860) (lf 11879686289) (lf 11879686289)) (node (lf 6241820701) (lf 9150639029324633423974) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 675616916899020812) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682645) (lf 981901276059746388) (lf 8191291226307494019142) (lf 121506840682645)) (node (lf 106115691389105) (lf 12885491776) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1103512761596231716) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3457383) (lf 101165405372442) (lf 319495)) (node (lf 6778363941) (lf 9371810766343270563868) (lf 6778363941) (lf 6778363941)) (node (lf 1053955576127045770) (lf 1053967664244621384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742765) (lf 5903651732698609958920) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473613) (lf 1008892084880637963) (lf 999889284209819684) (lf 3288473613)) (node (lf 11068532859376786243596) (lf 8412580083304722071596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510330671253) (lf 9371999948313946046548) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 855785093397463048) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458901) (lf 1144019866924613643) (lf 999903583229689918) (lf 12416458901)) (node (lf 11437512784544503578662) (lf 123151745351734) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 1103466580496564236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293453) (lf 7453205258689818394636) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 125353654517846) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 128655746220096) (lf 5033746499) (lf 5033746499)) (node (lf 13134568226422340206660) (lf 134703463465030) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3408193) (lf 747678908983590932) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3260747) (lf 6125012669280108625942) (lf 548875)) (node (lf 53330676293661) (lf 1117015862219309152) (lf 53330676293661) (lf 53330676293661)) (node (lf 125358554259650) (lf 8634085138372831739968) (lf 125358554259650) (lf 125358554259650)) (node (lf 108203214782563297027211302) (lf 130856380227694) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1663115) (lf 3424633) (lf 118759605141536) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 8486457122796149047324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 16643981398) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 7305631303900850290696) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 972881984257245222) (lf 1812111379)) (node (lf 3154468903) (lf 8043735273822407524396) (lf 3154468903) (lf 3154468903)) (node (lf 51133398278219) (lf 8412724223781565628506) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007707) (lf 882780300735184904) (lf 1007707) (lf 1007707))) (node (node (lf 10671595675) (lf 139646433034251) (lf 122060287705182) (lf 10671595675)) (node (lf 1548461) (lf 1144030862041055286) (lf 1548461) (lf 1548461)) (node (lf 1585320401457348640) (lf 1103489670777962516) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375389) (lf 999900281742016524) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3359063) (lf 101165136936982) (lf 1335443)) (node (lf 123705863938193) (lf 774704901438930972) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 15435874376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274569) (lf 5534689829625983565832) (lf 7047274569) (lf 7047274569))) (node (node (lf 139275) (lf 3408255) (lf 972868789983297572) (lf 139275)) (node (lf 1333091880531165192) (lf 8634085118581622439964) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 5839167571) (lf 139653278580836) (lf 5839167571) (lf 5839167571)) (node (lf 1007715) (lf 6272640657369000624136) (lf 1007715) (lf 1007715))) (node (node (lf 5704425491) (lf 5771804683) (lf 1071947978162110502) (lf 5704425491)) (node (lf 1450033) (lf 8486484153190006341676) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 8634103170363527299168) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310388959) (lf 1071931485487693832) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10478164982626875818004) (lf 15435874315) (lf 891820485338775620) (lf 10478164982626875818004)) (node (lf 140200686117023) (lf 1053965465221333046) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013430876934635680) (lf 134700912672800) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522857) (lf 675621314945531924) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 7453205266386399789082) (lf 10000343173)) (node (lf 15235063971) (lf 1026906483658768412) (lf 15235063971) (lf 15235063971)) (node (lf 12101532530700077023300) (lf 1008926169741606984) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 109412288167125515646877738) (lf 6124994647185017716744) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433739) (lf 85766739034123) (lf 7305766427282834440228) (lf 1433739)) (node (lf 1417261) (lf 94563771793452) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 9150566961834990714964) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 8191120055436793167880) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044682629126) (lf 12886040640) (lf 7674737344151785357360) (lf 10256777031044682629126)) (node (lf 450611) (lf 105557948629046) (lf 450611) (lf 450611)) (node (lf 15101305045) (lf 1103469878763061256) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 828747003226963980) (lf 3449251) (lf 3449251))) (node (node (lf 121506572181645) (lf 1026937272601968724) (lf 999907975907491910) (lf 121506572181645)) (node (lf 106115557171361) (lf 1008911876090298432) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772442819) (lf 891803993939427366) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 972865490374623252) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3457387) (lf 891797395594592282) (lf 1368199)) (node (lf 6778298373) (lf 1008892084880998428) (lf 6778298373) (lf 6778298373)) (node (lf 1695823) (lf 1144040757645852744) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 828747002958528520) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 1035913685531148316) (lf 828759099599880230) (lf 5435957257)) (node (lf 103915460059301) (lf 11543314476) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002017000365523092) (lf 1035947767908483158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114800375) (lf 936849886690279432) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139157) (lf 9060401224) (lf 936856486981271620) (lf 14564139157)) (node (lf 16711688377) (lf 136347495497782) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 134702523580428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 972867688861040652) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 136348770959446) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 8043735284817523802176) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422339960868) (lf 16443179112) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522881) (lf 936849887495585812) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 720658410730946582) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 1053967666459263076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276495052932) (lf 9150611986836148224064) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 5903588682303826657288) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 882793494874718240) (lf 9887580933094851559428)) (node (lf 126455515504774) (lf 981870486714236956) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040845519) (lf 126458467762266) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485231) (lf 720650714149552136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 1116987273641295883) (lf 882796793409601574) (lf 10134659219)) (node (lf 7449468967) (lf 8634031084182186917932) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357961290) (lf 9371954915616207143002) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 208915397443676) (lf 8191246156226359771144) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14698127515) (lf 1106006) (lf 972885284402790462) (lf 14698127515)) (node (lf 12684992669) (lf 126450683002934) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212065) (lf 1103472078725873686) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522845) (lf 855760901994168332) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3359067) (lf 7674737329858134196246) (lf 1089541)) (node (lf 15101075617) (lf 8412490002516081475612) (lf 15101075617) (lf 15101075617)) (node (lf 126457663250566) (lf 1008922871206674504) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121032777) (lf 6493920521460625080328) (lf 8121032777) (lf 8121032777))) (node (node (lf 253963) (lf 3539327) (lf 765702103586127908) (lf 253963)) (node (lf 1333122667527831560) (lf 8634103132980131954716) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6107619411) (lf 136355146301546) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 10182981046450943836164) (lf 123154362794038) (lf 7674737340853250474026) (lf 10182981046450943836164)) (node (lf 4362477613) (lf 8412724198492798189612) (lf 4362477613) (lf 4362477613)) (node (lf 990912328639266970) (lf 9150639026026098540640) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140204243271902) (lf 6493920523659648335884) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88521223397517) (lf 15704612970) (lf 999917877686157380) (lf 88521223397517)) (node (lf 1581121) (lf 1053967664244621366) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 1103489671851704356) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 828747003763834900) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 6494001596149522546714) (lf 11074117765)) (node (lf 12013887651) (lf 864776895194464284) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1117012562409111624) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411765419) (lf 7010438362724686807048) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 10470121500) (lf 882795693897973796) (lf 1695879)) (node (lf 26941055082509) (lf 1035922479140749356) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 9150593983432754987092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007253) (lf 7231916385199915925512) (lf 2007253) (lf 2007253))) (node (node (lf 10805764245) (lf 981890277923356683) (lf 972891880533131312) (lf 10805764245)) (node (lf 1466515) (lf 981890277923356726) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 101164197568520) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 972862191302819852) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 1117009263874179083) (lf 118760812642378) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 1116998268757803072) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731139264581) (lf 1103512761730449446) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359031) (lf 8191093040436098662420) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899086345) (lf 3244399) (lf 972867690203217952) (lf 4899086345)) (node (lf 125355869642914) (lf 1116978477548503068) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 119860995244116) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 7453178234893030866952) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 1116978477548142603) (lf 8191147093527231856678) (lf 9731940489)) (node (lf 97318390243469) (lf 1035922479140896812) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 1026943867054456918) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 7231979435594699227144) (lf 2039929) (lf 2039929))) (node (node (lf 14564139145) (lf 123154362794056) (lf 909835988728627270) (lf 14564139145)) (node (lf 12685041819) (lf 15033172022) (lf 12685041819) (lf 12685041819)) (node (lf 140202699612367) (lf 1103490769752735756) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178773) (lf 7010510422517748121612) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 1008926169741606923) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 134704671522884) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 972867689532129302) (lf 1597573)) (node (lf 123705863954589) (lf 1053968765970890854) (lf 123705863954589) (lf 123705863954589)) (node (lf 56629748359235) (lf 9150639008433912496192) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108012517094375590) (lf 6493884492663606050824) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95117487743109) (lf 3391869) (lf 936836690403262496) (lf 95117487743109)) (node (lf 7046750245) (lf 1053928081825906716) (lf 7046750245) (lf 7046750245)) (node (lf 12396644407632502259728) (lf 125359358771296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1949872) (lf 828752500516749320) (lf 1949872) (lf 1949872))) (node (node (lf 10403111059) (lf 442375) (lf 891803992664358950) (lf 10403111059)) (node (lf 12819243183) (lf 1008900880974135340) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825607806998102042) (lf 9371972930014716657754) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16376365244) (lf 8191264170624869285896) (lf 16376365244) (lf 16376365244))) (node (node (lf 8043492070650799079562) (lf 14630871130) (lf 8781541996272953114686) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 1008926169741606966) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890961617) (lf 118757591572506) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277089) (lf 891789699013197836) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 118757322981398) (lf 4630585349)) (node (lf 2617548835) (lf 9371720694350722990108) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1117009263874179144) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565173323) (lf 7305577260705321746440) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 647215) (lf 1105931) (lf 972874287541518372) (lf 647215)) (node (lf 11745468587) (lf 9150620974244193681436) (lf 11745468587) (lf 11745468587)) (node (lf 14698586323) (lf 1026937269984608340) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 972868788104249352) (lf 2007267) (lf 2007267))) (node (node (lf 14295474325) (lf 126453166161974) (lf 882806693846089776) (lf 14295474325)) (node (lf 11879702701) (lf 9371954890327439704108) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 9371981942711529554020) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 972858892767887372) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 16644137080) (lf 7674755370644922777670) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 1144040757645852726) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181459523) (lf 134704671260708) (lf 7181459523) (lf 7181459523)) (node (lf 3440941) (lf 972862191839690772) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 882806692369694746) (lf 13221798021)) (node (lf 303139) (lf 8412580074508629049372) (lf 303139) (lf 303139)) (node (lf 120410416439491) (lf 1053965465221333064) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857655943338) (lf 7674521149379438624776) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7600842271574581133446) (lf 85770967367708) (lf 891802893152731172) (lf 7600842271574581133446)) (node (lf 11068262641749675245580) (lf 864785691287486508) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 117112149942421) (lf 9371972926716181774420) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 972874285662470152) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376969) (lf 1026926277485690944) (lf 1071953475720249392) (lf 12416376969)) (node (lf 20669825044) (lf 1116998268757737526) (lf 20669825044) (lf 20669825044)) (node (lf 69825498701911) (lf 134704671031304) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 6272613637970259607564) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 119856096297046) (lf 130856380121192) (lf 2214846491)) (node (lf 1597507) (lf 119859653066816) (lf 1597507) (lf 1597507)) (node (lf 59930430971973) (lf 1103489672657010736) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162431) (lf 7010510426915794632724) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1138699) (lf 3482023) (lf 7305658338692754096160) (lf 1138699)) (node (lf 125355869642884) (lf 119857237147676) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 128657088397396) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 693629116385280008) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715081) (lf 94561624227851) (lf 891813892429758502) (lf 10805715081)) (node (lf 846773498580123788) (lf 11543429164) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12618104422856248672278) (lf 1053967664244621398) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 25233924200) (lf 8191210127429340741640) (lf 25233924200) (lf 25233924200))) (node (node (lf 972878684649324680) (lf 126452897726536) (lf 108864000032838) (lf 972878684649324680)) (node (lf 12819194011) (lf 16643981366) (lf 12819194011) (lf 12819194011)) (node (lf 1144037465621479582) (lf 1103503963892465676) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211543) (lf 7453250294686092181516) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 1053962168901124186) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1035933474257289280) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 134703462809670) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7674737328758622568468) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 936830093333495828) (lf 155653)) (node (lf 35736342749213) (lf 1035951068658057312) (lf 35736342749213) (lf 35736342749213)) (node (lf 11953940559313576148996) (lf 8634058116775067467840) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 134704133898320) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3252619) (lf 792721502327144480) (lf 1155211)) (node (lf 6912663591) (lf 136349911810076) (lf 6912663591) (lf 6912663591)) (node (lf 14966989007) (lf 15301640278) (lf 14966989007) (lf 14966989007)) (node (lf 17114718439) (lf 828750301493461000) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 981879282806915079) (lf 101166210678822) (lf 14027202705)) (node (lf 3288719399) (lf 128654404042796) (lf 3288719399) (lf 3288719399)) (node (lf 16711950553) (lf 1117021358502264918) (lf 16711950553) (lf 16711950553)) (node (lf 136905573990584) (lf 7674728314962298044424) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 85232590831888008332066826) (lf 136347495497739) (lf 118761215950928) (lf 85232590831888008332066826)) (node (lf 103366039781530) (lf 1035944469373550646) (lf 103366039781530) (lf 103366039781530)) (node (lf 53332690051105) (lf 1103475377126588436) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 882806691430170636) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3473749) (lf 882806692101259286) (lf 1204363)) (node (lf 12953329821) (lf 1144042957273284714) (lf 12953329821) (lf 12953329821)) (node (lf 56630687948871) (lf 14630469704) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274597) (lf 972854494452875272) (lf 7047274597) (lf 7047274597))) (node (node (lf 774698310208405636) (lf 3539325) (lf 7010510435711887654948) (lf 774698310208405636)) (node (lf 7046832165) (lf 9150566931048665137180) (lf 7046832165) (lf 7046832165)) (node (lf 15101206673) (lf 126459138850916) (lf 15101206673) (lf 15101206673)) (node (lf 974947) (lf 8191093033839028895752) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 116553870131211) (lf 118758396723238) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 1144008871808516140) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 9371999951612480929882) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902529086) (lf 118756383457288) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888187405) (lf 15301640203) (lf 1071961172301643838) (lf 18143888187405)) (node (lf 12953575583) (lf 1144034160575987766) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 1103489671583268896) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375401) (lf 936825695286984716) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 828750302701420570) (lf 4630683653)) (node (lf 11208532131) (lf 85767678771228) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 128649974693960) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830516477995) (lf 5682272789415183171592) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433745) (lf 85771235541020) (lf 936849888569327652) (lf 1433745)) (node (lf 15772016811) (lf 94562832269356) (lf 15772016811) (lf 15772016811)) (node (lf 981901281160872082) (lf 8412697198885266473044) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023603) (lf 7231889363602151653384) (lf 2023603) (lf 2023603))) (node (node (lf 47832446984211) (lf 105557948629003) (lf 101166881767472) (lf 47832446984211)) (node (lf 12953460881) (lf 9150638997438796218412) (lf 12953460881) (lf 12953460881)) (node (lf 15101305051) (lf 9372063010803357253738) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 6051225687487578062860) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 981901273039798283) (lf 936857581124190278) (lf 103914654638221)) (node (lf 106115691389089) (lf 954868679756546112) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 134702523793446) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 7231844334202947633172) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3359083) (lf 7453340374375221149722) (lf 581639)) (node (lf 303109) (lf 10469572636) (lf 303109) (lf 303109)) (node (lf 1053962173398212746) (lf 1117018059967332424) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315693613) (lf 6125012661583527231496) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 1026906483658555403) (lf 1071946878650482724) (lf 5435957261)) (node (lf 97318390292645) (lf 8486367059599694495788) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 9372062998708729348180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798679) (lf 882806691161735176) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942549) (lf 1105992) (lf 104465953521726) (lf 14563942549)) (node (lf 11437512784544503578646) (lf 125351037042742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658228184424395685918) (lf 1103469879031496716) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326221) (lf 972865489837752332) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 126452897726550) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 136352327729216) (lf 5570617411) (lf 5570617411)) (node (lf 13134568226422340206628) (lf 108864000188486) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440961) (lf 972874286467776532) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3293515) (lf 7010456384819777716246) (lf 286739)) (node (lf 53330676293649) (lf 1144037459715145824) (lf 53330676293649) (lf 53330676293649)) (node (lf 116561454579844) (lf 9150593972437638709312) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 3449251) (lf 999900283084193824) (lf 1155085)) (node (lf 95668720124038) (lf 8634031075386093895708) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040714443) (lf 17046683734) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 7674566185375712411656) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570207763) (lf 1035922481624170540) (lf 8191210143922015158310) (lf 5570207763)) (node (lf 4228243499) (lf 8265096202707324796972) (lf 4228243499) (lf 4228243499)) (node (lf 51133398212635) (lf 8486511200076538052698) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007725) (lf 7453376393276635529224) (lf 1007725) (lf 1007725))) (node (node (lf 120407194837147) (lf 14228185172) (lf 14497022056) (lf 120407194837147)) (node (lf 1548445) (lf 119852807929910) (lf 1548445) (lf 1548445)) (node (lf 1585320401323032608) (lf 1103496267847827476) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391773) (lf 101164465848332) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3408215) (lf 972881983183503382) (lf 1597587)) (node (lf 123708011454621) (lf 774704902646890524) (lf 123708011454621) (lf 123708011454621)) (node (lf 113263053914246) (lf 15704342600) (lf 113263053914246) (lf 113263053914246)) (node (lf 66527500738633) (lf 5682263782215928414216) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253969) (lf 3441023) (lf 8191102056431446442020) (lf 253969)) (node (lf 1333122667527847972) (lf 9150593952646429409308) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6107603027) (lf 128658296356966) (lf 6107603027) (lf 6107603027)) (node (lf 1007699) (lf 6494001586253917896712) (lf 1007699) (lf 1007699))) (node (node (lf 1946329093) (lf 9328836662) (lf 792726999885283370) (lf 1946329093)) (node (lf 3288719405) (lf 8634058105779951190060) (lf 3288719405) (lf 3288719405)) (node (lf 999920078253867210) (lf 9150612004428334268512) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204310388927) (lf 6051198665889813790732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164982626875817996) (lf 15436177510) (lf 972891881875308612) (lf 10478164982626875817996)) (node (lf 17114325167) (lf 1117015860944044086) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 1103473179177041956) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 6051225691885624573972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 972865490777276442) (lf 11074084997)) (node (lf 11476983971) (lf 1035913683047727132) (lf 11476983971) (lf 11476983971)) (node (lf 12101532526851584983048) (lf 1026940568519524424) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 109412288176132714901618730) (lf 6272568599774962565128) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695883) (lf 85771235688476) (lf 972881984123027492) (lf 1695883)) (node (lf 26941055131685) (lf 981879282806997036) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 9371927890719907987540) (lf 51132995510293) (lf 51132995510293)) (node (lf 1108019663920054450) (lf 765686710423339016) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777044239291965446) (lf 954868683179196480) (lf 972886382974910512) (lf 10256777044239291965446)) (node (lf 417827) (lf 12885426230) (lf 417827) (lf 417827)) (node (lf 15101304989) (lf 1103472077786349576) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 7231817308207136849932) (lf 3547567) (lf 3547567))) (node (node (lf 6936696433977169445004) (lf 1035944471588290644) (lf 8781650087062056714310) (lf 6936696433977169445004)) (node (lf 106115557105825) (lf 1026926274868215872) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772442787) (lf 936839990213214246) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 720657311219318804) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3506539) (lf 936833391868379162) (lf 1630343)) (node (lf 125905692565667) (lf 1026906483658915868) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1117021358502264904) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324303) (lf 7010456377123196321800) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 1053928081825431563) (lf 7010555472807673069606) (lf 3288604689)) (node (lf 95119232770189) (lf 954857684640268332) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 1053962166686400598) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130791) (lf 118759604944904) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458889) (lf 119852807815175) (lf 118760410644548) (lf 12416458889)) (node (lf 16644571321) (lf 14227767350) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195679) (lf 101164466003980) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 738667311682322444) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 139647037456470) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8412670166292385923136) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 118760007491646) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 999900282278887444) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 6125057705276382412822) (lf 1138821)) (node (lf 10625756967207516225552) (lf 1117018059967332359) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125358554259588) (lf 9371972915721065496640) (lf 125358554259588) (lf 125358554259588)) (node (lf 1108016365720846534) (lf 6051162634893771505672) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 7674737335355692335136) (lf 9887652990688889487364)) (node (lf 1035923583015338118) (lf 1008892084881113116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 128657491050586) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 6125057697579801018376) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 7674737338654227218470) (lf 10403094675)) (node (lf 7449600047) (lf 9150539918246993887276) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961242) (lf 8486529214475047567450) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007261) (lf 891787499989942280) (lf 2007261) (lf 2007261))) (node (node (lf 10671579283) (lf 704523) (lf 7674737351848366751806) (lf 10671579283)) (node (lf 1564735) (lf 128649974693942) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 134702523662358) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 882782499758440460) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3391835) (lf 8191246163922941165590) (lf 872488965)) (node (lf 123708011454609) (lf 8486276978811053899804) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 1026937269984591944) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 828743704423596040) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 85770966892555) (lf 828759099465662500) (lf 385035)) (node (lf 1400875) (lf 9150611967044938924060) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 139653681234026) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987))) (node (node (lf 10537312403) (lf 123151745204235) (lf 891806191687614506) (lf 10537312403)) (node (lf 35737416605713) (lf 8486511174787770613804) (lf 35737416605713) (lf 35737416605713)) (node (lf 999919527894007962) (lf 9371999954911015813216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204243271870) (lf 828743704692031500) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 121506840682651) (lf 16643981319) (lf 118760409989188) (lf 121506840682651)) (node (lf 35738356162593) (lf 1117018059967332406) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806307) (lf 1103490771363348516) (lf 6778806307) (lf 6778806307)) (node (lf 3309867) (lf 7231817312605183361044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 828753601236353050) (lf 13221601413)) (node (lf 15235113123) (lf 105563585773596) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 1144034160575987784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129207851638955) (lf 7231799291609604079624) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 954848888546885639) (lf 7674737337554715590692) (lf 1433759)) (node (lf 59926672416805) (lf 1053936877918666796) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544200348022960848916) (lf 8486529211176512684116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023543) (lf 7305703361494888349704) (lf 2023543) (lf 2023543))) (node (node (lf 14563860629) (lf 1008911878707740736) (lf 936845486496284720) (lf 14563860629)) (node (lf 20669939748) (lf 1008911876090232886) (lf 20669939748) (lf 20669939748)) (node (lf 53332690034775) (lf 1103489669972656136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 8781343810401557757964) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 1144030862645379156) (lf 118761215295568) (lf 8117414155484147122316)) (node (lf 869299194305052832) (lf 1144019866924679232) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 59930162520133) (lf 1071947979034574886) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408183) (lf 738671709728833556) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 738678306798600224) (lf 9740205138888510980100)) (node (lf 1026915284114751620) (lf 1144000075715379228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 123159530176596) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538450182222) (lf 7674539163777948139528) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10805715085) (lf 1116978478823964700) (lf 792724800862027814) (lf 10805715085)) (node (lf 103915728511117) (lf 1053936877918814252) (lf 103915728511117) (lf 103915728511117)) (node (lf 65427317907479) (lf 1035951066443415638) (lf 65427317907479) (lf 65427317907479)) (node (lf 206716307161192) (lf 7305766411889671651336) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 828750302433935496) (lf 123151745351691) (lf 936857586492899398) (lf 828750302433935496)) (node (lf 12684976283) (lf 15301640246) (lf 12684976283) (lf 12684976283)) (node (lf 140202699612319) (lf 891789700288266252) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227925) (lf 7305658327697637818380) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 1008926172627337306) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 981890277923536960) (lf 14161633475) (lf 14161633475)) (node (lf 134155788124324) (lf 118760410144836) (lf 134155788124324) (lf 134155788124324)) (node (lf 3211591) (lf 972885281584218132) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 6494001593950499291158) (lf 1138823)) (node (lf 12953329823) (lf 1117019160754192486) (lf 12953329823) (lf 12953329823)) (node (lf 47834058006599) (lf 9371999937318829768768) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720617126) (lf 7010393326728413020168) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293082253) (lf 3416479) (lf 999917875270238240) (lf 95118293082253)) (node (lf 3288653833) (lf 1116978477548617756) (lf 3288653833) (lf 3288653833)) (node (lf 1513254010252492816) (lf 126458870415456) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 15973613744) (lf 7305649318299359805448) (lf 15973613744) (lf 15973613744))) (node (node (lf 12013723795) (lf 1105974) (lf 8191264187117543702566) (lf 12013723795)) (node (lf 16040468655) (lf 1026915279752052780) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350219) (lf 8634112174264247173210) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089087) (lf 972891877848776712) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 15033491552) (lf 936853183077679166) (lf 1286173)) (node (lf 69823350956079) (lf 1026940568519524406) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709890961569) (lf 1103472079396962336) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326241) (lf 7674755338759085572108) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 999881587628425238) (lf 1409392645)) (node (lf 2886000675) (lf 864776894657511452) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 1144030862041055304) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930564976683) (lf 7674512142180183867400) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81605370723245044590002182) (lf 9060401163) (lf 792723701350400036) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 9371981903129110954012) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916739) (lf 1053958868151484500) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 8191102041038283653128) (lf 2007251) (lf 2007251))) (node (node (lf 14295408773) (lf 136348770959414) (lf 891813893100847152) (lf 14295408773)) (node (lf 12953460911) (lf 8486529189186280128556) (lf 12953460911) (lf 12953460911)) (node (lf 6241869853) (lf 9150639028225121796196) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 666609717644263436) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 17046683659) (lf 8191264204709729747014) (lf 121506572230797)) (node (lf 175926222913568) (lf 1117021358502264886) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459491) (lf 118758262661156) (lf 7181459491) (lf 7181459491)) (node (lf 3457325) (lf 6051252713483388846100) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3359079) (lf 891813891624452122) (lf 1105927)) (node (lf 6778298403) (lf 8486367050803601473564) (lf 6778298403) (lf 6778298403)) (node (lf 129207314800843) (lf 1117015860944044104) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207784521898) (lf 972859992011096072) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187857) (lf 85767678558219) (lf 936838889426518052) (lf 1187857)) (node (lf 11068532859376786292772) (lf 105564659515436) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510599237829) (lf 9150621005030519259220) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147447) (lf 8191147077034557440008) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860617) (lf 1035933476472012864) (lf 882809992917844030) (lf 14563860617)) (node (lf 30239992635415) (lf 589878) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701903) (lf 134699302060040) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 828750301761896460) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 123154362794070) (lf 1071978764487688286) (lf 2214846487)) (node (lf 4765294659) (lf 123158187999296) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971941) (lf 134701986414640) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277119) (lf 7305658332095684329492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 3359091) (lf 7674593220167616217120) (lf 106507)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 136353669906516) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 6051252706886319079432) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456905) (lf 94567328710700) (lf 909828290939273254) (lf 11879456905)) (node (lf 846771849111306380) (lf 119858310889516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104419007622332438) (lf 1117018059967332438) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775325369) (lf 855758702970912776) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 972878685320429704) (lf 126453166161992) (lf 1071965575314260038) (lf 972878685320429704)) (node (lf 12013887643) (lf 17046683702) (lf 12013887643) (lf 12013887643)) (node (lf 9371954918371161129118) (lf 134699570495500) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227927) (lf 765688909446594572) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 1117012562409111563) (lf 12819095703) (lf 12819095703)) (node (lf 46734143692867) (lf 1116998268757917760) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616103) (lf 1103512763877933126) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408201) (lf 972886381095862292) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 118757188763668) (lf 548869)) (node (lf 53330676293663) (lf 1117015861950873696) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182403) (lf 8412724209487914467392) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214755541699262988326) (lf 122060287205470) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1269899) (lf 3375481) (lf 882806692772347936) (lf 1269899)) (node (lf 30239724199971) (lf 139648446742556) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040730831) (lf 15435874390) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 7010483398720960593928) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1071957877524906022) (lf 1204243)) (node (lf 4228259887) (lf 136350985551916) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007636) (lf 1144042956669141078) (lf 136354476007636) (lf 136354476007636)) (node (lf 1040507) (lf 972885280778911752) (lf 1040507) (lf 1040507))) (node (node (lf 10404368998033204142090) (lf 136348770959432) (lf 114361558171728) (lf 10404368998033204142090)) (node (lf 104465551409306) (lf 1053958868151468086) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332689952801) (lf 134702523645972) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 936849886958714892) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3490133) (lf 891813891356016662) (lf 1335435)) (node (lf 15100813469) (lf 1144042957541720170) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 15033172040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 8190984947447971807240) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 774704907479523466) (lf 3359103) (lf 7305658340891777351716) (lf 774704907479523466)) (node (lf 7046733833) (lf 8412724189696705167388) (lf 7046733833) (lf 7046733833)) (node (lf 123159329751184) (lf 128658162139236) (lf 123159329751184) (lf 123159329751184)) (node (lf 974931) (lf 738665112659066888) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 116557561364534) (lf 999890383721447462) (lf 1220629)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 9372063002007264231514) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902398014) (lf 1071975467697684488) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 51129505521685) (lf 15301959780) (lf 7674737355146901635140) (lf 51129505521685)) (node (lf 17114341567) (lf 1026943867054456886) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 1103496268653133856) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408169) (lf 999876090070286348) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 7231844337501482516506) (lf 4630814725)) (node (lf 11476967587) (lf 981870486713974812) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 136347495612488) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261609034) (lf 5903633718300100444168) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695889) (lf 864776894657298443) (lf 118759605174308) (lf 1695889)) (node (lf 15771984035) (lf 11543167020) (lf 15771984035) (lf 15771984035)) (node (lf 1744981) (lf 8486484175180238897236) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 7305676339897124077576) (lf 1859795) (lf 1859795))) (node (node (lf 47832447049751) (lf 12886007872) (lf 972881984928333872) (lf 47832447049751)) (node (lf 864788446912544912) (lf 9371999926323713490988) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853205) (lf 16443441275) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 6125012663782550487052) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 981901276328181844) (lf 118760544206918) (lf 121506840682637)) (node (lf 106115691323553) (lf 105558888218688) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 855775196920397862) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 7305631310497920057364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122439) (lf 3391851) (lf 8191210137324945391642) (lf 1122439)) (node (lf 827429) (lf 85767678918684) (lf 827429) (lf 827429)) (node (lf 1053962173196812426) (lf 1144039658134208584) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 6272586614173472079880) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 1026906486276390940) (lf 828755801064947750) (lf 2214731785)) (node (lf 103915728511147) (lf 8633941012189639344172) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834406036) (lf 1008926169741606998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 891813890416492552) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416360585) (lf 1138760) (lf 891820490707484740) (lf 12416360585)) (node (lf 11437512780695877238806) (lf 126450682888246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105785658223678075989245982) (lf 1103472078054785036) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162383) (lf 720652913172807692) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 128652189450326) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 139650862661696) (lf 13356277955) (lf 13356277955)) (node (lf 13134550210374361710628) (lf 134704134553680) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473729) (lf 792714905257377812) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 8191048005539336503318) (lf 548883)) (node (lf 10625612834976808796176) (lf 1144037459110920203) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125357547602052) (lf 8486529200181396406336) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805726941383) (lf 5534653800828964536328) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 24740957921293) (lf 3473785) (lf 101165808025632) (lf 24740957921293)) (node (lf 1035923583015338118) (lf 9150539909450900865052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 123159932829786) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 972865489569316872) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812127763) (lf 1053936877918584839) (lf 855775195645329446) (lf 1812127763)) (node (lf 7449468971) (lf 8412670155297269645356) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 8634085152666482901082) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007709) (lf 7674737322161552801800) (lf 1007709) (lf 1007709))) (node (node (lf 10537361555) (lf 14227767307) (lf 122058139566174) (lf 10537361555)) (node (lf 12953559213) (lf 123151745466422) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212121) (lf 118757188919316) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440925) (lf 7305766414088694906892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3424599) (lf 8191210135125922136086) (lf 1597603)) (node (lf 12953329809) (lf 94568469331996) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 16643981384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 5903624711100845686792) (lf 8121032805) (lf 8121032805))) (node (node (lf 385041) (lf 3473791) (lf 747687705076613156) (lf 385041)) (node (lf 1333122666856742920) (lf 9371954881531346681884) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 5704933443) (lf 136354877866086) (lf 5704933443) (lf 5704933443)) (node (lf 1007667) (lf 828753600028393480) (lf 1007667) (lf 1007667))) (node (node (lf 5704491029) (lf 119852807667723) (lf 999900283755282474) (lf 5704491029)) (node (lf 35737416622125) (lf 9150566939844758159404) (lf 35737416622125) (lf 35737416622125)) (node (lf 999920078253867162) (lf 9150621011627589025888) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204310257855) (lf 6124985642184786214924) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10478164980977407000588) (lf 15704342535) (lf 8191291225207982391364) (lf 10478164980977407000588)) (node (lf 17114325151) (lf 1144037459110920246) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 1103475378200330276) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 6125012668180596998164) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 720660609754202138) (lf 13221568645)) (node (lf 12013854883) (lf 1053928081825644572) (lf 12013854883) (lf 12013854883)) (node (lf 12101532530700077023240) (lf 1035947767908483144) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 131407411962059) (lf 6493929528659879837704) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302663) (lf 10470088732) (lf 8191210142822503530532) (lf 1302663)) (node (lf 26941055131661) (lf 1008900880973873196) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531274456545771588) (lf 8412724220483030745172) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2040053) (lf 828759097586614280) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 954868679756480523) (lf 8191246178216592326704) (lf 84023517546408279781031942)) (node (lf 417811) (lf 954868679756480566) (lf 417811) (lf 417811)) (node (lf 14832803997) (lf 738665113934135304) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 7305604284502109274124) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 1035944471856726100) (lf 1071965570348154950) (lf 8117288054694580748428)) (node (lf 106115288670369) (lf 1035933474257174592) (lf 106115288670369) (lf 106115288670369)) (node (lf 8634112179769926238370) (lf 118758396878886) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506485) (lf 828752501322055700) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3539307) (lf 6125057710773940551712) (lf 1122313)) (node (lf 125905692565637) (lf 1035913683047874588) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 1144050653250650184) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324271) (lf 7231817306008113594376) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5436088337) (lf 1053928084040663068) (lf 7305703377987562766374) (lf 5436088337)) (node (lf 103915460059277) (lf 94563771940908) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641470487) (lf 1117012562409111638) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783975) (lf 999900281473581064) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942537) (lf 119852807815179) (lf 999906881764573252) (lf 14563942537)) (node (lf 12819341483) (lf 704566) (lf 12819341483) (lf 12819341483)) (node (lf 140202833862863) (lf 1103486371706159116) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293455) (lf 6494001588452941152268) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 139646433148939) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 8486457142587358347328) (lf 13624729795) (lf 13624729795)) (node (lf 134155788370116) (lf 1103490773510832196) (lf 134155788370116) (lf 134155788370116)) (node (lf 3195205) (lf 101165002719252) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 828752501456273430) (lf 1204357)) (node (lf 10805829789) (lf 1117018059967332363) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 8634112159970596012096) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 6124949611188743929864) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887652997286160605194) (lf 3219847) (lf 8191246169420499304480) (lf 9887652997286160605194)) (node (lf 3288653861) (lf 1026906483659030556) (lf 3288653861) (lf 3288653861)) (node (lf 53331750412361) (lf 136354072559706) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040730801) (lf 6272631650169745866760) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013707411) (lf 105557411676171) (lf 972886382303821862) (lf 12013707411)) (node (lf 11879702699) (lf 9371900847131911159852) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825608357357895706) (lf 8634103167064992415834) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007229) (lf 8781541966586139164680) (lf 2007229) (lf 2007229))) (node (node (lf 14698143899) (lf 14630469639) (lf 972886383914434622) (lf 14698143899)) (node (lf 35738356211759) (lf 136347495612470) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025179297) (lf 1103489670912180246) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211553) (lf 7674737324360576057356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 891795196571336726) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 8633850931400998748188) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 1035944469373550664) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084387) (lf 7010429355525432049672) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 647179) (lf 105562176487435) (lf 7305703376888051138596) (lf 647179)) (node (lf 10994466657705893576714) (lf 9371972895929856196636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839151123) (lf 139654620758136) (lf 5839151123) (lf 5839151123)) (node (lf 13651140118577370775602) (lf 7453232278088559411208) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14295408787) (lf 123154631229494) (lf 909820590197129258) (lf 14295408787)) (node (lf 4362477585) (lf 8634085127377715462188) (lf 4362477585) (lf 4362477585)) (node (lf 1810525) (lf 9372063005305799114848) (lf 1810525) (lf 1810525)) (node (lf 140204243140798) (lf 7305577262904345001996) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 103914386186389) (lf 16644104312) (lf 1071975471724216388) (lf 103914386186389)) (node (lf 175926223028272) (lf 1144039658134208566) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1103492970386636836) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 7305604288900155785236) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 7453250302382673575962) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 7822284264148849655836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328513094792527882) (lf 1026943867054456904) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130857656139978) (lf 7305586267904576503816) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695903) (lf 954848891969896476) (lf 972886382169604132) (lf 1695903)) (node (lf 59926672416781) (lf 1116987273641377836) (lf 59926672416781) (lf 59926672416781)) (node (lf 1531274456545656852) (lf 8634103163766457532500) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 8523817079) (lf 7453277314084833198088) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416458903) (lf 1008911876090232843) (lf 999917876343980080) (lf 12416458903)) (node (lf 20669939732) (lf 1026926274868150326) (lf 20669939732) (lf 20669939732)) (node (lf 69825498701915) (lf 1103490769484300296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 6051252709085342334988) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615890572) (lf 1144030862041055243) (lf 999913473465630800) (lf 8117414157133615890572)) (node (lf 869299194036617376) (lf 116561118134336) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 59930162520101) (lf 1103489672254357546) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424567) (lf 6494001592850987663380) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731907717) (lf 3309935) (lf 6494001599448057430048) (lf 9731907717)) (node (lf 125355399856260) (lf 116558702215196) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 125358553464916) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 972862191034384392) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456909) (lf 1144000075715018763) (lf 855785095410728998) (lf 11879456909)) (node (lf 846773498580123812) (lf 1116987273641525292) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 65426780905495) (lf 1053965465221333078) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161192) (lf 7453340364479616499720) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 972865490509791368) (lf 125353386082376) (lf 118760544862278) (lf 972865490509791368)) (node (lf 12819259563) (lf 15435874358) (lf 12819259563) (lf 12819259563)) (node (lf 1144037465621479630) (lf 1103492968776024076) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277077) (lf 8191102043237306908684) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 1026940571136852058) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1008911876090413120) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 134703328591940) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 8191237155624174780436) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 828753600967917590) (lf 1204359)) (node (lf 15100813471) (lf 1144040758250029158) (lf 15100813471) (lf 15100813471)) (node (lf 56630151028807) (lf 9372062987713613070400) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 7231754255613330292744) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 3441021) (lf 999887085186564128) (lf 95118293049477)) (node (lf 7046832167) (lf 8265123215508996046876) (lf 7046832167) (lf 7046832167)) (node (lf 1513262256791076880) (lf 128657893703776) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15973613744) (lf 7453223270889304653832) (lf 15973613744) (lf 15973613744))) (node (node (lf 14161207443) (lf 442379) (lf 972891879862042662) (lf 14161207443)) (node (lf 11745452199) (lf 1035922479141011500) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350171) (lf 9150621008329054142554) (lf 122610379350171) (lf 122610379350171)) (node (lf 69826975227999) (lf 8191291192222633558024) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 18143888236565) (lf 15033171979) (lf 999917877283504190) (lf 18143888236565)) (node (lf 11732696719620923834398) (lf 1035947767908483126) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709890896033) (lf 747685507328426016) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359011) (lf 8191264172823892541452) (lf 3359011) (lf 3359011)))) (node (node (node (lf 2483134469) (lf 3244383) (lf 6051252716781923729434) (lf 2483134469)) (node (lf 3422871587) (lf 85766739247132) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 119852807929928) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076801099) (lf 972858892499451912) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187979) (lf 126452897726475) (lf 8781442902787499622436) (lf 1187979)) (node (lf 11611234467) (lf 9150638988642703196188) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 1117009263874195540) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 747672311913824264) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 139647037456438) (lf 936849889374634032) (lf 117108525670533)) (node (lf 106114751766673) (lf 8634103141776224976940) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321749) (lf 9371999957110039068772) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 6124994649384040972300) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 116557292945492) (lf 909835983359918150) (lf 88521223348365)) (node (lf 106115691421873) (lf 1144042956669141046) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 1103503965503078436) (lf 15504023779) (lf 15504023779)) (node (lf 3506477) (lf 6125039689778361270292) (lf 3506477) (lf 3506477)))) (node (node (node (lf 73735) (lf 3408231) (lf 118759605092378) (lf 73735)) (node (lf 6778298403) (lf 8633941003393546321948) (lf 6778298403) (lf 6778298403)) (node (lf 129207314768067) (lf 1144037459110920264) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 8191029983444245594120) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1140957193) (lf 981870486713761803) (lf 999917875538673700) (lf 1140957193)) (node (lf 11068532859376786292748) (lf 864785692227010604) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510599237781) (lf 9371981933915436531796) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800679) (lf 792708308187611144) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139159) (lf 1035933476740448320) (lf 891817192172601406) (lf 14564139159)) (node (lf 34638307581975) (lf 116553870278710) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701855) (lf 74775045931016) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244301) (lf 7231844329804901122060) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 123151745466379) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 125357211287616) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 134702926594110) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 972868788909555732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 221195) (lf 3391859) (lf 8191102054232423186464) (lf 221195)) (node (lf 3691307043) (lf 125354795368476) (lf 3691307043) (lf 3691307043)) (node (lf 7449862223) (lf 139652204838996) (lf 7449862223) (lf 7449862223)) (node (lf 17114718443) (lf 6125039683181291503624) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026940553) (lf 11543085067) (lf 936849888703545382) (lf 14026940553)) (node (lf 846773498580074636) (lf 123156845821996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 136904298930389) (lf 1144039658134208598) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708437720) (lf 8781505937789120135176) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 972878685320413320) (lf 128652189450312) (lf 936859785516154954) (lf 972878685320413320)) (node (lf 104466222563498) (lf 981901273039798326) (lf 104466222563498) (lf 104466222563498)) (node (lf 1144037465621381278) (lf 1103512759985618956) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277079) (lf 7305703363693911605260) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 1117012563684425818) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 8265123235300205346880) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 118760812798026) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424585) (lf 8191246162823429537812) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p37382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc27e4c7cd0f7b21ec3de41cf871e0bda0e6c1cf0e32073279ccfc90342067c79c4fc99ec6068c7e44789810207943c48182a5a7079496d92d3041d4b6e0f2806306be4b6a90ac59924294cf6408849e86730c1c19c443580da10d23c4c78905711ece33f87388f131ecc3c4533b8ab62c62407c7df101d4b263ad8783912a1e0a3d1c01125921e8a99cc10902914cde04381fb26494cd608a8030a667099c8f8533183e2036a997c02f08254cb606180c70b014cae37191f2a6530c8c34a451180ce013403c450d8a2214348f9476d890a1a7205ec76d01794c9e082848301b54c96082848501b54a9e95380948eef21d43bb5323876a083a990c7f30ea14c7e3c287f4a63b3494687855b19d94c6e40884a0a5371fd4403c897100d1fde044831701b51dae1a180da8ecf02f494d814a800f02f43b3876b112a22143a887f700ea001c2134469811611a298cc06b0632036a98bc4450935053e0f2807f029d4c0e02f9302a62b0ed45295313890a1602988c4930b01053e087835f029d4c3e31f91f2a61b1ba48f9530b806a02523b7c0bd0ede210443b867aa613017c21f8428a60f0c8c30d8694a60b16842535303800e01d23b8c77101794c0602f814aa5ff0ecc1a352fd8b0e482a97dc75510294be63b380bc90ff227443f86b6a5ef0f9c270840ca5eb0d041ea52f38b06129a978c05f0076111c03a52ef8b0e12823eec8750fb94bb63be8786a527004405e92930e791ed642087b4a5d70c7434a47f1910a1fc2974c24705f51fee3ef87faa54f4a9c05e52e780a60bb4972c24704e11da63b480bca52b02f494a8182a41702f4250920b0ecd4b8e18e8698a5c34b2c1de52df80be037c048807525bb1d543af52db821e052296cc5390966155428a528580d64a1215bc081056d4b5e19983bca5ab017c07381dd041e0524969c77d0f311ece43a87b2a5a30d0413852cf90361f7c3b2442d80da120c1f3842ca59b03dc1798346a553021407b82f325514b2e44587e4a59321043a2428d86320a3237bc6f7258f1c4c444889d11354b163e687a990f61ea2942c319250948f691e858aa5871b5c37b52c1915620d644e8834a57f1b7437b8363053e0eda95ec32b2577199c34d488b911a222a95cc76f01794ade418884d1161208644e88208e4f1b842ad87268e931d2438952b58c4247c2453c8a9114e49e2959c4ad23e54ac624380da8f5b22543d647a1910a1e82957c7990eab22143aa414f80c202f494d814e88cb022c23252ad86aa4aae93b86f6814b0214052475d912e1d728f9c6b70e2647cc43e474f8e9e1c9a945c6b725162142954c05301411ebe44b87aea54f1d9c44a875aa54b28d41348ab0a5471dac05e52a1910a1fda94fc3e309e610aa94ec08b0902036a3a1c74301791df6442877ca5371df4442876a8e871d0c3b647c5817a1dbc19c87478e8e1f123bcc8950ef14a2605e92890ea14a66192929780d60a323bfc8750f111d0e3a1877f0291028e04280a28f0b225c3c247f3912a1fca94ac7852527225c3b452918f1221d4405528f8f2a0842946c0c3068d4a2e454887c90cf2274433427b81de083a139c273003209ea944c8950ecd4a1e0358325250b091414651ed8dae1c948f686f4a50701b41f38430a503006c93fc02f04e149f6027920291331b7c392874f914e1d3c3ecc8990e251d36342873484a31d343ec424f849e094436647038a061b3c1b58702a4f71b6431386f4a4f31b5c932527791121f2644e87c88e97222c3a587e5076d49d619583b6a4e7040c11b52718dca108427c526fa43e00c2936c24700a609d2935c6e30e4d1f863f087d391521f4a934c821113a211a933c20b0771499638387268f971f2c1dc874b0fc9498e45388a90f8d49861ab92218e2648843e5525f892a1a6292ec4212391496e1a5828506c5220644086b6904722344114833906622a43c552598dd61cd292bc8a91065495608083468dff1b3c37f52538d6e20dc4468880a4a313e440f882b915220aa927c38107060d44164524d911a1f2a925c3d524930d1419e80da8b9f00ac01685cea48f095419182c8a48b0e4438d5243863e0b22920c6f5247f162491ec88b111a21222f7c6d10bdd48ee371839b06c548e625584cea46f005c016840ca46b09241238384a4670e041c28089048e0c841645231874e0e02904c3ef241148be63e862f18ed48b678e843d1e211f6e1c583848f87030c0638578873f0c1c19c839f0f8622543ed522b871e1c6a914c06d0859489e43a877ea44b03340698030a4471c4c42a9221911a227a90fc24904961b3290ec06d091210b290dc6eb0aed486634c86a1063a485e24980daa42b1214909c1f50af14846236849e8e0b1b3c382520f81aa08da906c06701fa01e2905c89510214826045848908c1481e2cf871aa40b164438d51fd81160fa48fe457b890610be03683e7085d15de2bd80d70aed480e03380ff00f148060fa8599090a15f28ffc067090610ba8fec48108c147ee241842ca3f31c4c1db889b113a1f8a3a4c89f0e961f2c44d8749111247928fbc51323eb1c4c41991f3915222628f8c6f70bca47be4448853913a214a8f6c88723d722a445341238246066a8f4c6dd0df1479e25e84bf0061479637c86a906a90a56126831f0529478e29c870b0aaa12cc28951e1850a0ab28efc4210895) (ReplayFast.packedGroup 6 0x192a1f5c6c70be217bc02d83eb081950de16187daa86b50842685433871a1c6aa18c5c10cad50be35f871aa85b08b41e9542b872a0e02a14c5492845509e410855b108e1622a12c3fb09c9508e0c9852e8a2f155c28b5421904e224437c541f90461342a0ec6d70df1506e44486f8a833222c26886a70df1505e2e285c300614fb62a093eca82b12ec296476b86761daaa09c38b0e354f7e29d93dea8231a3434580db043612942d3540f8d1a036a115d2cb0771086e115821b01b5503628085a2a81704ec2735409825e06baa03c86b103950161618658a80705ac0e854018e261a8c37c53ff8b8217c29fec2c306fd4fee1d393f6a7f30d0434e53f78cfe1cd29fac24705914fce041808127c14fc696386f8a7df1cbc1c053ed80fe01f49f5c20b03594fa696c93e5106d4f9e10183d2a7cb222c37c53e3890a129406d53e18b62192a9efc4ad0a314f76041847910094f6e04280f501b54f6600b8270a7070f9c9145067841e4e0c048502f80aa028a807c05704ed403680681e3205d4036807900d03d6419a807c1e903ca07b4807539582064e52817c1e703ca40ba9ebc03d00c203849ea88950ef21d6a9eac1a501214f4e3688276a7a3171c32b53cf8a9a075a9e6c03b087610a4990d32100e94f2e043856f0ad6036c00f819aa793149c09153c781224e0c10853c583d20d7c0a453c381ca010404a533f80aa02928e8c5cd267d46f6242857ea37746f4238847b237546f68e8846f23791836306860f0d994f0617a871aa77f153c38d43f387e60fc4366529581020c3494a53bda5a610321e6c3cd0e354eee2418434a7731a2c39953b7863604041e38346a76b1dfc3b08092a76711c44025221a4420d629d8c3c90e354e8601a844527414ebe03a93ad8eb2206c25053ab8fc20eda9d4c6910e654a3e3bc928ea74f17042f753a58cfe196a9d1c31d068d4cc60349330a7434ddc03a539f861e4a8a9cec0d9094d4e6e0809207094d4e662848188a72b166411b47ad8026028a15cc30d0f061eb49ca800d05714e5e02880a2a72b07940c153938f0a1e5c107539187260bf29c7c3a501b54e3618d820126494e2e1009216a7130f7421353878d02036a089c11302a14d160fe806926894e16108809327071d743cb5381891e10d290bc329242d4dfe2478432a6fb170432e537b8eea1d7a9bcc3e7091e48a29bbc7530eba024a97bc05925ed4dd61aa87c90fc60eda9b9c14b26e3489c3a0536f8906129a9b6c3e708194dae017840ea6d31b3c38d5367900a4a3a9b2d23504e14d8e0ce8140a6c3052c97681848eef04cc3bb8740a6bf0084138535d80a6028a9add21f04f14d66248842ea6af1d143e353558092028a9a9c7eb0e254d46398832907614d3e91185e8a69b03d4052534b90621ada99cc053264f03e40515317821e076c985c75b26131e0c0c1530181f2029297cc3e708214bbe38992df8fd60ee20e2c1c5038e1c6a969c3ed07d61b32953c1e710094a7e239849ca4d7067405151ed8fa61f1a454c88310961622452c3b525a5228e08184a6914301f4953474f8e0e1d3a3c4c30d0f11227e0759316913b11c4977414f8622053a44dc477253d225e03e92de912b077499c488d80da4c9a442c1dd26012206237930890fb01f4985487b80ae09c243cc70723d921de383926a80eb017c03a464d8e121932325c7090c95192638486488c8f1c24323451b8e16146a28bc70b0a2d144e3858512830701fc0c1409580fa025204cc07d0131061603f8184831301fc0c4442980ca10a2048c07d0121115e0418456884f0194213442b80ca10aa0c3c07f030d0a2e031828a829701840a5414d80c205320a4c061029111560418454812701f4049409780fa025a15cc0810571116604184588e471c1c39145198e16146228ac70b0a291c9638387248e531c1c3944875911a2202430c88d10c120be446882e8fff22343ff47d7911a1f5a42ac88d10a9213644e887c8f7322743dc478d913a1e3239fc8850e7d1dd64428774900b225497c473b912a1cea3f6c89510091fae3f687ea8fa31fb43e847c18fda1f023d5c7ed0f551e4e3f6879290972134425483b909a20ea418c84d1061209e4268826900721344014791909a1e42435c87b10d5218e43d8862900321ec400485790f6215a3a2c8a90e89090e454824290cb22a4432485d915221723efc7df10f1210e3ef884290371f7c40d4841908221da25cc87509711e6e43a879a8e7b225c39e47ef912e1fba389c8a50e25220e451871290fb226c389481d91421c4a3cfc89f0e251ade44186b68e8b21f435b44b9903a12e2121c79f048500463a280108e831d04008473f8e7e004239ec73d00211cee39d8010a683076c9a0428d80d60a3296cc70b25b11c9e3838726a48f022492352438112490a8fdc06d23f5118604584608153021405445f18da217c2231c08b08c5119e0458466852301ac148428f80d60a3a149c06b05250b2604482c889cf1b4c273415180d20542050c0850141029e04280a68beb1b442fa45f38da217ca276c6d309d913a636984e889cb1b4c27244eb8da613aa03cc06700f11c0636787008247021c091419b810e066a218c06d086110ce0368432a6931bb437f521d87de48729a3c04d24190a560358294a68b0ca49585343859609c29a0c07f0216067c0c1533f8b96)) (q (ReplayFast.packedGroup 6 0x212c2c485370a7e14e42a089c32846235aad4c39b0afe458aad3c34b0dc621dc45588ad0f921f5c1aa836305320a6c77e55a5873621dcad1c3b72b431fac459559f852e3b7aacec54903260742acdc6610e1247caaccc71b0a9e1032acbc06d00d61104acac2a12229564e14f8e98ab2339fc14f8e82ab1f0a841549076a0ff41fc74882a1213d56361728346ab170e241ea4fe78a921c6a719cfe71c660a847eb558986be4f5a854d0a905423a82ac2d12105324372ac1c29d053242d2abec6eb0e02140c375806d00d60dac0b581712b0655f4424c06b00ce56144bd8a05139a279449c853f09561ba42c488471092208441784cf09f210e421d8ebeab0b01b403580692b0a25ac4ee88bd137e24a44a8862b0a7e1b9c1a590812042446c7f18589041a081c084841f10921d9c3eb839706c55616ac3897312d214fcac28588ab0f01b4035862b0842446aac2c4ab108e21243e48821105e133c93883fb12320d2c1aa897784b2099c2fa8976ab0755fcabc9581850a55ce48c8933125255cc491557f80da01acabec6850c3955ee14c8f20aaf328144e6893912ba14fc1a58589108e212442787c9105e1fac1aa8297076e279425586e906be13eaabbc06d00d655d62df861aa6971b949a59270aae714fc25592710b1220ac422557181a60304253556f8a461182a73c71729cd4c0e3ab87f9087e4c0c21346558ca6195430a556787160e02964c0e503ce068c28780932592559aab6c54f09c955ae2488434a10b421414e9080aad30fa423055678216068c0c25565849e4a5aab1c50f03115586040807f1d920dec73a52b980c207ac95c555f87ee1b32aaec059081d047e08f8150a6c3078c087819f26c1556e0798078aab308ac37d55578d9a5556246864f07ee118aaa9c81d10d6191a2e9c7c70fa21d1444985d30de955460348067046605daaa7c88910a6178a0d6c833035955361c4871aaa971a14aa4c6ef0e65551e36c86f4aa8b12f4207554387fe55062d885e2a9eb1a9c35494f4aa7f15342d3553d83e65262a9dc6b1099617a2a39c53f28e554e62df85eea8b717c42f7805b28b554de29c85570a2554d6332826306660b8aa99c39b077154c62809444aa5f0154054552d9d5e43e421d90faaa57439c87e8643220d54a61429104aa4f1e7c9268354aa4b15049f85523a2623e341679144aa43022c04486c10cb9547e37385b723e51d36377874c93e316bc8f949e193b627842ab89f0aa3b1bac380551b8dda1c02a8cc0cb2a2f009c94b549ba936162aa8ac6b7104e133aa89c08b0112198c33288ef26fa239aa88c5790e713ece7e18fb303423cd27adc5451eb5543e1ab87d111261be2a86c53d1335542e04280150112009ca84c27705f9541e042808905f554162f2950390ae1f32a80c38f010a02241a082faa9ff0d2c1ab54f98722021404394f8a9fb049c0ea54fb9f7a068479650e99d560a9c87454638c5218bc5084fc1a8c61c4a7d8c5b10bc93d6e04580870ad614c2798c0891f623cc40d081a31f813cc67d8808501123cc40cf8f5aa9f3153411681d2a83314fc441879f104e5062a71c08b0112198c33294e2a9ef12b426854ef8116021c2a394eea9eb1344a79c35729e31f4441454ef897614caa76c015004e09c2a75c0c9004a0542a74c085010e41047d781a51e8d539e9e982fca087207442b85e29f63021404480871e92410c0d28fb0a9cb00540138276a80f501c32454e393664df44d354e1811602249d254df8dba0d9437c8251112553762ab8514a5bb00d403a92dd10f9536e11283d2a9b30214043854d29af089c0e954d590ea22b2a0fd41f0f3d534ea2884ce9ecb068c7b254cd86325332a68c7c9109a0b641ad48998e0e198c3348898a99f1b3412a8384a99b091414754cba6020e4c05154c980c608ec39d54c782020f3c1a354c5810611dc40254c385524412a60c31103da4a8aa5fc0e301da384aa5ec0f705d20292a5dc6df0e4952e608094b783e6036aa5ac101296707d406d54b1a2da11148c254af892210caa56cf8d007a3fba453c8a7110d52ae8928601238d52a68f786f4a94f16c42f454a5a932036c0438384934725941ff89a2a6434b1c8f452c1a642109a32fd2c10a290da6230865e86c30d843548368a947143c22a54a183c6043c0c1549f86360d1aa4ed2fb0939526e4258882a933022419080daa92f15240ea41c78b26071c11b54958e7a1d4aa49c7e307711d9e0308766a5db078c0c192ed0295524611e82b6a91f016c018548d88fa17ec214548b83ee046c0a8546589125192a44c6a50e45521e07b80a4a90b49343f25483915616dc43f547da8fa0f62a40d1eb0e4551fe2828704a7cf0e549f3547da71a16aaa3dc5af0bc951e625584d0a8e712aca3954778ab61c9c2c59475909622c2a39c72709a2208c45654718a961c6aa37c54b09c951b62f783fb099d51ae1ca83d2a8d30c841d8546789761392a32c3ef0869518e3c981aea8c32154434545f8d9e10561c9871a8817102c00d8414a8bb016c20a545b87d21032a2cc6ff28af1b042f854558696514e3e88354a8a3209c441544f84061692a26c34b0736512e1db923b052e0d52a24c557288f14e42c554458a8e12ec27353f38cc24fcaa21c5610a35510625d84eaa87f064c0ea543d8ab6162aa1dc34b07360d92a1cc81d10d6) (q (ReplayFast.packedGroup 6 0x3ffc7fd959b889240027ffcf611c5e01b47ff80d3019e40047fe8595028e281c313861d140938be06980c11c5e10fc2209007200a4024ac3c595094d5606011801326f714042064241848208fc3a24e2f80ce38d49bd8e2f02e238fa9bdc0671c8201a410181772b0216549bd558180ce55c49bdc9431c793d8606980c100ce160c24c8f6126f6129c71e537b8b064deaabfc7cd0f520abaabec4391e0955e62d886610bc955ce2df85f0a903567c75f537b81a603047b084a726f5200e4018890a6f712640338f1d00ce12648a7c16b1dd543668a791d89ec343647b0849901a60304036937b02d64f3625391c0a6f7110486c8f610932034c060816b094e475286cc49901a6030486c8441094e40129b0c7c906b5453e06980cf0c394366036806b1fba0a84800461d9c2615fa30cc61d0d821862824c1dd20813d8624c80d301823d842538fea9ec33d840b2849901a603048245097a2ee11048c64f6180d2019c7b0817ca093129c8c24f61828e141c2708f609f333e64223843b22f53e668b3844122e13d8603684992ae2398e8ba8e2d887645aa4dbc2f104e125ae036806b21f60a848bd48bf89c2141a24cc49900da22fc033867b9dce112433d49478266131c283467b80da45ea24cc8bf00da01a433d8449206e22fc33d8e2d089201b424c90008f5b03043d64499828e126445f867b1cc6141c2638171018201b400980370212251c84b81dd12d63e64935806b00da446401b80d102661dd43cc820f05320a741d990d9259a453a4b5c1a512d5251e33d8147117e38b473185070892034c06785790976151c27589470046004c6ac840e928f151c36989b70df62244425838d119e15042c5820b2a9a251a793cf272092068c7b04f27834a067c7a74e63889201b48e34e2d8cf6112445f806d02d6471a6acc6d10e3526a636b87228cf722fc033806d1e2622ec0358eb51ab201a472b84970932034c067805d00463c440b581711c763a2c08481dd135215e42bf85090e3a38b43a187690ee20d741af88070fbe3bd43988f170cf219ec31a85b7269612d422a84631e1938b6035806d00ce3ad418983111e2e1cc477a49a980ce01b40348e5703ba04240358eb501a6033c3b3831306160c4478b8ec71dea1cc42be850906f64d8473848bf887e10f424b849900ce28947788067087a01ac21f8ebf11723c9406980cf0afe05ac0b88e43109204240ee8e13117e3bf43988f2b0c0226a245fc05d06be0c443a188bd084222fa709c6ef2afd353e1f18454931322244bdc7c906a925de4b98e2f1c1a0684716497392e6384c0d18e6292e706940cf8e1092d7024c4b4d37b026522f645e876692bb44a4773494d80da019c773843d1de1250e03680671c8610f471d49339042246642388e98a7e162a45cc06d00d2019c730843d1cad212603680671d2610f474541479092051c51288b911d2246248eca051266561a48cc993123a55fc4d482852b0d22e6424814712ba28920a3cf2701a6034406781472a3a0ec44c489192b52250a155c20302e9051e793894d10921bf4281894312e625a448c896b0a7e0d2c255948112ee0d543e788271096133c2c587c701de0d2c1aa87cd0f521ba445c806d00d6019c02e801300421f4c41584f909f611bc0a383dd055625ec9e6861b2aee16b413b8d4f0e890aae1428363072e0ed440291e105561d44978548192d212ac374834b0a7e22e402e802300260fec20884cf2aee207c414882112f61f4c41587d1108e0a1427c84fb06aa0d5c2c5836308de108c0a381450086096c077839725254dd61c6959c9e4f0dac42487010dda23a4512897b2b5601ac7939102a3bb00ec03a84050fde1d4a8e6c4ab24e1458e1c7834107b144a621f844522cd3c9e2ff918e944b01b403389c32396112478949c3887e10f4794494d9386253250fc34b26e928661ee93cc941b01b403580671d6a27b685382a321dd25569ab83549093255442489c293ab0a5c14c8eda939b540c1aa49c391d21bfa4dfc06d00ce3c9c3008f1092bb034c067857e91d3034c06788e892ab21244a6c06b224624fc15091d888071fbc201493392660a14502493f80ce3c8a49cc929053a0a641af835d26e9248e37586fe91d31bac2bf48c99192449c88c85fb2251232646491cb0bfa4732464c5ff0c024772424d57d01a2033c036806b0a0623241b586fd02d605c41d888e91246212430e89390cce27b44ee86e3127d2126abc884892731ba4036806b2aee186c30e85ad0b8e199c49c8a0d13aa2864512853f09560d2cacd493980ce24fc49c8954927f019c39188b11096162429f894d12730e6cad3492380da01ac4998923125224fc49c853f0dc218742c4866729022112474c5f72b022122464c5032a362324ab98938919355f4a8d80cf01a615fc28180d12b5623241d8916311d225743738421137d25764c4839b128523a64ae839b143d2326067957d01a615fcad585030e021b5437689c3137e23242108a05139a14fc2c48389108e0f4c410822528f204bc47448c98a0625a44b9853f0b120e2442383d310420894a3c812f119126fe06780d30afe01ac4f689dd13ca26fc29f8589108a47ac39186010bf6449a4e1c0cf01a615fc1ca95ad2b5e10844f689c313b956be50f89c3140956b64c489c312e556ae036917893871b5436192651162) (ReplayFast.packedGroup 6 0x355c10881a521af56cc710491d8b06019c03680691cae0774084814b0efa1e64060801301de24727fec06700da01a472b82ab1dce11347ef8e8b03ba04240a5877d0f3255c478780ef200608440ce81a51ffa3882801c58709313ff6033806d0182004c05082cb20063ff4763500380ce01b40348e5703ba04240a5877b0f5e01ac75a830b29213ff60608013014201ac03680671d6a3fd41748e9d1ff30a5c76a4fe5834a3f927fac0c100260bb40504ff3810208f439e4fe581c2024a7efc06d00ce05c4788444d80ce01b42268f109f3304cc3ba87869cab008c009854b0819281e02292c8889b113450385011ca93a3e0d293849cab008c009840d1c3d281e226858300ce01b40348e571aae0aac09380230026281c74581dd1caa166c280840d2b663c047108045034a03849c24e55940e019c0348176940f019c03685a11e212476108819d034a028c710444d81a60304253844c89eb1a5c30c444d80ce01b47738f1102e23a2c01180131e1e39542c3844d0dfa140c70f84112aee2472226c06700da3c3c77380691cae3c440b88e8b1caa161c27a8a07089a0fec70f444d8c66113272ac06d00ce3c44155812701a6033c7898147093215fc2bc8507140e12ec2a386db09d60fec22686271c262812226c6f51006113271ec06d00ce3a2474684371d15387e03680671c3e3c0478784431e29387e7158f0b086e3c824dfc4371d71250e71184371c3d22fe76984371db10aae45f82ab00da019c4a195af1dcd250e45f89bf00da019c4a1816b1c7538e603480671caa10dc72d4e2b887a55f24a1c2ab117e26fc71580670872250a715c06702d6390a4a1c16b1c7122fe4a18447117e38ac747806d200138ae155806d1f3127a61698094928722fc15589bf00da459c0b58ff2917f110421d82ab137e01b47cc816b1ff10aae4df88bf01a603040118013055610342708943087e11048028501094d250e03380230026103427080d3018201a471589431c8613cc71e84a709fe18cc4f44fc380d2019c0f081eb1c8d3a1606880c127624f041a342ab80da3a141558ffb00da019cacd8e3a9ec3206c24f42ab85563a3e0b589be9d0b26fc731d5812ae139461c6819a8557008c00982ab081919ee3e8835a855719ec4df84e105563f0c2d09570855701a403382aa8cf7019c33d8e511dd611048c34e51917e19ec7478067137e154c21f8e3502ca3a142c385a700ce01a47318e508cf701b48ba806700da19ea747c9bf1c5f008c00984dd081926fe4df8023003e004c4f2854d0a9610340a08e2e9c7f1b6c37c49e5aae22792717c06d00ce38fc7fe843b1fe92796036893f2b3d26fe45f8553137e2794ad690031ec238bc2d181631d1d3d867b0806d1ffd3d86035843f223e0a748a949e5917e26fc4f2914f2ae23d8486b829d1fc93d862a9806b1ec23f7aacec6f524ee0d5a8a7c9e5137e01ac8a0d101053a45024f2c0671dda55c445f89e521af154c7b043cb8e360f2c2d249bf80ce26fc71f89bf21ae110480350d780da3ff2801c06d13ca3ff421f900293cb019c71f49bf917e154c010914f137e56b42d195b502c627947478e2e93cb56e4036959d0532435a4dfc06d137e425c2a980d30182058c2d284a6937f01b403386971e2201ac036861900d2019c72e8ebb137e13cc4f2514f80ce453cade8d510e3556f60369096ab5b01b4ad69177230b10fc8c2514fa29e22fa49fd5b9127d56ee8d48447238d56de21d84412369453e2a9806d02c61694ab8959f2b723a3e03480671d1e3c7472e85871cc713cc4ee4e2f80da019c788493f80da019c9168f24917f38bc45f8e63127e56dcade843f0876453cadd84410e3601ac01095b521c256fe14c9124a29f453c8d98591235956f6731893f2b6e11040359159a24a0a748ac55bba9ee37caadcc441087e4752adbce63127e01b403591170542471aadac2f110f556c6195829d141924fe73188bf1c5e01b4033893f1e2256b40338f1d086e56c478348a7914e4b0aad8d14f02c616aaad6c0671dd924fe45f8e63127e01a4033859902fa22fc731893f00ce3c942c895b50716019c6ad80d1018256dcad683472b6156de0358067053e3aeaadac0671ab61c6aad9c0c10026532c38d55b180ce3b6aad6c067240a0f2476d55a7a55653faa7bc02300261b4c3688410a29f008c00984e308193d860b185a49cc722fc71780671cc63d842ca816b1ddd3d8671788bf1cc653dc8a7816b0a0210dc0338f611dc94cf6402933ca29f38bc7318067229d268e4d1898ca9ef398cad68e2ea79b14eca7b4e63917e38bc9e6843b088a0fec0368e630b2a569a731c06d02d6398a9e6c8bf1c5e01b49e6859502d614047b0912922d5569e0b59178a79b14047b0816b22dd3d860118013081922fe71793cd1ec2569c0a38067117e05acad7cef108723b92ad3c14700da05ac45f8f98a1b30a648624f61a79a3d84ad784412b4e436450255af9ec2051c50380672b5e28143138f24ab5f034c067861d127d569e21089dca79b56bc71793cd2b4e01b40b58f98ab5f38bc9e695ad80da019c0b58ee6a79b01b40338f112b4e034c060806d235211149e655a7ab4e38baad5c8892b531f24a7f55a781a60304253802300261034270806d2b3f019c7ff8f10ab3b01b403591169fff470422491c69c5f01b40338e2f1c76)))) (q (q (ReplayFast.packedGroup 6 0x1cf60608013299622fa05dc1dd00d6019c7598ed31e120c1407684f308f61d9a05cc59b0e3502c6084806700ba235c1ee84390e7a02ec05c80b112a225ac4b989431d2525ce0338ede92d7019c77e494381a603041da894291af042406980c100d6019c02e8eb31d123b4c779830503ba03b41da896a8e7b0424035806700ba011446b8e7f1d063a1c18281e9278a0d7c3a1877b297e1cf47f9823b1d024b9c73e48d7808a0424035806700ba077446b8ed11d5a4f141af83110ef61d0c39e8ff301c208ec7618e1b25ce3a6246bc1dd008a042406980c100d6019c02e80ed11ae3ac41da830712d725444a1d2f30429235e07681dd00ba0c1446b92a2927307740768766917f0dc445f48cf84e217ca45fc12700ce25cc0e688ce916f030400994ca883b210c1fe8067116e107403e807f128606ec73a84371cdd107645b83fd108624e40338929117e0c1400f88f102e238f407681dd0556042402e841d12d63c144df83dd008a3fca4dfc06700ba3c1476483dd008a1cf411d8ea105d63f7a45bc3fd108624e40338929117e0c1400f88f102e238f407681dd0556042402e896b1e0a0f7402289bf116e254420e820f1fe61cf40ce81a51d9208ec4a18ff51d4122de033808100fe22dc7648e7506f60f524dfc939060a03b403383b51df255840338f05008a0f740ee89390212017420e875d1fe61cf4764823b1d423f949738942883b1dec20e876892d70ff4421893900ce24a445f8305003e23c40b88e3d01da077415581090182004c21b8a0d137e0ed4779896b042206740d280a3128526fe18280ed03ba019c02e82150f3225443be808100fe4f147628e6f06f63bca4b5c1dd0212019c02e8951010201fc762837b1cdd251e08488050ee6251a4a8c7990f2a1df4402841d883a052a4a6c1a5127f0384833492987fa210c478801f1252387a49cc06b00ce26fc759492981a60304494806712721c6c033893907163e3a49ccd5d0872355248ec0671d1210e474948439086007c731891d07fa110421d801f11e205c484949298b36129a48ec84307fa110421d82ab003e034c06084a701ce042401180130b061654280891d081a077408489390efa1e6410881a51f2924762c181dd01ce03040098929123a24e622691b8925353dc4b5491d8efa1e64935821090870ff4220843f0556007c478817100d62474494893f224224e414e843b087e210c220915505e63e3a49fc43f088224e47d28441087e01ac89081a500fa039c01b805d0026008449f877b0eba4d0c048493f83ba039c01b8109112a2214140827f083210749494939888210fc0359584925310fc220909a923b007c71783fd087610fc22091b0908753dc6f84781898a1b3200fc3fd127e0aac093806900ce007c0bb4565834a067c7a9401f8556049c4f295510b32160c1fe801f021215941fe844123b1159606880cf00d607ac23d84f3089a25443c088431252159438e839b076224e488548db8d861bfa00fc2ab024e01a4033817707fa24fc1fe82ab01a6030400f84a68ac70ef42c6884b0fd1007e08480cf0182019c00f80130b06166479181eb08f613cc2268781044e210c46d85630a12066c73b81a301463892478c8f100ce24744a68eea92d7034c0608013094e532c72a871a91e30ff4220843f01a603040369097230e4c14478491d91e2034c060930500ce0aac093806902f511360f584f302950ff64b5844d00da24741fe80d3018245ec224930522e925ae1558069123a019c093817a923b0ff422682ab00da24744b5914d12d61134036806b053a445a6bac2d3012125ae0b883fc923b24744b54d739ae6111422391c49ae7469c22491aa92d701b409380d30182008c00981711ffe56ec253939b081a103c2cf84e70d8e17c41788fde923b01b4a7b8dfb0f5b111c6f743fd889a0ff4036806b20f60a8484c43fd87fa28342268449088a1eb415580e7006e01b40118013123a04240ee82110f321dd409984c712d528362c1900292d710348d5491d80da01a481b43fd87fa1134036959723891eb61fe844d055601b4035819d034a1eb488a8f97123a4aa414c90d4923b01b40359115053a452a3d6c2ab033a113422481a500da1eb47cd48f18556049c034806702e906ee060801303760e2c05043fd87fa0774034806d03c240d41558067024e55c42ca817687fb034c06083fd094d235e3be8109112a09fc39f48b586960d54400d4f124710ff622682ab123a0ff4036806b116a37244009116916b019c09380690532112c0bb88018b3656ca225c06d002600849e98db487fb113415580370f2e1d7424a812700da01ac034806700ba25ac9e78d73116a05dc280850511ae236c47884ab0db618cc37a888f110e2004415844b09fa0ff40848fe50e7a3dd46ba824092d7113415580e7006e1e5c3ae806d0e2e1c647bf93d5059625ac7c78fdf2b6228347fec299216d3f7e009935e9f1f034406093b1068d3dfe036806b1eea0a847cd491d8b06113415580e701a203040368211042a06941d9891d1e4e35cc1c583711f1e0ed41a38f7e9ae7033c0ce801f00da0aac48e8f27033615140d2806d1ae61c6a48ec19d0f5911360368067055601a46ab8ee71cae04242268f111fbe3a2c0ee814b0efa1e647fe891d1e1e166c88f80e121ad447e2cd858300ce01b40348e5703ba) (ReplayFast.packedGroup 6 0x53faa53c8890de9524644486faa88716fc9e554398ac233daa1ac20b036142e685c84d0a847514426a53d5a52e18629e5c6ed0c29450e3e38354a10744fc841858722854f2610e836b07a54f1e9b08888a73704bc9cd48d78dd64ee245ec8bd11ad4f168f58726a7834d449dc4cdd9876337481a8cbea743158467a539b841653fca4283bca72b1b341bb8736a70b1cdc3629566a6f70ebc9a953338c5e4cca965c3bd25961bd265ec4ab19794d7ea588eeca6ab006c13b53538e6e4d4635c871aa687123434e4113822605f2982c33f05fd4c0e1a5951ea5db4d4c1dd52e78842180a964c5b70cd21932963c2470be523a6393947511d14a561ff92388287050c27d4cbd825e32f2935d2cb24cd497629786bd282532f636d9434951b33445468bf119c232f493386db27ca1f92923c20b0455490ead591e8a46320a43e894fe845708ac8f4522d84de17ca90bc713223e1f443598356a2ab49341ab51538696453e43a8868a29b07bc06d514b8f3e44c692694fea23f1c24a1c510b8e0e213444492c2a1af0c8c34f50d5825e135c85cd4f106b542de10581aaa12f12ac034509380f205d2842c3230d35419e3758736a09b04540a050358cd2497280ac7090cc24052818c4d120471ad41ab50158b6250e27e0c12f1f81400e3838fff8dae4fc27fed2c70df53fd61b68de89fe712aca8f4fe581c24f1a7efc1e5252901ae310806a819f03b4067405d81c201727e1c0eb26053e5eac790849f2b18a4a944f8f80c653027bfc1fb2795268e36489a289fb1b6c27e491d892a247245bc085116d27a601f89e89ecb018c7f94e2b888238aa7b0d5b72b753d4e0f395629e831984aa14f1981ca024a0e3c1f5038d3bce18d94b89dbf043c9764ed9807a4f5276bc4b32885145e29c85169d9303949d04ec5861a0ada44ec0ef1139226e032889a912f00d444b4e2f8a9238ba4f6c54713d91cf6236873c87fb07ec1fe4ea183f602ea050c0f701413a7e01e8fe49d1f1984a534e89873621da743c20126a13a1629f94789d0303e4a654e7783ea4e5244ac061112921f606f887c9cdf0e249184e638092556a72ec1fb2791194632892469cab387c71e80a49c93119423184bb07d213aa723c46508c60fd4a114e3d8032006c71cc2c901b2118a717c1930a6138960c98e238a5e1b2c1c24e1f818a031c164802f08c537be249832301b5365e6cb8e9f053a42e26cbc29705323b5a6bac13b09d53526362837e944b09a41704a0d91161bd2502c22d2a7d27b60c9884293cb091494b49dd8c4a098c332947a937f0c64149400b8056005c13b4007800e000c00592c093470e041c3838b248d2676122829093271b2430d497386aa1ad42674113822605fa4b5c49304021cc42be495180ae05024a3d1832322190c89844fd895613f22b2c5651eca41324a1c54b09cd24a608281010b51247621f8d72917b22f491648f1870a0b9491948d7917a3c9245fcc35025e29b245ed5b91ffd22e60979472916f019c0799216909303cc9aa4275848e09d2421c4bb0a5d1cf61ef84548c3b0ec41c4838489330934921441d93da0a747fe43fd891614a42be430584c2099c51942ab8a9a1052069c2c305ed02861748055014101ae36c85af2a9e1bd2034c34b23e5007e035801f07fa01a406984412075034e03480671cb901ae035806900ce007c1fe80d301820aac18284a71cb50c1600f88b8855701a421f84412ae240e2067c1a51ae901ae00f88f107fa0aac0678305087601ac05c806929ee365a035c4410b2a1684034806b083a078481e441d80d2404a035c4410b4201a4809843b00d603040348013299656047a0406b81ce1c5c01b859b0b0601a403581a5278e0b2c7c78fdf083a0a741519014883b10ec034958120450c16067806900ce007c6a480b9116e383c0348067003e033c2d085951cbe3f0c7238583055600f407081a51cc20c1416593c6860b019c00f806900d6392c7ef829b1c91033e1fe801f2b0201a471c843b087e40c2058c53b095a133a02ec03d1d1d007e00f80b10046004c9bd80cf003e02c4478817110860aac1fe841d10920172067c2ab07fa23c400f88430162107402e80d3019e28344ee842109e6281430e8a24850f08440ddcf610f3901760b8810900d6019c02e8023002606ec03e803d1cc63c6475c8e8d08ea0f8c0ee81a501c2103426385010a0604cc4a387730ef21cec14388948377398c0b880671d1a388c0dd8ed91c5e53dc74241bb80ce3c6423a808300d63ae40848305127213cc78f95811c5e53dc06980cf0af2051c28384d90a6606ec38d441d8162210c00f88f102e20aac08483fd024e034c060806b00ce008c0098e63081a118426384dd0a02126475c8e8d03ba107476c873d060a03b471180a501460e4c0e885291e3e11ec27988bc883b004c0588023003e1034280849909ba398ca7b884311e2019c20e8e851c4512661fe899d132613cc24c441d802602c401180d3003e103426384611cc6210c478817107fa0aac033841d0e7922ee33e86188e7b00f428481091d1a07740d281330ee61de43c1844d030a3c7c2948e74883b0aac01e8843003e23c40b880e5109207745068e8e85cf0b9c1a340bb8a52066a058c843003e23c415583fd01a60304494841d094e05c445d891d016204242ca85010176268c39e86d10171)) (q (ReplayFast.packedGroup 6 0xbec9ed85a69233004c290838b2bae3e5448c8fc18da2504c29183850d8a1b249dc954f08c5246648c93851819246609789192b953e561c58d49075e0e54aeb808b1f2a1b44a098523070a0d2436286c92772118c01183e90ed617cc17d8259011a04bc1ac87c70f9e1f443e487d30f22224c3f181b104162dcc95f8ca09f2b1c24097864128324e148a58bac94c71884aa34013a4ba004c541812f183632ca320c12f1835004e320925d00261c2453e95db0da22a347ca8a848c9b19845ef40138e120e2c290808b0c9a1514aed8e230da206040cb812f183650643898fc10f2602340d582fb0026080c5314c1ba9ea54a2531c5a709021daa326c641194204bcaf18ca28c830e2c92e85212bea19043268abf1582297c36b86f91112221c44987c90fa61faca268a4e8c9b49741c595f50c9a306c60e812f2bc519363268cb28c830e2c290925d2bea57acaf68a6314c21b5c37c8887147a0db41a5864114b144be06280d90676118c17d801b014519068f586d70e1212ac2ad87451352190489755f5868257ce17b82fb00a6028caf8c0f90d4157b65428a8711a21b5c37c8889110e1f248f58a4106960e6cacd957106ae537c3938207041a19bc336812b0ecd57ae29095eb2bda2f92af7c2590be957b609795e317cd57ae326812f041632dc5bd839b296119361c5864c87771e4c3f5820b07161f6c1bf8181072a4fac1dd808d06560beaaf4c6b509a9572eaab870907161c4c09787d106b60d5c12c834905fa1f6c04681811f81555e3308c9aa70b2f94a0c87090716082c389812f0fd61e4c85b81b1030202341c182fb072a4e12a0cc66119514b8612c82fc8c9b4b84195864d2b714e1619583baa4bf199c92f4f958e26220c42693f10fa2209c44486a70dae1bec8f284cf0bbe2ada546c66114fd24663848bdf0cc25062326c25905ed148615a925d0716114448c86d12bb6572caa595572bae504c2908523270a0e547ca8a8d18ea2f5c53b8c7d24ce1f8c3f2886711161f5c63c8b6d0b6e1b641a5864d0dea17f41b14f95a70a57a47ca8abf1a6604bca5c55e9856a11447ca8a852a9604bc5f28ca1195e2dec10585b729fe1f343e4886b0fc61934af3c3b90cce4e561ca87389f2b552c14a939506da552c5208f9515014e56aa5812f272a0cacaf48be12bce2d32af4c12f25c232745b995e78db218a4ad353958da20aec1c5934308c6008c01683f7272a1b14ab3850706da0ebc39694a502a21a7408180ff02f9572e48c82bf2b95579623195df8902123434c55cbabbe572c17285f107ee555423184810d31578e36b9528a5c304bca7a92e0ab7304bca7a95b8abc309641aa55dfabbe55cc01682e52686118aaefc5bf0be217bc13783e9244a118aaedc54528254b8610592e0a68712049a153078986066429752c984ce51ea48cc919259231ec15a8451202924661c589192bae0d0415f82bb2bb64c1cae555dba5920e2c48c95d7056a49742289015196a2a0c659812f0dae576c5bc55dd8b621c245428a870dae29041a58875095629e2964c38b1232575c92e92c919ae34fc559812f17661b8caee8d3d26d2151469594ff0f9e209c7428cfaabbb04bcaed52c998ee0e2c48c95d7057e0aec92e84512bba4c1c53f8cab194a04bc9645307ab9a4c1aaeec38b1232575c92e8ca914fe32ac36b812f16ea576e1a5950ea5930ad49648869249a5766a7f8b74abaf0e9c9a987370a4657563628e6ea60f1bb498393d4aba712042315307891a555494b9306ab971a8434d84812651246615a925d0716114448c95572b964054aea8c7aaba31f3c3e888270e261ab426a4c1780d6305aae5d5d118ed555e36786eb20ce4da439983770a42555aae4d02309a9246615a8451123231dc80a8c7a923349741c584512ba64da42a282b52b9240545418be3202a322464f89191969572615a95c9182233ec69f8d2b15662466255820b0ab6572c48c55c997be0ad4aeb8aa72b922a5c55b855b11563a2452555d7825e326c6428cab041624ce2ad89331d09574e15a925d08a2574caead015150604bcaea8cb2a8a3514426b55d5a9ea1be444487c92046572aae9c2b524ba1144ae8d5d1025e29faae8cca929ea1be44448c850956572aae7c55b293557361f7848908c5572e41084d1025e2a0cae4c86727c229fa92ec5490326497296fd2df116535266a48736ab8f198442655c596fe0e6c66655098da2504a009c01300425422ae1c36d02e9570638485b10cc2488e91185e4ab7b0d2c4c455538e1216c43309552ab7701fc03e89ab052a18047a355b9a78e1be2adbc6d3282556d637085610e9d52e655f8c1b041652e2ad9c0d707614cd604584e509ce0fa499a55b18ab633a2a30d4611d1d56ae1f495aaab5f1b5c9f255ad871e4da2ad5c50309c9260e00f8982ab3f082cacdc39b0455565e36d93f0ab1f049c1ab5585895621d2ac0c34b06b14b8697086f8aafb1b6c67f53e18cc24f82abbc6b506a955c6371839b0e49085e10b80daaac7040c0e95561907622c439154a78e1216dc36c887f294d556e4138858aaa30fdcaa7c3e90bdd095612a82470be1550e1a5935729fd0e761ce88a0823707dc08d819aa4a716dc92955298df253de44487c9104240c2a65d4f109a149ae1ca926b0df1530612c83fb0be552fe4c486faa9730e545de94b18f96) (q (ReplayFast.packedGroup 6 0x14bc1bc86cca9e70d2c5bd44d7a9e6135aafbc019051957d637695f186d61c02af6c55b0e4557ae0cb83af0a5e1b0c39b52b58b5e1b6495a55e986961b9c3a253c587021be41ca93c5110d49d61ca9274a5c74b8c35052eba5d61a82af1c55b0e9d57863649232abbb16b412c85f0a46348c474255d98956532ea6594fe91d3156c47455d78d6a0fecaf78358ab9709a4aded5bd23d154ee13489898696262437c53c18df2222442987c91d1e13341ad532b83020e1a90bc35b06ae1ad435484d5219f177c37a503184060ef280cc6cf2a993e5636583869b0718b47a045218dd61cca009c0130a4240c47238d8318f649742288f9518ee16c457c8b6d203231f27cad25d2a9631dc2d88af918f22db413486e72569391e46793529b07004c2908e471b062a0c2288e472a963e5492e8a7f0b6228bc5208a85203309a41a586eb20320d527caca7f1f2a485c36c8a809f2b4974384879f249a572c5174e478a920e349e08e469b0714848188013219e04bc2a18ca7270a06745bc8b0529fe09a47ca87d108c61c4c017802d003609e40a08d82a19f004c29084512196433a8a9c6670d31406680c87cca19f4974384812f0a861c4c3e890cf2aa6199c39986eb29fe2dea867c12f2bb1432e0978543183540c61c495d6a03321ac39986670c8d148600990310a6e4cac81880130a42454c63f8af918f614dcae68c7704d254ec63e86cf26d255345eb8f9508c600bc00d83f504f214bc638837116da522c1cd9019219e13cc865553b98ee09a42d887110de61b5c91791f0a2a714dc8a9932b8da2233caa69352a2a738942a18a87150614dc387871108a229fc2d8953b150a1b3c9b4954d1f2a118c1fa83f70a5e29e41b984ab0dc21b343768a4122a64caaa9dc54314fe1b5c90bc543145e09a42d8871123e218b45325031a06231ec00992472062004c90b5221892a199c34e521788a2573492e870918fe2074435921718ee554c33386990d361204231802f051a186463c50318a4238949108a830026491c818532b950e485c5405031802614847129221145e1c24546879f10aa29fc5439031148216c4134953b06964caaae5ca7f1482557e13493e586960d52712c549071a3892910c013248e004c9f29220aa8f0fd4aaf55298cf61c4a9f2c013248e4f92a6bd5730c324a1434f53e5802604bc81853539f2a118a818c70924ba220c41387130fa240c292ec66126a5491eaf288cf805e006c4674f9581b2031c7ca52178b6e19a43234e39820a0d1a290c01308a20ad471c8521242e14dc923925d27c952e672a808b1c8e0e340c981d301b2035c927822507614f963888c7b15f231dc63e85b127c209a443488550bca18b4610525d8026485c29b92470a864f9492e92bf1505491e367954d248d4f9654292bf871a064c29786bd0e35497622882b50026395471c8521242e14dc29f854324ba4f8443486f3257e52e4aee52bf8a6e022c95f8e47071a064c06c80d70762493a95fc88b249a150c517826923c9497653f92bf1935485e90b80131c72148463d82b508a2405463b5217802638e429082b508a2497490b94b927ca4e145608a3715661c1c1348a4f28ab515438953e5a7ca52e62a481932a9a513635e852ea7cb405453f5217802638e4290921724434e140978ca7160a32d45bc82690e0e0d2c9105217856a1144384812f202a4d4c90b5385994e1994582537b846616929a9c66316014afe1c6819329ad497600992479c3e491c231802f210b0b2418b9084a48f03647cac347268538e6015802d1c71148671e8521005e233e1fb83e9119d148623182552449004e009853707164974290935326f6504c1d686bd0a5e0dec7ca8919923229dc897c54118e9246629f854314f9148692e838b002614dc9b484510a4257d49238c7b18fa2f5c53b838b0a6e4da4388854118ea31fcaed86bf0da20dfc63b83950b6244bc48c5247871614dc9b487110a7e150c53e8a83150e2a1452a95db0dae1afc368837f14fe0e542d886f9225f222444988670fd6191c1db866706561a7417b82fb094a4d72290d25d0026114415a838b0a6e4da42908c7b18fa29dc1c5853726d2150463a8c7f2bb61b4463b93e110d2222c48cd22f258514861c5853726d214fc2a18a7d15062a1c54295db0dae1b4453f93e127ca21a2009c38b01164974290912f00264da42918383070a1b241a88919248e235c23180230ed6036caf882faa48f44bcafa83b09233030c06b846300360fa405182fd0bde09da009c01307164974290912f12323524aeb8395075e3e5463e8bd7248e29da95ec34b2bc1491e63a924716d93f0610592ee9233004c63d925d002629dc92e801307161484afa8c7d17ae0e2c22889192bb61afc368837f072a1c2463b86612aa64af48fc4a3d86561a6a48ccc7f18ea567c5b6485990b2216c3e888272bd20d62009c38b24ba148489780131a92575c1ca83af1f2a246451e812f157e297c52791e90696222444987c90fd60d541db825906560bda51ecc1b297234ca48cc38b0a42497489780131a920ebc7ca95d72a961c2448c8fc114c2297451e85b70db20d2c37c888910fe12ac52c4fc18716148492e912f002635241d78f9512320e547e08709151a1c4c42687eb0fa2222454283b706560bdc12c91e49f2b022c2a293c108c6008c06d876b094a) (ReplayFast.packedGroup 6 0x58f2b53c087003a5a62b52c2710be15a8eb4a837ead43021c0139646ad0f1bac1d3967f24b2124c2bc80c92d0d5a7e232969d89161234290569b891615fa114c38d2c8e07440ea801904520292b4cc38107060224b4a5697810e02241c1569586a20d4c01842578b8a095ab49c6f90dba1b6c5a8568587060e0404486c52d095756aea967ead230e9c1e9568f8e161f6492b92d917b15a3638587091a4550064499400ad1714e45b85689862e0b22b43c1fb2c795a161d3924f07060c8c39a56838db61b745c7568186fe1944366567f874e1cdab3ec3e908c559ee36883510b8a1b32b3cccb50cc62c22b3bc7092b2d59d66598663160d580615a9600ace7153cb38c38d1ab159be11483d4ab1f12a435a958eacdb0d241aa566b83020e02ad1d5a30e4959a61308354accf2f74ab88b72abc317bcaf085f4accb186c30b9663892248a2b1ec0d50402493a353d5710736568a325c5390e121f6492b881d10d6155c28b953703021ac4353864b0e9e0ad4b1e558fab1e13aab30c25925590b7e90f8270811b0e343dd87e5076e0ef41ca820306fe075c15a808d05bd53f6383870b1a4939562a48e5503a90b863cf881d249a1ef41ac82e1011a53f2b2fc12704060742b2ec26127c958263859608acb71f8c1de56538416594c0d85659825e4552b2bc55b0b1159561fb85eeabf314fc29c8cc8a84b140c659540d85a60d6a9e3c6d70dba2efa8aad15524d71a8c357950ea16f4b0c7ffd1f111121acc4bd4e478d5227321cec39d2bbd26be9e386fa873b004c2a3839d09765034297439d80260e744d78c1d8a06305e1b58704935f004c3698547073a504cafc89ed1ffe391c2a384bb0a5e06049c28c9f135e2a0a573cb470cca34fa4d7c541135e1c1c3cf924d10aa30742a384bb1822305c573826906b21acc2f48503284930762a0870711061e4460b90b6935f150460e8b471a7e09a460b89af216d305e0938a5f8a0651121cec0132bce0e724d7c78f0f26493438986af06b10e7600989ed1ffe151c369839d1c8e504c6598c9f15064e14aa58547097614bc0c09655024e3924275848d27720fec39c86d524d6305a1cecfff0026297c6598547097614bc4f68a83193e0b2c5f18541030232d44d7839c94bf3ffc52f8cb2acab1504b2990b717c5594e3c78793249a1c4c357835694bf004c7ff84bb0a8e27b42978181193e594cb2a8a5eaca7151c25d852f0302594c5f156559506594e2a096531969305e6088ae70cca305a85bc541216d594e36b820b20061be444488930f1a1fac9f583bd05ae243c1ce4fff9ffe577ab1cc2692c7156c62ab95b0ab5714e46484fff802612ec2a38fff2b565792b28c5032b6d593e1cd8726ac9b325c29c8ca0ac97155c744564984d25152b09c5610aae33e2552caa51a2214f45564aa58a721504552461fac8e1b1430f961309320c941c15647870a0e0419082c8abf70e2cafd5645a1fe0a74775564397ba14e45ed56418db633c288fc383056a447ab1fc1812c7b0e541c14fff9ffe577a965c20b259558ee364837eac731e7cb19d24d10aa0d64b1c85e89fff58cc7ff56378a8e5532b19c0132bcf151c369954cab6f151c25d84e5288a55761f4955ca3cb049ca7f4fff8026151c8f28ffe9c8f504c7235155a7e21e7c3549154aaa71b5c36c8cb0a3cb56dc7234fff802612ec2a3852f13da3ffc8f2940d2c694a9690e8618a3cb004c4f68fff150a3ffc5f280130976151c297940d23ca3ffc2288ca10cc21c24b19820b109a554c3f195e6a3cb32a47ffd637002627b47ff84bb0a8e14bca0692a52c6216c43888a2f14ca09a48f252a5ac6216c4388854115fe09a461391e58c5a157e8f886a9297d0e7610586d70df2222444888930f1a212c3f590b727d6162c2c69267025a11c42af80e507393ffe00989ed2c6e3ffc92e87090f3e222c926963b14c6400c8f28269254a552c51d563ba4ba1c2480193f123ca2adc36c954b25493ffeb1b845100261c2425d85470a5e4974a06963b17be554c3338fff0e661b549f84fff9ffe2f9ab1dd25d002612ec2a3852f03021c24228879f11062134926888b0f221f8cb1d95530cce58f48f291e904d22b3ab1ec20b216e0ef4093832b1c92120434f563b993612ec2a3852f0302499c10593eb216e0e541de81271c92123480191e50e720b4c5a1540da81a118c01780230036140499a540d89025032b1cc3fb024e13aab1bc0130a8e56dab1aca850a823282b19d4190e1221343f188831096082c2c58cb70ab633f4aa987210771566e1cd91e92b36221c2c291eb10ed58c664d854114fd58be5ee854114a958b61059532ac57151c25d962980b6015c275542ba4f20604a155627866647e2b0cd61918e558963308c76ac4749349f252c7a58e0b22b10cb7f0a722e023a5c74b0de9587e1cd8a1eac3b1984a549540ac3712cc65f56198a7231d2b0bc4ab19dd58563118c92a6072df49818cb0ac274a5c30f561187fe30b2963c5c5258d497e391925f0b111d26b078d25168e3514385866504d21d22b07c53b0a7e343ab06c6631105582e33486df0e45582625694d2a8370d2c43f941aac0f4c845db5605a6861192b01c53b0a7e323ab00c181070557fe13495c0abfb1ae435d86148027004caefd5df08c957ee0cd83b1070557e6375906711ae1ccc231955507ea))))) (q (q (q (ReplayFast.packedGroup 6 0x52e62a48193297214c2b75c54903260e34a1485332c7a5a6aaf1ccdb19761b84af156e98a7e14e466256e7a7ca540c7d856e58e161c2459656e384d25b864e68fb0adb71c2c3848d16ad9f47d496c56b1850a1812a35d2d9107651aab28d2590926419aadbc48b0af1520e1349526a84b1c7ca128ca7284a520c38f96510a6e56acadb8c76aca31c24b3c96b0a84b509429b964b2ca15aee311947aac97064c1c6964aaca35adcb0155b7832612ecb288532a84b520c38f96790de65aecb678c7b192a153c0c984bb0a665094adb56cf8e161e7c9268b052abe2de2b65c5732d8714cc09d8e48ad771c7ca4196790e121e7c92696b716da557c57c56b78a06248aa41c71f2906329ca4196790e1214fcb58cb7516025a1eb43879ea90714fcb3c94832c222c145bc8269116a3222a41c53f2d620ffc384879f29a649342559482ad631c243cf924d15d6557c5ae5687a49a5972986c34b09664c32b3cd25d2709592e49194032a3958361939564abe317bca36c05b04e151ae384960ca84f1524aa653658db64fa2981c0d7094d49ee21091c6a4bf21345f8c84711562fc2929c48b08c93fce92b85149133509c91c471face60e3493d88990e3e064c7f98cc98d8a57c25f8c6e10ab6497a38fd67324f62264b01871f071a5a1c1c68bf126ca0604a354bf1871a4d940c08bf129fa3324a7e96792d725b0cb65866329ba12b4371834b24a62c0a664c88310761c4c3e8884d115651b4b2588831076213445584ad19924c0aa36cc7f199231caa35d4fd196a325463d8b7929ba12b41a586e3106e21d441185ad28d92266b6d8898995b01540ea4899a4f62264b39871f0dd632b4384946b2d725b0cb658663095a0fac575967b06962bec2aa86e92d62096413893e500b61f1c2f785ad0e895ac62f895730b5a4d2c581546b995a1c2493d96730e3e580ca3596032ccf1c4c3e8964b95fa59745b8546b8e12220c41d838d28d6060496c87130fa2520e57d965d16dd32b644c96730e3e520cb658be32d865ae42568b05185a09841998c8927ca287c2aa87c7072a20ac3a692711959520e64a927b2ce61c7cb01838d0e16220ca35883b03024b6438587130fa22c84b2e8b94913349ec1c68899212f15249b44ff3ad62591c9198019005e10342f94cc98aae5374b058c78913349ecb39889917e31bb4a9c957300b60facb3d827091330e3493d93690a6e2fc4a7e871f2ce6520c441946b1076060444c96d11a4233345d28cf10b6e1b9c84b4899910620ec42688ab19922264b25834b2cce300c7f98bf4accf0e6cab887270cd233aab25cb9f171a156cb055483a9fa59e4b5c96c32d96198c2ab84ad06961b8c56e8b0329063a22af0c5f10bde577602d927fa4fe103244ccb0b198e2facae28898999353742ab8bd71d122db25f8c71f17e249ea602c4d12cbe526a5f8d673071a57e4a7e8cc9109a220ca3588ab107606045f88d2525b2341a5f8d5f917e253746028ba12c9e33b2664d4fd2cf25ae4b618be32d9612b42ab834b0dc63a2445587c910fe57749f24bf199922fc4b258b86a8d30e14a348380898b00ac01784c48e3f1c7c4b296732db65afc38987d118ea2dcc64793e52c120964b67471f8e3e49ec491951d2ce60e3429b96030326500e0b89402a6cb5ac4af085f100b64d9238fc38d0e3e49ec4b296671a6a1c24a35566792ca1c7c93d838d0e0e51aeb5893692d7617c429b834904b2549a687c3332b491c7e93d9673071a06040c9818b2d7e1c7c4b296031a1e31d40c0884d1156328cb338b9b0dc60dac04393692d6e06d4a358724ad6f199c33486990d36343419e85bf111a4f2ab33c8831076599a687d6bf1a1d1c7e0c996bf030259cc4b296032d6e31d438f8ca2accf12b428a856119051c7e38987d1109a1f5438f8bff17360d2c1cd93e524760a5c8fc471f910620ec42688ab095a4f7c28a8b732cce1c7cb7056b7ad7e580c4b28d0f910620ec6688d0f1a6a12b4b5b56e18c7e01a2b6fc0c70afd49eeb6d927aadbb21344558722ad0b0e9cb424d458e0e1c246a256db8a9259c2b6cc48b08c55b5e09381d0a9832f8ca608b4ca0631be4a878893024e1fac81881d09c7b064c2a4838d22aa500409387eb269a074400c82032c8e0ee436583950a6638f41c156d5864e4a5ab63d4fd26425b1ab69c2472d115b4696c8c8cad6f50e428a56198d8a1cd2b01d6032c3149eeb5b960324f65a3464b84ad2cea32cc5bd834b2c12547c1fd9539195d49eeb01927b2d7232545b894c18e124c8293dc70b24f65b2c36e94c0a4f71c2c42693212c1222245ae83fb24f654e45bb56cd8dba5082b5bd67318fa5b0cb0c96b72d995b3e1fd85f4ad9b4c845b654c1895a0d2c37c88890f92208443f8355016216b4a6056cb96f25b263318ac6ad8f400c5d25421a84202c20c1c1832d8b1dfc3a0523fa47e1be2b61cc7b0cc62be29a6c1d1269a0752b60c019005e1032b5fc70b0e12343ab5ec68b0af15aeeb5892330be153f638494fc8d5350043e883550d5e1aa49f856b9992a198c57e54dd895a53724b2cc9f0cc62bfa00fc01f12c95ade385870919915ad636e86d917095ace1a586dd06c55ac636485c52c8d5abe29f853b1a215ab619983b6ad5734442568cd2ad53398c0ba503598ba34dc6998cf9206a34ba66ec50719ca3374670563d8192) (ReplayFast.packedGroup 6 0x1b2cb7545bd8cca19845a244cd84d2557c1a586e32dee1f1c3a28553095250a219ac4cd066a156638f8c9a866b0cd4266871f071a1564b42818103265b6cb3c85bc942b1a2cb0045bd8b7a2e749b28b908b7b5ba49904559866a133438f8c770a7e156459f8709163a59e4acb4559866a1c7c2668c770a7e156450a96db0b7a2ecc29f9679264116f6b6d853f0b7928561c681930a92285467d8bb30db647a41a5888920621f249f282d51c79285638485bd8cc616ee99095971721156629f8c110e12198cacb8bf8866b1334381871f071a34b45a08cd91a7a14fc3848663066a5a140c081931a3247d496c8cfc866b1c7c3818d2d168234f429f83351a3212b42ac87090cc62ed41a5951f0e9a34e22accc130cc61c249ab43358e1214fc331884d0fc6220c42588270f3e304c50b8a15071a064c2a48cfd176a12ac7429703024e04c409585bb0b7a074439f82030772162c1de83970732156419a92a2a6af0e54b1352b3a59e126a867c53f0d522134b0485df292133de078849c99a71994668c2690d512e06342954b0d364e3434c4b37aabe2dea586c7ed0eb5174e1a587452a2a174c44390cf06a91336586838d099a5a140c993e92d7e2e04b418b3719ee2e3c67386610b620d2c29d92b2966f13349f4838d2d0a064c5868b812d7e12ac59b8bab1736198429d9596966f5afca0d85b1166e583c661c665264132e633082630c5e3ec25c0d6bf0e061c7c6998cf92d565abc5d696790b6234fa586c38d099a5a140c993e92d7e1c0c6688cd3161a32e46618b810b625a0c2599356a7d313341c6968503260e9ca29853f2a4e4fa4b3b8b21172a33b4332870b264159de38486610b6259dc256941b159657fc310874d1725506e36e941aacef4c845c653e98a7e0e34b42819303021b6c9f496770cca19845965677acee2cb45d0826906960d543e89400accf11e422a5527a8a614fc266838d2d0a064c0c087030e3e5a34b3c9527164659245cb55278a7e12aca60d68d186616c4b678d2298671e7c441970310764b645d14acf8a72549a266d4c10e0630cc26696f10e1219845679666ade32cdcae58baa959f1c3cb4185b1278209a458d8acf0956506ab33c79f2b2e493458d955f171d13363818d33167233e41348bad095616c4330870906961ba42668068986733446698b0d1972599c2d882690db647c43168c32a9831c7cb3c94c128a614fcb7896f50d5209a4b7296fba642565c56556f58a7e38f2b78c7032b0b32cc38194530a7e1c242d8879f249a5bc41348b232b0a2b5ab78c70327ca2deaa60c71f2cf2514cb78853f29815bc63818be4a8a71c0ca298c7caddf1cd40c596bca8a72db41a586dd0df2224c57c826928a5599e3328661162547be15a82dc9f631bd48f78fb0ac9720ac443546b977a2b5c5cb946b174558fea7884d4ac671ba41a586b6ac031a34924966f01b5556e1ff8c26a84b556c7474cc1ad0a5baa381c7030e3e326c3818cc1193d4e4e1ca8d16a6af09a44aac34b12a913362d8870909561d1442887c71d1e13341ac4d178dc212cc2b0865f24c933063818aff0e06330468b4d1397360e6c6894d178b621c245b9826906964f943e38c8f1a2e320a927c6e926ae4f928f9d0672ca215e269fd7030f3d345e25986e90e893306b7896ef0a92592a381d1f3284a1c7c1c6819d19825bd43818d3f1a2e33ec29c9385249d34fe38f91f319825bd40ce94250e065beca7e968f24ba56c41c696e91a7e0e34325884d11561c8c31f850d190934fe59486632e011c0ea7e83b319fe346c69f8b43176e12cc2aa85390cc60d2c3ec951f24ae34ec96c86ed27261c0c66d4cc1a3e65a3c6604cf186965c0c254963299831c7c8f98cc12dea580c678938519e21c1c1c6884d0f3e22ac92696670aae5bfcb1f524f8e0e213445585572c7e0e543ec925725b258040c08089249e0c5c1b583d0accf2e84aaf8b2c99e31c1c1c686610b621e7cb33864b0a1a2bec6788b6eaccf1984383966685c309a41a582e0998347cca12871f2dea3304b47c54f2d1d33c61349622998353f41d9819d199a59e43ec92572e0a33343cf87d924ae16c46788cc12da25c1c9c98c8cae0f155464657059a4a341c67192d90aaa4e4e3cf8823109a211c742949b0b124d040ed80ef272533066608b8b09665c0e1a586e910e9333629f8539199933c66788ba5199a56161a586e92b095c063a796ff872a536ab7ad1f32de31b3ca13568f8e061b0cb7a563f8e4e21dc5ca54db86d6536aa44d4890c9147ceb78871f23e656aca128bdf195656c4b3c8c850dc21d3c1cd8b74a3e71c7ca1296f12c7e59e48f9853929fa0e3442688ab2d1e155c7448b790b62192c5b7850d8a721f6492b884d11561b8439392d92dfe1432b47c53929fa1c4c3e88b0904d24f945be51f3a9fa0e345f385570a722f8c5ec85b10dc212cc3a7968f23e65bfe1ca818106920e02b1fd4252de22f6c64c8c8115fa156c13496f716e1580696c963f0e4d1ca62ab884d0e5222aca4447298aae14e442687d91156495c432872929ba19241ca9600adfb0fec2f456fb8dc21b8c5c856f984d20b82b10c53f2c414cee2ab933aadef3a24931d26327c95bd609d850309cd5bce2d88648adcf099cb7356f1a84a5bbe0c9838d2dd61b2ca5cc385297258f4a3454cfa99e591ab76c0130a61)) (q (ReplayFast.packedGroup 6 0x60c2ac871f0e06060c0468d3d167e2ecc13095bc811b0b8430f86cb011a060c38f8cc12b550b8638f808d0c3e497436283490d960b840c18cc11c921c242dd850d121e1b5cad886f909661c244448887106a219c43f91eb23c6191431f94888c3f187c0c1871f11d227b4ad548e983061c7c47487498a7e31da2ddc7091652198c9908b9c8a1b1c245a186632c0d023617081830e3e14340468bf924ba16ea046c50d05c2060c38f861f0e2214dc29c874913da300468d8b290dae1be4445813b066602323a4c53f03061c7c1c696e919b632ec0c986d72789187e28682e103061c7c1c688e913da1d243318b43163a2ca499d86d70c3d23a628682e10e12060c38f838d11d224443318b0f16862c7459484ab0dae4cec8184911a7e2400cabe48e98e3e060c286838d032615241c083951222198c5878b43163a51ccb2f88e892230e340c98381072a1434b7584a9070a152438f81830e12220caf1882709a2049c0e88e55040630cc71745bbab5616ea487d3211721143638f925d0e3e060c28695ab0e930b8438f81830b771c242dd450d866a153c25d850c85c31c7c0c187031951060e381818305c25bc469945b5871a0e9cb42873503162852170cb1b03064c3457f418383061d2417085b5121e244429c89559742572c596491185c21d240c185b5121e0d2438f938528021f441aa82692dca47d2487c54f06921b2c0c994290a66122c6ba81272a1e1b6c36e8b948b6b060c2a7874905c21b2c38185bd168a16d46a2890f17f20b822dac7490e062d1417085bd0306153c36585b52d1a243e6918539180916d60c1854f05c21b2c286c1932d9650a20c1c50d0e920cd49e3819d12aa2624a7e89cd165a2d1c488890f16262b54256855728361be42d985b51112221c410883523d602c426894dd24f210040958182939b53f43329649177e2c845d0498998260b824aac53f170e54ec589418383ca060a3a4cb1b0cc20b8436283490d9625546608e491312273457385b10cc21c2456c8b2509661d22573ccc3166127362a785b10cc21c24b1c85391399262617086c512aa1b2c6608e49163616c43308709069226245678ad98dae4cca567cad9162d2626330870904d22b3c5c6898892ab2b9c2a792b7163616c4330870905c20d2436589550a7258e47d84ae7a56e2c6c19a8cf1199a14e45734cf1a56e2c6c33082e1069233c47d886610e12520a987c39529bd4ade1708c130d96064cb7594290ae61524b614e49871a0e9cb4296ef2cfd33061c6819319812c6e58d8703160d2c6e17086cb0a1a0d241348b1a9aeb153c7244b1b8a9e0d543e688571d1e0fec6ba42e185c22c6c64f4e479c8e179258dd2b705c219842d8930f16361b6c999530fa56e0b84986d5cb16e54ade17087031941493e25988832b6a20ec1ca966b0a29174e36e85d299731b5c65c50158ac22c6a696d2b709f52c8629c8d2c8c3f12cc81842e1a02a187c170871f164147d69908ad4964314e43858cd316424e14acb479d90361e72818ce3d0df1405630f82e10cc214e43258fb18e165bea71ec889110e20d48f5942b0a2934b633290029313198413489892c425b1a661c6d71a5a330a4e6d5cb2d165b1a30fc9cd0c3e33f63698cfb8a9e5532661ccfb1659187e4e682e10c3e33f43838d412bf22cb46618ba0959b2c2c5668b190956506a6a0c6611a5b1b5c2d893329a0b1c9cad788ac99fb152419a96eb0d7a5532573cae7165a2c2c330853f2005273617089cd19fa27b46828b2d15c22b34330959b19e1341666995cb2d1533f64e6871d0e0e0b8467e8ae7165a2c2c58c86610a7e565a573ccd30a7e2b9a67ec38d03261524a34963d2dd9273630f82e113da5ae44aaccf10e1e2bf45c6854f04d204ec67e85b112aa12a435a84eb07f627347474cfd971a33eea9d8ba092ab25545b84cf1971a334cb7293f0980b09a4602879e9867154ca4d4c0590aa49341ad8355024e1accb7e84ea977b09a41a5924e85c330143818bbd03020b825dec5390e1614242de8cf1177a09a459184b3186533c62de86b10b6253046824bbd8a721c2c28485bd0f3e588ca3542e18e06301429c870b0a1a153c2de838d070a0ad417085b119e209a456b930d16450b862de8b4505c22ef2678c5390e1614342a787030b7a1e7c9268cf127ca2b5a678c38d29e65be2602c50d0e0616f44f6968d165e348c6778269174616c42a78cf12c9a1e7a4f6c193071a0e0436984bb13da5bac39794ce976b19847d84b8d8db61b745c64ae78a725884acd8bea95b32cc42568749a8362b62394c66115cd187e28683350e06187ca7e8ccd0e521d2433090cf19a62cc2394cccd162e338c325c62f2bfd187e28683350e3e31fc29f861f168e2b9c668461f866a31fc29f838d03260e1415a85490e1219843cf9015104611442998e2f0952154c602450d866a1c0c38f838d1a8a33ec6a08d2d1682336469e853f0cc6143436583490d920d445da86e3109a22ac30f8d19095a192c98787288c3f2ed43718d3d071a064c2a494290a66154cb0587231a72199cae6861e8a1b33ec381871f066a35146a08d2d19b234f45a086630a7e0e3442688ab1c7a346432587290c7e143467e4e3d871a064c1c083950e4e33f267dc70319f6328243ac34b0dc621d267dc7030b7a561259bc7130fa22cda609c33517f3) (q (ReplayFast.packedGroup 6 0x5774ab9530381864c0a9e2cd4127832cc434d4fb18b8217c49c28fb0a51b0354946538f96624e8a95bc5490a9a02349ff92b7261b4b9478cc5c1270933ee063834681831b441c88b450da233ec0604d2f80823c62060c6d101825532124c6c9049257c2060c225018133c606280d91a5d2e9601593d881830e44068938f06820bec1ea837b039a049c09a80d107220d0417d8377261a09b41378b472a02152412c86d119e232dc6a0869b01822cc4018953907f64b4c36a86f911121f24410835906962e92678c0d107220d0417d8377072a1524986826d04de540429b86d12782260c01885c307d61a8436684950daa328467888b11916212cb2b53c18dae507444391eb25761c929c7c08d0b82152498692b725ca4e1602d85eea6af0fa4018533387d24d0c230530d81a20e448dd93ff01194b7e084814aa56f170432c865d0d02233c23051bb86820bfa5d2cba501622e2a688c47723750fd61fa8460959f17045674cefac2633bc2ad8d1099e34994393961319dd034667880d1256d1f2e3e5835481a32d1c04f809d0da20e345a29539010a17bc2fa86c90b86171417682f30fb6063c0685141a2823bb295bc6d1071a2d1404685c10be6014c1389235037a1c6a93cc325051d48961948694a2b34564792509d8dc650ea7f9c0f71fe53b3e84e919f076a455a068d2250062129c0688ecea4c710e4788525dadb214ca927c50d2c2d332e2869617199548be9f291ed287506360c6852ea3eb19f4a185149806e01d266dccdb1d36560c85150f38ab6155c64050b784c20ab27f9cb310d3933c602a8cf1290e3fca818d1cb1386475a773c43d08923b9a7f9ccf11a361a827d8c5c10cba4b942f84edd8a0216aa68dc05526012cee0ff817c966303140638694964b2cec59885551649336e68d8cda959f2b3c32c4e55890a129a678ccf105e602741c986d11ca93b3e34a869e9cab2d146a0cd410d41393e8a48efd053a443a724ced509e6393a711ce2321e60aa475e4e23853e0a8476e4d75864e0a3a6a0c4a7090e1a6a699c40d0b8617c2678c05519e134be253869c9a47133c05884ab19cd346e15182971d5d33c61c986d10be2170cacc4ce19de2451414e910499b743acac18ece800f01940034ccd8fae22b208cc11702321b324c4c6d71311330e1118078842f088c10b4cc1971a43ac1508ece997307ec2bf4acf87262b3a619d2632ae1304e142923a980b10848bc4bf9850a34ba5d0c4c30a5d2e3614f82a91d5d2d1e1c985c105861964567cacf168e064c2a48e231d0e0e0a5a3c5c10586196432e848d2a9e11825a2c54d0e352cfe2838176966f0e4c0c581bd01b60c7417d4acf8da22b3c16185c10cba1964246808b08c2008c1618393067e2b641c1818b0d06036a56cc3a3271d2b3e2a4922a867f0e4c04e833f05f52636256853b0fb1255613490b68c97064c2994647818a030c1d8418383061b4c488421b8b4616ac2b7821a8b6b128c25294a485c316c4323418385c216d44c6864b03064f1c5a289552c2250824c6c08d0a9a0e34a17898c8b6b02342a6838d285e16d2325c08d0a9a0e34a1785b10e120b840c1898d0b6a192c6a08ace8c9726342da8ad9167e14ec3254ad99972572c5c545b5811a53e4116838d074e24441bf83d50d720cf42da8021059126360c9898c92230234266c54d28650b8626682e08e5314ec5b844cd811a153435f943285c3060c1708ad918f6133439489110a763252488d67920051ca63948911166d2b6617081830cc22b642668b47171a14ec8018b08971b198459886d72006099c9e04b4783062b645a3818305c22b642668b3f9972198413486a92c824f0256cc5b10cc20b840c18b3f15b22c5a59fc5b10cc2060c3798269245e157a56ac5532a7d2b3618d83b085c3060c1708b3f159a2554385853b095a334c56a95bd2836175c9904acd85c21984566853b1f622d1e29d8cd2959b16c43848acd19a609a45c693c0968b2c4cae58b86967f2be40c182692b7a2db259bccd1168d2c861cd83b6963712b42558bf4830702342a6838d285e060a573c5050dfd1ade28293488b7750940584229889235320c1c5bb2cf228540c18ae7045232cc046822d1a8a15342d88cb7121e0e3464b8c8b0a1a158437086b716f508a604685bb2cf228540c1822d071a15340c9822895cf285463e498d811a08b42a6838d0453591c1c2822903a60064a5e930107b205ac2d54183871a060c2668c971a8a32dc4c68c8a899b0e340c994b8830735141c68cbf19ca133448781831995133667085b119ca2fcc58a8d45099a2e2250ac08d13db0e344e6c54d26d11f667f987d88d6f5c0c1a588370d6e145441381812dae13424c6c53b0305262637086e3172d2446692853b19c523a61cd92df2ae1197e37085610966197c39145bb85c216ec474890f992e14ec63e48e98e3e0b841c696a1011a1bac2a6864511d214ec4c685590ade4f8c10d85050b5523a63878c73192a2dc46408afd0b6212ac5de471f871a0ebc0c583808e070ffc6174645875a1a3439a463f8ade1ce22ddd6790b761bac58382e10dd65a343778caf103a215c4ee45bb8c7e2c1c2dd863f0e1659e459b463f8c3e02322ddc2e10b76325a30fc505124516ee37f8505011915662a694110e651436256961a85c302342a6856b257d060e2b0924e811b) (ReplayFast.packedGroup 6 0xbc013802100320e34b5149558dae19944aa56cf8da6151c38d52418a424e3492c49a98aae26a2696c6db0aaa4902393c4ab0dc21c9c2ad8d2cad97140427656c78f320842b5fc5450a9a066aa54c71905f5260e02489829b0752a46c1546b80b21392928d23909564942822c5c728d53d2eb5f90451e955b0e2a784eaa7a319f49e856bf834a3d2a7a3c1a5033e3d1ab5cc4830865568685a90c9228a0a5c88250b5a16a0a9414d90eaa16b42d414f90a2a08f422c39b4fcbab4254ca7d7c54310993d7e27f86fe9e9b3d340d1819f1ebd3d367a681a5208d3cde7d78f369ebb3d747974fbfa3f63eee00d80789f6f3cec7dd81a11f953ebe7e381a11f6d3d767d781a11f7d3d2e7ae819f1e9541160d19044a09f06940d1904ead5f099c1308ad0ad57013416f5517aa2e036ab53c29d1ef100e601c8074ad231704b4856a1821e0612b48d3d926495a0e1c881d2acef401421f9000ace3122cab4566ba01213cc800565f8a12066a1f6c3ed081d596e1888804acaf0f8c23a8428ac9b00d403a5649890259f276ec54b1db958f600b963cac2f016c01884072c2d5906040807f1e9158f6016840eac7349f42d5431fa1f60d7c8af424d849a0c7c94b5627820a01e22c4c47f08e61622b11c06100c60d9a9b8c367029601849b856218a8a15ac2974fff864e0a4a723cfff0d4a391a7ffcfff0de9511e2aa9446a78f4f1c583863315d5586e236849cac2f016c13c53c7ac2e2bac315863116064f1c58051eda3da4f92b0bcaeb0a0618ac9a48b02a9371504a4d560f8d8e14bc29983f72db1052e1b1836703d2052aa6ad4d524c9582e2458460ac13171c30b5607a6861a0432b52f5871e4bd2b00c05b26ad48be371922eabff143c82a55f98c0217f48bd55f1858a0aec04644cf806e042c0cf80e7030a133c03a55e388ea0f8c21355bf8216076c0c243c187821c6aadac0ff2b63165472a4f4381f21204051801b08c13cfe7a18e0f05423cfaaccc5c10cb1182e305959906cd56be33f869aab5719fc32c55a98a8e210aacdc2850c1156662788744ab0b171ca0255838ff2489c0a5557d8a7e306aaa7d5a911554fbe36286c3032650a41c693eeaa8346348bb85ff22010a261448604aa77064c1c68380a817153ca0555278ca6118aa8fd4130119543e09794fea55f039c10792af00e9534621d91b0a98355c4666923aa8eb13cc88154678cfe50c2a10c3410d354ff61c593fca81f5014161963aa81b5534743537b8c2635d2067c03d019d34462a98d1085c31984170464b8a92192a982c6612de544be2a1912ea5d71984aa048b7840222da069c38b01a527a607189e8838f03d40e34ed981c23b620c8c54903214b062a394668e8701843a14fc383ba4b7a442c445007601d2002cfc3087e489c442800f000a4b02931d263256f1c3416b94d12cb5498e426879f0fc64934a0683bca4a71624a3a9264a06b151481a45c98b9248a2927cb810e9947d602c840ca31715c42d3518182064ac28b6c5011285455e345940ea28315bc9dc50f387a2431e18e94b4a1170eac1d480daa0bf14049bd50358ad6169a7c4c3892d213d8610585410b153b3e97586989a6b155c43b4d33813a4c12683c087011614ca66ecf611e0e498c7924cc39a0e34d42aa8d24966f1a2434f4acf871a032406583b12d4d260e07980a491e3170c20385ee913334cc2fa44cf8f0a1d4a111c1df127d07562a985a481a3308429f8c268183120425340238b8a09b42f84013ace64adca8480130b7e516c8fa9539256e55cc137840d07ce09b406080d10a9a008c014839306da075417d8d410d420aec11180ff0c8e4a5c30d86c50702141c0dc817e83ab0e4c1a182e5250a186c30c86c50d0e2cdc478401391324adc0688393099e0bfc13782fb052a004c06086d1099a141c0ea819306f632dc2bb8be519de455c8918ecf053a330c79148998a9a4adc2678b472789133e95b889905ca2b3c136826f099e004c4c183930bde1b242e1945324a522662fa84cf80264adc1c986d1099e4d1c1378b45287610341f382e5159e0fec65b8507194230bc45e84950d2e337444c8c8a899f4adc36894130a9a152429b92b701a20e4c17e829507f6004c3688b47196e31f42f886c90d82170c9de804f249e141c2188c2f099e22f44108697206a2fc4a6e862b1a0107560ea81d3284205848a04013802659c204cc5c50be1004ea60854d0a924adc16580d1033a2d1c86380130a0e15dc7c4918122da462c020809907be11dcaa9875b0df21fb44448455106a143c82f81b5211607847f290f32da1494eb4a8031031e23c2009d253002553ce018818f2d31431e95b8b472982153416580d1033a431c2e183e70a0e3e248bb85f1278a46349a38eed29bf110444b50c7a56e03441c9840d04de0bf414a804f298215342838eed218e0a6488054dda1c256fc79254cf899e02c42558c80a98303041b648a98ab622a2a5cc6830cb1513e2a9944f0771522603c8176a90f14042d254838da21332a39d5dd0be112f620384bd09d551ae33e8658a8a7021c0448384a87731f429f8ca0a85733ec34e535781164d5aa12c201070150860e9816303a946de29f8bd6a36702fc0658346974346cc39091b6832306445d054118afe14c29f4c8cf08c533ee06c8cfaa56f4adcb3853d9862e0c7432c53c7aa72)))) (q (q (ReplayFast.packedGroup 6 0x68c7de4a1b81721a82407c0cd019253bc27f8578803b332449182a11446007406480cd017e032ca8b8a1b010a0224043816b02e2073451487db107e203c4754a29819602fc00a80271451332600e80c9019a02fc06595171436005401383b12e8228a61a382711421288e06480cb14360224043951d07621c043628386943703240658089010e5d0c1d38cc90c39284615082a9054e42824f0c0df25b923f62ff8f16901f53a47ae819f0857068c7ac400d801a10ac06680cb0192007405f95172aea1bb44dd442b91fa003421580cb017e00540448027010e0d1cba183bf070a203613886c90be110ae006880f2e5a033406589e114221bac406869508565ce2508c085010e1bfc380816b02e207344bb88ea93c30214044893d143a1b9c142834b2e820e2c1ca82fd06c609648f648fd901e23f24d6cf271e6d25f61b695a091fb25f447e8993810a022444d48fd802a009c1388993121a18ac47e49a38efe06224bec97d001a032c01392970196032404480872aea20fc377861c932702140448e19132638541668e1a93270b3c1688e9892fb25f4006972d14461c2449e8089010e0e1c1c197410d961b2438c838d122a341c2f888f50cc627fc12c853d28a925f6006897d24b25cb400a8027010e5d044d196a492fb0034b9680cd019625f434a869a8857032c006972d019a1a54013828f08565cfa4bec0cb12f910ae2ff842a92fb16fc376861b13ca55ca475c8eb0c562332006c80f0019226e1c582fa907f1b144c9480f817e005403c480b8a8a14ca2b3c92302e65472071d5931d290036006973d01c610ac2ff89ac8857032c06680c90112021c215869509ea1b24405442b8196009c1478ec10bf626b2071c0cb004e0a3c045808901c6159c75b842b1d8217ec9d28a1a81c7038c2b3c5ff142217fc318897c81c7009406480cb004e0a3c07181511c95038e0658027051e022c75b8475010a385c0438e6501123aac38e8065019a032403d810f03c6159c75e87311d620c3475d880f0af214240c4877f017a038c0728ead0d2e3ae2407c5950b2e3ae473f80e503423f7a2b3c0871cca078c0458eb707c611d4014801509e6143c2b3883f2542109c21c840f1d6520360658027051e0324012880d0dd628740a889eb0bfe17ec7258ec109e61cac75e480d8d8a032c0648089010e202e30e838689eb022c044865c88573aac3218ec0801b032c0648089010e3a5c006842b0d8a1872215c00d1d2e032c0648089010e10ac364861c8857032c01392970c35023e0d08210801b3a5cb9e80650116021403d8089010e28a4a758e532b0640342158e451c1e393472f8e590a1e11ec1f18455061a143c406880b101e1ed43bf87711ea6061c047800d1d8910aea8d94eb1ca607a42fb80650116021403d8089010e10ac78d8e271cf23b2c23a830d09ea1fd495087852546528407081a31d22058c72044f581163c6c1f18475005200542148439081e3c22215c6ed0bee022c014801508f613cc27a889b08560f74781841129de3d7c4f0489b810e022c739810f0ff2489c22644f58bee0214043889b0fea1e1473384f51c22043c7a94e678112021c733810f1d8513d62fb889b254211ec0f4806500f6021c1868ee32546038c0728e691cea546427a4e538bee022c0438ef71cda560c7298ee31df5560e3768029002a560c7af86ff082216547158966ab070334064857e9dc7078c08784f32b06226a514ca292e860db2514ce97145224f4771974312c13b8e1cd8ee2ae87022404393d4ae830224043838b07054f561c483829d8702240438e671c9a3b2c44d931f1ea53a5e34280cb004e4f5270cce191d2e0b4c76156ed8dde171cb76573d8196009c94b8eb5002a5cf2b9fcf170bfa3ad2b9ec29b04ee3a72b9dc0cd0196248c9a48694ae735cb40448ec701163c3478b86431446510c50d557faafe0d62b73c6612dcd360e3168d82ae6f0e2c174831b070a07e406d57358e225ba631796e8ae67150429f8a88ae630e2cb9882bf2d455cc601881992d315cbe2e0802d05860d4ca02937d0fb612340cc8460ae5b0224045937ca45b1024916572b85860e2c06982fd2e5303dc051434f869e04a41ab57278a822132b91cd5d2e463812b92c3290cb15c8e21f8dfaae4309149bd497b92f61acc2f3571f8a52484a11fc23b047e0d52201c4030ea55c7636e92ab27c95c6e1b68dea9667099c1308b32ae330bcc13957178bce5c563598354ae271b440268277048e09cc38b8e63268e0beab88d3f901195bbe33296eea51708b42d245e3a516178ab87c75d1d3d410e2d79042ae1b03ac44254b98d7652e2b85c6cf0da630ec0978a72ae0b1294b8252f98da21b4c97c5709a18e1a62b83ce6302ed5c1611885aaae03201c22a56ff8b8e1962b58c6e72d615bf633f96fb8d32490434d56f99ffe5bd64df869aa58b4414815835f22c942de96290b6aca307d40f795d49f130e9cb28906724b20e247c4568186fa3974b4050f386961b9c14296690c0a21743e34f89a1e63e22b79c09d05fd5bc63698393277d5bbe1348e46addb1a3c30a536b80324daab75c3252ac95ba61338e46a18f124c863542583f65092a40d6e929023a9ab74d6e9053a0a6485e56e9a15e0a8c87a56e580be01840328e56adaf0a9414b8ebe8427161c10956d180be03a418180bc8043) (q (ReplayFast.packedGroup 6 0x4dfc0c382b9003e1a04971893b101e52d4493843f1d2607740778d5f08de0194195814705263afc188814f1cf607ec4c880db0ed603dc714895f00fa01649518e430efa22520a7c31100ca01fc0a792a3084213c427b87a1051608ec12087a50565249e00f86990d024b8c350867d26fe061c15c893b101e52d4790909b138e48649c581d903fe07ec8ce903920da273c4e58fa500aa249c96690dd05320a4c89049cb821e039c01a81a11396024416592ff25a9273e1af96f92241272e087930a938f1a8434c867d26fe061c15c86811276051c061899b8686266a4dbd32d11c215fa49dc6990cfa4dfc0c3893b1c56269c8d8843b1e41269e21f84371e1524ee35086990cfa4dfc0c382b902e624ec8c3843722e124ee21c843d22d50ae645e80fd00f2013c15c8439087a46b215cd1d5086e46d20c3c187003e1a6434086a1057222f478a8d73101e051c49d876b133726444af805b27fe102a4c8c4ff0afd257e205927f27fd203e00a80292e5a203c208493b830e471415c8f151ae61a6433e92e30d4207fc10081f503f640dc8358293223624ec14c805b21b524ee07581d923324264087807f06220d7c49d92db0e863e6c3be849703425b1a49dc0c3124e4b3414c90da924f4bd405242b9830e471c0b9917a830f1a840c382b9121703f447cc04f00f10ae647c8173057123e68d488eb8886470215cd167088645d20c3c00d028e22f415c8f0f08863c040c388e78a0a15da0c3c1470d421a6497186810cfa007ca5a8e8b0a1223840c38eb5299a231474e84c709c215fc71d81d903fe07ec0218e571ce2043c0cf8f990309238634c86810d42007c27f856d0ed61e2411ed55511a5061e0a386a10d324b8c3408f0f003e52d4745818726d232e411e47899f62102a11ec6351ce21dccaaa86531d8e08f446984e10afe38ec100810b033e1e2477a48d3a8b6102a3b9c5330afe1b0c36380c30e0219741b582e6830f18d426e858f0ee63c3423685770a12152428f840b1ce24ffc0ed805b2552103471083db03421164948818685731a6497186a10cfa1b3c6b9844905721c6c26e88c52b291dce28e96708573007c34c868125c61a8400694b5089242546b981470c6a1c6428288d3098e138426c857f0aee3fec0ff820103f600dc81991950a6641a40848653033e44cc09982b90ee5234e20593ff00b65b0435089b727fd2316a6693ff051e230600c932e901b3c7c22091c2828f248ca70867f2dfa148434c85530b2a051a0e0c54318f100360138015017e032c00686f3101a0704165834711820a3c138836d216923060e089a70596190600a80271cd107064d38641101a070428488c1118a032c0648029004a0054044895f0c7a3912462c08501120e2c97080cb01925d044c9839507620cac31e8a1f1275230600a802704e2242a406d501134e0054013880d1c951906314800c8c7b16fc342954b0dde396430a41c3825e485a0e0c63d038219040e18015004a05042a48087010a0cd61c681d2838718f4320800d03860cd4a7295390c5227e219ac02923e9070e00688d3002a009431e8641028239cc368972d1221070631e8127001a230411381c30276070446288e11ca6538419a48e193ea55f44e348c59ce63564a7248c18c7a009400a81410c8353bc4cd463d8c7a266c00688e111ce190406480bf046e399ca778991118a59644609321124d2306a77870711822762462d4ef1322231438388c111f119061c6864091cf032405f9501046e0e4c32048e18406033404580870466089c7ad85450a6214cc2cc86bd0d8e13d44708e670d421c6c76782f12ae6269a470c8e711c2252a473c7070e12289a470d4ef132221343f183b9072a39b2320c085010e525a31ec641001a18f4469c62f13ed18f6320972d13f6021404381cd11c254340068085010e07344708e791e6218f4384959713b5190632088e691830e9c7364641ae5a021404381cd29de264400688d30c8223bc0428087039a540446095130e12231699088c48c83021404381cd29de26440068f311cf21904384863d2642220c3cf8827249a249c09794512bae1342320d72d29de003432089d091a7234c0068085010e0734a77899111d619040068629139d234e006972d010a021c0e694ef0de655cc12c89cb11a6021404381cd13223a441b68f4a93970034a77899111de56e44e848e7810a021c0e6800d11ce53bc00689e3025e272a4f1ca131cf23cc40428087039a53bc4c8800d0c7a278c4e5c62f1395278e3848faf11061e7c4448827249a51e490b89e29cdb022c044808707060e1c38c86cb0a65284e00680891cda41143178a128acb15947db4e95aa1a234a4c8c8d30a86264273cc08b010a021c79c8e79209606947a848e78c5e239a748ce791e621c2431e888324c21e7c41386b5069649341ad82590bea0fec26a89269cf3022c04280871e723ee24d0d5011c96023436484f4921b268429c899a921700343178629121655cc48649a7801a18bc4d34e73810a02249c84e6da8c60032734c2712ae5399ea7193c69ccb3f2c7444e59a6f254e2729c0cd0192022c04394109c9b0a841548fd6801b033401492290019392e1c494529c8b2b3cafd4e19805248a2708d2970c2d383e36286c90c2933262a08fc0803b11046b9400d801a00744dd4a29a9f63eb2511cf57207e) (ReplayFast.packedGroup 6 0x36e434b8a11124e370c18787af05d2021435f87170fe9272e17982e91b5e021435f871706760b2c05780eb1b72249c50887af0feb225444647af9b661a5c6e18dc10d761ae46da861507ba52344fc87f5051e1ebc11c82b6936f0cec1a089b701ce037c6ce92cd1ac926de49389b713b21b4c16589cb144e104c6d28d71112e06740d289511b15104e172899b0da21b4c02d8412944f1b4c6ce8db31ace225c0ce81a51b02284e02c8140939726dc1798a111b6526de4db833b06820b2c01d8a1313960bcc6dc844500ea1d543ac8815144e586c6db4a2785e636e417489d906761fec40d889d1b7e122c5138b651b81289e2848529144e36625b2c4612412119401783db1b6a4114147846f085217fc6d64a2783b61b4c03a84cf0ea236043c18051028206740c28dbb021e05546c949cb85960d0419d89b7142600ec4ec87150e2e1b4c4e58d791ace1114172899b00ea1d6440d889d1af6289c249961b1aee118428485291ac6074c0ed84cf12a23582513d29f1afd272e4ec82cb124e00ec51389cb1b71289e01d86d300ea225c3a9819d034a1d744a893c31b19284e01d8d9d1b4e4b342228d6513974f0c4e5875e936f1a5c35d86b9136e185c30a8483245200bc14649b7924e1a5c36886cf067626dca66828f1b82370c01793bb1b6a17ec50949b7924e1a5c19d834113f24b34172899b277626dc4edc6d10d9e276c509cc690c5e3182508c6d10da6102a4fccdc1054236b24ecc6cf06820db44ec833b00561b4400592971b620a646e249f7a93a01d24fac6cf1fe927661a1801700f227624f1c1731c11276e4ed85fd0bfe37f24edcdd30bf637224ecc341139f1b3c1b68d5093971d5403a4991a59e1272493c341124e26444e586cf06da26dc6f18de11bce110493e8d509397264435d86b90d9e0cec1a089cb0d2e0db46f092f90af6006470849cb9322249c36886d3081637c24e3c40b1bed26461a08991088e26da4c8c341136e1b3c1a0843906da378c4c88d50936f1b3cb8d499b805e006ca734991924e0d0c7df8e0302e6379a493c927088611144afce091aba05cc6f5493b80aa4be2493c6d10da6102c6fb84491aaa37cc0b98de08ac715042b148e18dda19f4b04400f801e109a462c8c52192441414c8ef0918b2314150829b1d35231685182a71d5d22964df824d208922563ed81f906fd203e10f85a88f4b167c45147a3843e16923d0c7a10f46386c14f8e168f470a841548f6e8f433e0cb538e28847f3304670423b828e1b3c0a7823b240a08fa3c4cf972b223a4a3b9c24904e513de14d82a11d51134e1738419a0de0a8473e42e7854e0a6c73f42b98afa394c06d423b829e08ec37f81470b2a08fa145ce330516390c14e8fe28517393414f8e3081c7520420c80e28477053c00f81470d8a1b04a90823f04824f8c10081fb070e053c0a3823f0b2a1c143608241094a08ec1e482e6847708ec37682952a42053c00f8147047e1b0412093e303f608040ff85950b3212940bb97070a220a2c80d8565217641cc86690ab20a203b4452428b829e051c11f85952a42007c360824127c607fc11d859902ee49f49d381fb2e0e073438c86cf28261594182423b8e321b3ca09823b029e051c11f85950e0a0dac093869b0ca6199c376829526fe059c7d8840b04e63374145423b829e051c26982b90475134e24286ff1ebe4c0c4c842b9829e051c11f84ff028e053c11f9521003e1b0412093e30ada1bb436187190aa61b3c27291fd0cae197433386972a9a1c64367941305711066a4082a5054e0a6c75640e39422038a15cc71909ca139c02c8127052a47f493e92e51f620a2c20c84d329020ae43188c0f1a1e2cf2269d481057218c45d84419857234ec3189480857318aca40428b8832134c1458c6b0572319a269cb6705722d9220ccbcf179a0ae631294808517553cab84241a7b21a0c34d423f890a4c0c2bf423b8d9e1c6cb67854b2435053e367823b0e361a640a786ff0d8a1a040a3823f0a8a50942c0423f8476053c37f86c50d321a040a3823da84a15fa11dc01f0d321a0497186a1029e1bfca9094b50d8a1b0c0a386cf0e3216aca06921b0afe07ec2998653070d053e11d93a7029e1a6433e86670aa6140c0a38c3118561b7c39188ad0e0e30a42d78c23184212ac611970316b908ee34c86810d42007c0a3880f047607ec4c8876b047a0ff43c4423d847607ec40786990d02051c470858084771a6434092e30d42051c28285030afe030c100823d04761c649e4840b27fe56349be423b8d32051c4738503047a141434092e30d421dcc9b4418792161a820a7c6a11276242c34c86a10cfa4dfc0c382b90a061a6433e937f030e051c12082010476053c220843d1df21a84971893b03f639d44628eb90bfe0d7c5c9841909ee13c4087807f07f60194333855317762e14188872311561f24410823f09a604c43d1828a84834b8c34c86810d4219f49bf8187057224ec407801f01b6051c4db423b84761a6433e937f030e0904220843d1cb5090611d86990cfa4dfc0c38927087e398211dc6a10d3219f49bf8187057224ec407868125c6007c0a381ff136e036a0a7c01f0d321a04350867d26fe061c15c893b101e249c21f8147029e3bf49c582011335053e34c867d26fe061c493843f25c6053c1af82931d7d053e35086990cfa))) (q (ReplayFast.packedGroup 6 0x1984b704f4b8e16433a79ec6632dc5384e3328a249703384c5c04acf802a2b3a79dc38f23753ce61c496849e6f15d4af54f358a924afa62ac4831cad30fe61f8c550ab6312a799c27304ee091ca544f3181ea40ba6c3c5291b0d3cbe02b926e811f03840474f2d80aa0fa420743bf877e1c6a793c3230ca64fd2209c43908251dbe0f687210edd25764ae91749ba71b043648dd2864b0c941494e339c660bfa2b1c20b0ac53c6e2ad92529e331524a8f4eab8c563aaa78bc7d706c53c362ad8eac9e0718c437484210b5e3bde14286069dc710b430c4ecba47a38fa763c57327713b162ab92529d870d0471991ba9d6f1bb4a2195752ae60c9c4f242b18c520a141584ead84163992755c6e90842566a752c54d072251f46c04e9b8a02502a74cc54d25153a5e960964928293a462d796b09d07121c6b54e7f8e721a5c1ea4e7d8a96417a73dc6d328e139e62d786230c0539d63158285223535fe1c78d7e9ce349e414a837e829f053c7674e698b5649f40bb46058b6e19a43024e6783c2077c4534e61871a425a72dc38b05fd3966b8486a09caf16844514e5389fe1c123f0c7e106c539461278d749c9b1b7437b4e4584ce179240ec8612d61179640e871310ae1f442f24e3b8cca09a442987c90bcb5c542f24e3384e64ba413b4e31a3a219724b5c02f2cc90cd6100873112d60cd424981930b01001623780049c430774108496b8a9215344b54e1b8c421b649564e1187e648a2706c54321a9382624084609c0711dca514dfd83a601440e84df3817e032411b4df1a65248941bf4de9871e5b3a6f3c1150335378e02893268c4f189c2818cb69ba70fcc2184627950e152c2a38ca30a6e137c26e8c99186215dc64686db0aaa12cc3138d2d0dea22244438891106a20ac42592d909f2511c0cf84371fed189e3168cab0c4e17bc2df8cb09b931234ab44dc399de34da0c6c56d031936fe1338d9306b536de6db8dbf1d060a6483b4dbf85460a5c73f4db7a0e239f414e906e8083010407081a1276a06126dac5771b5b08043a649278586249a6d3cf1927fd13de3308c948833106489590e505323caa20cc4f71d820a9c85842e79b4e0b9c20c8da90b0e42a26d4d0ad05423a92173c2e7054e0a6c75e85871d71369e6d3907521c6161c86e4da79b4e36a414c90810b0e449a6d4ce930b0e3ca26d3d57b2241369633e95849b430d043504d9d8d064e1a355c6ab23e136561c981d09b27540c2f34d8d8a9616aa6c5ce5106fd358e045848b29650b366b18f831eda0b347be4ceb99d6156c6864d8783f656da6c0c391285935fe1a083d087db50c41f686569af74504b8280da9af30b6c7e483548c970e34a14864b284a5a6a6bbc2010afd35ce161865c9ae30e3436993be931b1c2c4c64d6f88e207b44024d6b865252da6a8c0ed1aa135961c883d49ac7358c89682d12179358e16982cf2165356e07793b299c301549ab4a118b2e3382446cd5b111a28426adcf331ab63cf26b0c3172b19356e4468e0d05420a9c6ad8f2e9abf093c1474d5ba50a3cb24edc0ff13b5354618492a29a9717042f94d2583c253125b2c10516c928465088f3c99c3122cb8f4cc1891614a42304cb9890a16542bc4c6b8e624cb2633c0c724512f3639986c10cad27460f089d0885318042144b65863a4ac2530c437271111a6329939908d128461548e0c83fb07f40a849f982024cc24fac46d07be115a4edcfbb23fd27661da821493a311c497e406780ce03f406d49cf83be0c1c40249cb81020c3495149b7890e1cc42ca857e93374b4ca47492787160bf2477c0f109412256afb8078911b3cec0b98f34910b0e4c04e81d68feb5ab4a4296688edb036c8ab876d27711ebe7a58fb28e8747a45db46158716225224ecbf3025e2982225c1a5112d06362a4818c85e723bc09789d080db01b4179844b1a9612740b88d5a893b01b46a8844b85e6112c0b681731b51112e1798da102de37a2179c06d0682273c179816913e9104e1ee948c85e70d04367836d1b0e0b2c1798d6b00da273c2098d9502ba27d2209c1a5007a1b3c36981dd1fca160c28389f4861711bc24e42f3868201b473189ce837f47ec00d9626836704243a1414d83ba0532036c06d0d9e0d041b682a71bd501b649381bf01d601b40d986d129ca26dc19d82f3061635c4442875910361274235847108de35ec22594b4861701b420981b285e706fc16580eb25b906fe493806d03660b944cd89b70d7606fc6bc86970cb20bccae98d7685e71a5c6bf82e50d7619646be8d690da2539435c833b0c860bcc4468615299a276a179cd7f0e2a1ae435e81ef03e607d46b1852f0e6a35bc6bd87210a1e34920dfc2cb13c106ce03682cb1ace037c49392dc80db0bcc3d789f900da111449d8db280db27e43d789cb05e626dc19d830b033a06cc0df8d991b0200dc085806d092a1a64248807527b61d440ec9308861727e403687af13960bcc1748daf010202144db805f13b21b4c19d8a271b0200dc508801900aa36cc3fa8491218e4dec9ed8dbf1b5a01d40ec847106164a223facdaf0d7619646e195cd08e636dc1ef87f494230d0c05149f98f5e0bcc4ec86d31b6a10fc6e089f914223604513c0510281284636886d32e1618bc45f49f9936e0ba435f81b30fb51fd6b0d86431026201c22b47af85e60ba46d7833b0596) (q (ReplayFast.packedGroup 6 0x221c415820529de12ec2a38b6109d6102425e969515ea1ab43518c4b058e00c498391ed0aa6050a625caf5188b1704ad54af596c2081425d916d288a140c925870917a231b46228c5b1c7e224457a884b18964fbc5388f610aa644c257ac70918c631b410285470da61c3c386941319a22bd2625c01f0976151c27594ef0da612f4204967b2d2a00c436681992c1d2d86b5b8b609793140c37f4a69803e151c25d856b0a0258844b78f7d0b464cd43608a691d2d2d865e4801f040a53bc09389712376151c25d8b610a660dd432e4b61803e0814a77812712e246ec5b04bc9ad9e08125b0c45f1f9229a616395aa92e31c3c384870d22aa31b24b7c01f0ad63d6c932896c8d1f1a3cac2496d8ad61cca1b4c4d124d23d82102c70b0e1231441b482051896492c5e4870f0d461c34ad78699028e0cac24a8c53280248fc3f58553272a0eda1b4c70b0e1219fc62842058e161c24628867f249e1b04362870b0e12314410280d501b20eb41628369005a362a102c01f270e1c2c4b893890e7215c406d80dd249e1bbc219870918a21b046278b610d72160c9258bc912de25b426695ab27c640445348295296a0a146ea8dcb1b3e371c6e6847d040a0c5499e5389803e4e1c3858971075e036c2528698a70f1c2c3848c51249e1b04a02924b018e0d1cb03524f8e161c246289387249e15bc9d45387875a1a4c39a524f803e1c2c9258bc90e1231444b886af0d4619fc9fb924f072a0ebc6278b6101b60a14808836306564eaa9a5c5cb2c15492e384870b074e4d2c9c3856b18a24fdc00f934b270e15ac385870918a215bc2b883a72e860e243629167058a036c11a924aa70f1c2c9c3870918a24d2c9c486c50d821cac73793919b0e195a9c4c70b270e1c249fd8c50a70f007c1d39743270e0dac7c45387803e4d2c2ba8573074e5d0c384938718da4924ad75387803e4d2c2ba85730aa60e9cba1838924920f5410195af26f71c3c3848c5b1d9631129abcc21025e29929a5c3a7269657540cb801f074e1ce4ba1838922ae0d1411783d4a6971c2438587b318a14cc628292649c4b007c7129429057e49ba8fbc68f2a91448e38591f6a1bf12aca0f503d895604bca654f23a1be3c8c14c912286bf449c1af903ca65f04bc918532785560292990c51f1a914c2e2a2871aa613151ca204f5f9ebe13fc361894289a7134c83a8e930532420297fc789034a1e82839c39520e54be608792f8884f11bc21352fd8a12118297cc509030944468d291110bfe466a970c1d11d02073296ec39305ed4b6e38491f8a0e30d2c83840ad815a01d296cc4ab0e0e534a96ac1e104214b3e2a585a2a33f0a8c75d502da33e40b295fc2c7070932b602c8caca56350bca1b4e0f84b2518269cc37d0d99269e4d38d390c6231a24d3c62b0c4a319248ec91d1e4253448e2461b8d921b14365861b2c1a383a48ec91d134e3c52953d5d106ae1abc35a9422a3c318948f0514d8a9e13b284fc0fb02de23e427650058a06516208cc6d30232136c7974cd78b8a09142f84a299566432c66b4613a3f6184a511ca231451184e30986989e8b021c8a64a23944606940cf8f449f4b426c7d293d7200940267c681a5211d3e9e81e909f1f4e4f5c8044c6787ce319a475c43911d5470e8da91c7086e47527a8c07d01063d42292c52509160fd2830c58723853e2e8468f8b03424182948c38b06fd2e6636d8b98a51711b424d92cf01294a262a584eca33f467c279919697d712cc5f5526f898649ba93fc2270a9a3652937c4c100611f161da87c4a4db11cc25052658e6e169474185a2a4a735cc2469404a093014c13b5011894a1a72805d00b03b6078c808500ba092402a91ec5cd0582196290dc38b242f0b0c17d52058a8604bca944d8b9b160e1a8ffc48d2a4d47b60cc84c3024937be0448deea3a301fc95351c388da03bc692931aa38330ac63c83ff1949179e2d782670bcd31262ab8555189146ee2e585cd1f91459e1d3913387120dfa898c39d1ef944b6860829b21f1438e3839454a1ab07840f59012826b04d40e650cfa32257e488250cd98fa150c54250b58e6a431c39b50b381020c0c95150b185865662856c6c50d92185a854cca90cca2c1a2dec5bd1682198c69e50a1aae60bc435045e78c4a179a83bc4b30aaa4d2a839c6df0aae49923f0c7e1077141c636e959ca0df03ec288506d8db218a437a506b891a118272dcf591cb541a6016801b0281405e91b8a1283ab080c0ea45dfa056405c2ef90249ea7099c7a9505f8416526a828c29501c540fe3308cb4a067082c09794b0a03744c43c7430d86220c348734359a9e20d62806c36d047d3fee08e81fc9fef4874b3186569feb1b6c25985550dea592c27c4b998dba1b5c5cc4fd793121ba45e04fcb99de349a7e4c137027a00c2047c1db011d3a5e2a38e969d07040c74146058dbe1812313c54f0c4d133e0ed84ce936f08044db4fc18dc257b24d3c43d134d3ef61c8966e9f770a8cb6b4fb981025b4267bc47319ed34ce1c88d32830717440c148758e0e21d25c0cb810e993ede2a194089f6715049f54fad853a530a6a7c4751a9d374e35d8dd294c311bc5304f9985da49b244ac0fd11292686a7c89a09f2f037cb2641cf8682073a7c1c19f2b7d2b3e0148ace9efb151ca0a4f6f80fa59027acc0f9205d3d5e1c694f29ea7) (ReplayFast.packedGroup 6 0x34606883a72e861a3c3d5c36b1b8d1a3e06883a70d1e30d461d874d186e099c70d834b16bd18fe1a2863e8e1f1a5c39c4219874e5d0c6b28fbd0e1e08649f78c430e691c3e1d397431aca3ef410c8c430ab2544439c86c1090a581cb8841c3874e5d0c1c4822d0a9a36041ea8345067a070ca01818b0c7f25fc621863e8ab30e9c2ac967e84371cd4362916683873a640e185711301070e2a6821a814f03dc05340d1984203445e1411984c62774199885b0f564782068c1c301a21a3c094896718522334356879f0e2621543f58def18561d340a3839502321c3a466cc2901a204a438f86790e1e1e7c4268855108e37bc615954b1702154c7b088cc9bdf1894964496783861a3c61480d112ce051c046496782521c7c33c8967170239143128c2a82335ab40948cc91459007e00f81189bdb007c6f74de5803e3d126ecc01f24dd375600f92649b9f007c7974dcd803e42d26e5c01f1f91371e00f8f889b7b007c7414da3803e3a926cfc01f1cb1367600f8e309ac7007c6b14d7b803e35ea6cdc01f1b39363e00f929c99c3007c670499b803e266a6c4c01f2c012d9600f8b649ad7007c6b5476d803e1db26b6c01f2e6d354e00f97309a8f007ca0b42b9803e0ae2668c01f208d31a600f924098cb007cb7d4c63803e5a4262dc01f2c2d314600f96a2989f007c8454c47803e4602621c01f22ad30e600f90c697a3007c7ab4217803e085a56cc01f15b116d600f85b4979b007cb4a4bc7803e5a625b4c01f2a791fde00f87f696c3007ca5a4af5803e5262579c01f29492bc600f8ef28ed7007c3b54aef803e4f6a538c01f27c5299e00f938a9347007c9c64985803e4cda4c0c01f264925fe00f9248910b007c90c40db803e036a018c01f006121c600f91e687db19fc16183ec8e3f19fca0282c30d921b049d287db1b0e1cca347c1c31852308c0688129095630bcacb8e3f0cf21ab4443867f0d1e50146158b5d0b5a57a22acd6bd0e69070e30f8c2f0ab230a4094864f0e3e21343cf8889249a208c0e18a6487db0fb4399471f8cf21ab4381c67f08460b0ca0283ed0d821cca2accc29185e007c1c694d90ab221c42a682270252133435f86b90e3e19148a080db1836049c44286ad2b2e1c0a45fc665117d156600f854d0ad64fbc79b855892e3155476548bf84d2481210dc01f043521c629d8c248e1f31042558c5b0cc2556c09494d28e07334457746ad8cca2baa33cc6611859193e2a18a648bb7565c62144238cfe15ac4b684230f661b0cad5837b2c411736b358faa8b8f099c2b9c5af0a5f0d2caf4914288f317842ed94be88531b6c62143f586d654721f6d3a5269656aa1b8c01f0cfe1a64ad794e1179a195c9c686c127ed0da636183f50a4a4ea2162c38b256104a6094870718610816161963b1ae502a6054952f00a6352a0c4c3eb0a5904a6384924b040a04a40c486cf06d22f4461c837120ce154c2b58c5b1e320b1453843718e12492c1b48bd1072a0dc462d820503121b3c78c8a71025230e48198b6886e3062437582050ad625b400f870906d225fc0c486eb040a15149984369803e062433f94e12df50b1638786ad025e0da20c4c2c5040a15ac2a98709031231b40948c3912e204bc093837126f50b16384818918da04a461c82050e1e1ab45b491e9111220842688f3505890dc6538820326e90b160978a70831306242e081290cfe516ca18418982520fb42838189024e102c6fa926b03cb30ec3818c6483130fb409482050e121c2c0f2840b031214742838dff1bea0f7c33f93d1274a382c9bf829508f237e46e78459253610a20c4c1e523ee04a4102840b07da1c2c33f8733179a141c36094650a46363c6fa8e071c1656ac6fc8d9b08fe0a541ee810b03ce373c214931f031107961f6812906e2141c6c78d470e36504c0f2874d06de41120f2c67f1c16538410285750ae604a4384870726fe37e423e852f003200cc0f293a51bb256ac294830f0d92102c1c38d9b0cf237d493c810b10e20f747b28dce83cb007c23e80650e160b141ba836f01b6366c6f680dd00fe07940858315134602f2297c129071a22fc29785cd04f2099c6de452f803e19fc705847d00ca04a41c688bf29c256ac16382c506ea0dbc205827901b6366c6f68df51b7a037403f81e502160c5402283dd04be4a4a1b8c2050cfe1ce439986c30d7214bc1b8871a87db08141f684238a8a15ac36386c10a5a193c4b643ed840a15142b5867f0e7256ac4b6836f26a1050e1c6943e8253081425d854716c213ac0948143081e081425d854716c213ac57a814307d219fc1f64143840a2d84a228503185e081425d854716c213ac02a8af52c56249c094870f0e1a050c57882610d51050e10284bb0a8e2d84275805515ea58ac493801b07f61c3c3868cd100d62bccb7685c71fed04a65b08205097645b4a228503028604a462e91e916c504a60a186a30df2007c925820529de2d84a22850315ea151c25e84bb09d6102436985c12d2a1b341b686ef25064fbc5e989851302311c6348a731bca36241058423025a04a46d1815902de3cc48f68d531ada00c47cb82392929050e533924b02862f1a533c20516c212ec8b68c27003e224c3f58891109608145b086d309762bd42e094ef0a8e13ac20484bd2d2a1b349f7814314ce499c7b08c4b872a154c3d94143803e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd4444854b0a0241c4093953109da0fecb0e8af30c992f16384926c94af12e47a04a538dba1bd4443882b111e218c44487c927ca0964ab98a532a1e2f145f48ef717dd294e5298a5914ae0d7452e4f419e8218a436e86f5111e218c44487c927ca0964ab98bc317b22f8477bc5b708423bda326c7090c9a21328a6c7092b8d3d06314962f0e121b745ef86610ded13262a39412897312e4a4184c892cf0db4b5444c9899218a436e86f51112214c5ef8f411785132631484b90dba259c8a686f51112214c3e484c8a29b2f5c4b9c2270a9a0e4c0eb809f1d361404aa2914c92cf1b7409395a689732f744b3862909722f5c29f8bd909561b741a58973294e2f824b3c96717b9472e093924292cf12e436e862917be1c2433091cb17ad12e64b3813b0e121b7425c93f12786590a25cd6f109714f0e2a784bd897a064c92ec4bb24ba56a24b3c62917be153c4b353bfae6a2e0a678c26727c91ed62108606827304fc09c8d468e8326fc1498fff19e1142e2a08ffc89931324b2e8ae28993099cabc44b98cc62b721f0c66123d2221c38486dd069613249f842e1aabe004602393f30b621c2436e834b29fe097ca0d962307c2043400887410f6a12e428582e127c20c3c15b435d89561b741ae44fd83062dd21aec5b7294e1084303835d09f94ea694e8a40a4db198cb9345d99c9a14dc2ec42898b6e19ac1444ff597225bbc5654a6988423fd2466d3a914f51766ade83fb0bb223324d3ca69134d03c6078926c9faf1b6c7eb46ab8d461aaa109c0ef042500160738004840b0e2c1024f5180fe3d429dac37b2d014ece3849406a7571c1ca6a43bb8a820eea8e5c53f0ded35b60428d6c8d571c3435549cf81da273a6adc1e11ab5084e0f082129e7b56ec7b74d53ae82354a631d72d18c53146b4b8c509c4b0d2c79e49678df622243e488530e1216c44b392ea97d746e48e5843b1e51136e36692d309b647d2264c5b12c3a13243a24af394b614f460043ad875e0eb4579458b97d62fa20a1c54926ea050c101809f0b16154c7125273a4e629fa2e9c4ab0ba54ea629c8a7c8383070454053a586964cda1cfc3b5073d4e8602b81cca7331b7436c8bb09a57555c6955147832e451a8f3c38f23ce073a820c76b05ca18527aecc430d35186e35f861a832b0d4c1d78195070d10ae7ae8f47085641029c3d38718ed4dee36c937a99d733ac2ab93a0a72b1b4448847498e92326a9c8d27d0be94e365b9853f16d9382e30c95cd0a5a1b0c705538b948215045b9538997ae150c52a53878a8629fa3b7c47f0edd4e063839380977f1c1c3848bbea7031c245604df596da150c5204ccfae6637d46674c47a606311a9bdc6db0dba2e4a998c341043118a63148633266230aa9a5d1e705ed4cde2a1812f09ad38ae7158d40a66318cc998957304b256f45ae53358a965532616caeb0cc630b2998c6330c5e30a2992c6d3263f152ca09531d8a961b4c9154e2b81f20bea00ec01d1c563c042218f0e9dcf3b9c775844122e94ac68bb84411dd907be0f79486a53b14f45b8529b974a066a939c53d192125ce37c888910421f242df85ef2ae60fec12c8972a4df1f1c3e9923a9dc73b8c34c526b8716185417b82fb0d7e0aac9ae52698cce28f459044d98da217b426c526587263562927d56b27021cca925c2590d514926029805703ad49162df957507ce5992920c68b0d3148fe2a69244a43358e40bf52139b9645b2907c3cd0b4d480e29e8c929cb7396c2fa50d785920c5c86b51f7993a1c44a928a8089b3136436651eda60649ca8f3d35d05f547863148c2aa37710246a342498d9209242f851818aaa34c28abd4211b4236f46bf51558ab63d828a3cdd90a6929a6317863314d1450e0bc817d0096480a6c6c50104663632863c6c70a5942d606196de9d870e3c761508b860a15045995049a8724c72823c00d20671dac3504ff78cfa1a627e4c3150612451a7dec9a30d313e262c886989ecb0f9cb314f57890a1a622e4c6190c2e123c2e44f4585ee412417d4f31947a0eda797c4a301b53bce036928c9d4b166c34c46798cf230a274cd46b09cd24a649484a50d413a0e36b85390aae48fa72cc39d0a5938f62418e109c63080406d49718a7225c26b5c2311ad525be2a2896e9c171b1c30b4cbd8a8632f2703c561096614ec71e8e3e940b15a42968a0508b61174ae94dff827200c21acc4ab025e0d642684df98ab63b2a6fad7330a862a9a171c38b281d06a60d482e28c9f193c6104da3869659820ead2ef03aa1d3a6bdc5010a961692620cc3f0aae15846204c6181a230c262bc5571cc9313612692a4986b08b46b24a6d845a53e46d18e9892f30e9c9fb967f0ab2484c0fd92f51e7104f617d921f2091034609e96b701a11ab633f93f70f661b143609391070110a64bf95ae827b30bc09e84290716176e3568c288853034473d8c290d5a1c7c33c413dadd204f4068812918ae35c42ed8a6c827b5ba406886d30a96504c4bc813d0a02313461a8a6d0a7a10a46fa862918c21bbc3228d7a9beb15c43d14c35871a30d22edc5410bb529a63148c6090cb19fc34c41ad835a1462428c85110ca4c1209ed531027a29a2214c12908521bda6eacdd50e6536065328541184d34b6062920e986b04ec2a782270a02075c2d58d1b2299259e1fd88cdab1e506a347c5391a59) (ReplayFast.packedGroup 6 0x43ec21f90fe91fb598c771488ba36a46b42248f0690cf0cf41e182c92265217642e89d51d460a7485d485da1e2467c85547dd8e5a1bc211ac23518851ed6a8091568f633ad421e8eb88eef17f447e46438c86476a394c2e52da51b6e6208c3f1892317a358c037006a22322ecc0e70429007600e891c8ba7473c8df8643226913f677384fc874325741d08e2d1dd513f67789187087e45ea25ed37f295e1482229c85d103d0e8689484371dc90ace8be91070bfe46420e8c7a7056506a638892d7066609840d44143897649741f48532825714f453e401180222de40e88143290604aa0e8c1d1002229045b78cbd16d907460e8812a8287050c0088b74869b1ca45b641b1864e1cd20a1c5d90256004431481430ba6222442992eb07f606c427e8df4836314dc28092c109da04ec9d4414382864efc5b786db1b062d720a1c5011286050c36a86db173225bc94e8a44828758741fd92c1275104c6524853d173504ae0088777025614dc9c6938b0d6204ec25e412b8c5200443bb81b10e123ff4b648b6d16e6432c60d8a4116de04c409581270df622444258889106a208448d8921123e12ac91c83fb2a722ddca53834d02862dc44b8936523c64d0422996c4836318a4008870903625b247fe41b1859618a400887b10df62904444889111262d345b9891f12361e3442587eb04163d8493383bd0b1a154c23881ed060e0cdc05e8d6f0fba1d6c0d8812d11423ecc0c095a916e251241d041b18df622243c689af13d206c23d8c7091ffa198cb788ac68eef004431485d9271a4e2c09d8b6f0db61ac498483fb2c3a2dd2358d68b16e5176600884d50c521764384879f11162e6437a45d98e121e7c44586f50db64dec4968b808ba71bd436d8ff489ab19845ba44b9946e04bc5894011802218a436e84b90dea22243e4965d160912e600884b90ba61b7431486f511121f2426a45d3a64a174a2eace6305fd174e25c80110dba18a437a88890f9213542ec862900221b7437a8891109612e45418c9f1912082c7b094470aa644c464a44d59506543c63d44bf8d62135225cc01109721b7431486f511121f248f2927f032632544108393008e329c4a18c7b2c2202c225cc0110dba18a437a88890f924794448884b0eee174c64f89b30a7e12e438587b089731b7431486f511121f248f2889110962084b8e8259097e12e467689e7028512e625584b92471174e3bb86dd0c521bd444488210022327c6538c890a7e48e43da870d0baa174a3dac6dd0c521bd44448821193e3a140938c9f0a7e26cc65386dd0c521bd4448884b1e961ec60a18c948eef0044b788c7a8bb300445f144bf895a5b3425cd41b07f616b42f944b78112021417e43e19cc63aba1ccc6631ff90d762db86692d610b86739876b2de6036a15bd4ef1219011e2a68d588087597458b40118c52011c02180112e3a0964ab982b721961b7437a88871056223c4318a6515020d7453c42b78dba1bd4447886318f2308463882b70b6e1ed2023c0472906004215bc28518f10a262a48d58808f010c31486f30a0e011a0e8c5010c52011e3798a5a80871b7431486f511121f2437994ff024e010c1b684be8087010c36e862900225c7412c87092ae6011c6c091f703a229e42a08c8283a31b7437a888f10c63bda023c4b90c525c7412c80112ae6010c36e86f511121f2444387d30696224c3f588911096223c431804714f2321c6418995069e0a247b092cb24ce082c1cc858d066e0a5c238876706cd011e38486dd097218a4b8e8259002255cc02186f50696221c02381d1056e327464785b7096657a215bc6dd0dea5c74448884b111e218c7b092cb0aaa309464985b708420a5c30341d18e12299453e8a8114f616dc83b40478e121b7425c93f10cc618a400880430dea1b44448884b226213242a98a2f1ec22592021d6730023176425c81d10c7618a400886dd0e124e1c9f840118dba1bd444487c929fe5c7402188870fa60d2cb1188670e1219842d8961d27e6011c712825f07c24fc4a0d834f0a7a069c00884b52ab21cfc1cb87b110120adc982966727c1074637982e10dba18a437a88890f9253fc093854d044e0e340e893cf2916259a170c2e10bb218a425b87090dba333c9f8863bac4a432c54644b78dba1bd44448047225e4532170c2e10bb21b7431486f51122212c44488350f92221cb8e8259096e023438894ff024e0d2c38486dd1ce65894aab8c850956050c3a28c910c76478a25bc2e10bb21b74384874927e10b860ce8629008f1b745da961d008e1bd4444886727e616c433088870fa61f24384834b29fe097c9f8941b07c2588c17084b5096e1dda4a1c13b12e51766379836d0c52250c2ec86dd097218a437a8891109622240468a532e3a2ccc1828bc51ec22c742a9855522622ca2529c7090dba19845da908b1c991766369931f09725bc42ec96310dba1c249f88c850dba18a437a889110962a34aab8f610aa615548988c908bb318a436e86f511121f2438486610bb25872326d28d236633ec92a8067022512fe2a5850109da12fc84f92188973193452b84b90c52294a52dc36d2319294e379836d14a6250e280918c8b172c6c2c5464d8c9a12e431486dd0dea22243e4894314b6543c5f649438cc21c249c48e4c897f14044a1817f02f612fc10f81508c9b295c25c86290dba)) (q (ReplayFast.packedGroup 6 0xe9c3d9856f0ae210a231cc6290c71157e1338cb50b6219842af46398d5618e40238cab207e5ba20c6d4f90a9a28140c6463992aa18e41a08225193926a6161972b1db6322400b801b261218ec3648e2d286d18ee6b9925308c118e64aa8341193e4b0c44487c90dae1c1c069863b0da648ac29b8d4b12aa327c1a08f3b1092034c31d86d3245614dc6f492c3110e47ac36b87070dee0d04b0281cf049a011c6958ca719222dd44d485571a6a199c31c83950d3a365c97a9201223918ee96188890f921b5c38389190c76352e37b8a298cc233c45bc463b92321b5c38380470dee18ec5144c9f92aa0d041198c9da5ea0e5495d88788d571aac4aa4afd935248847414a0d86ee16d2355c34101a51a9635586a50ded2556314895515fa25540238bb7141a2d0a582c6dd25552bf6b778b0892ab011c5828955258622243e48afc960b4b0c44487c916021a3cb744a33961e28cca878ad095fb59745ba44eda4fa059c2764a6986124cf2517d3e7289125c61128d6492cb03fc6a0479d8f3a2272347ccf11d1d18de4b88c9a8b735d0c1e9822112fd163624986988b130064148450b9922199457e428987260a2225ac0e52515050e2a38199028510762e0865d1b92566220dcedb1a950da661686f6869f0da432b42658842107464f8e9c82731b1c09c96c2825b10240184047825a011c1a793ff00224cc4ab98265039d0d3e9ff8047011a04b2023c12d008e0e447514265a842368412dc487265104b6096826516da3a8c1a78f3b109218a4ab9812d04ca5ad437a88870fa60264148834118f2217466d82852d6605c412d434f8c5204b41328a0d15f10ac609782b084cb04b41328df50c520ac40978a40856353d4a7b86f484cb55cc04c82911d4618a436e86f511121f241a5959d025e597451783411e762124071425b872a4bd2104c12f2c7e543a096cea3025a073c1268f3b1cc60d0466d8de92ae60e3c773862910ba05c41ea820916e62d745bb8b7114d22dba104c395049a336c42e81711b6e18a437d88870fa622243e495732d660a146438c9d19262a049b2819f29fd04b62c68ac70c521634751850b0b1a04b47738637041255cc31486dd0dea22243e493e504b60994388870d0696221c3e996231122212c44787a9065623fc5818a2f050a0ac41a796b306ce01cc20d831503d216249498767096a16e4a0d4637a7fe25922c6c629141a3b9c2c6866327fe2de2304c4dd276104b6751812d0c1218a4285c637145e142c1c4870b2d9e2bf231bcee715fd18260968ee70c52163637d92771df90b5e1c483a70d5908269ff8c2c825b3a8c31486fb11121f2416b863715d63a8c31486fb11121f2416b88911096221c3e987112ae63b9c57f88ff16062b1c51786d9050a0d2cad393e5069e04b4b598367024e096c1ca81e9288a2bf420d86671f92162434e84950b1a1a3c104876688370a1444387d3111e218c3048eab08364dc231bcea30da218dc6168ef71a9518de75186290df622243e482d7111e218cab98b03158e1b641428afb1d561084303863727fe2c1216bc6d104c2198cb2e8b791a9602a4aa684dd21760b5c7b54efd84c259749c586a89def1374aa64eed8da25532387c63f231615c43874ee79d461b4499a4235844208d2772c71905fd3b6eb958055124d3b060fd80da9d73087c1188d9a9d474ffc0084a0d84c25c720bdc17f02f607c40a846a38d462832747c665158d38de7ed8e3705323f426d4cda9054e0a6c75e47a3843e1e8c0ff8e689cff3b6c15090f09cef0274ab14e73803a034232dd4652ad6196a726c487090a1ce264fc41d1ff23ad2428c8512af10fb61618c9f07d938b630a819a8d27212499c801c8d231a4c34880da9c4b14fc57c4321818a0cec190934a9b872a1429e8c969b07098c9114d018d8e195a5dccd01172e1b945dc4d018dce1ba46804d43820a129a693ce771b3d34862108e749a2705440bb4cef82e205cc4ae4ceb90e245b20f2ca5303c917a62f48e8f0b5e350a0d8c28f24f206c2667ce090d31327e36095aa992b1cac7be45cb8cb2196c2e5846099135cac02889268f034b4c3c046a58d4a488a5ffcd1317fd320ea0c8cb298bf59dc7214c4d8e0e1c2c6934c4181aa0b2460d418d831a036a61fc37f0762306e1bf81f907092fb6a3293590cad2fa6a5796b90d312ed68d08439232d2c6e0c985490982117c2994af381b256ca541d1a52336110477f49c38bfa17ec88443f98d861b041fc47258dc61c9478b88ac93671c1cb6e49af936626ba406c80d0892270c7894803889e200c37a48eb91d6470a52dcc770cca2be2475c8eb235a10f48d44a579dfa467421f919894a7294c52b8cd89203538c4804a5787fe32a2529c3ff18f9288eaf2853493cf32345b7839b17b127562a08c8e936733ac69085551a0526be6758d30935b33bc6e18fcb0aaa34224bbd359117925ce1ff8af892e30ffc63a4643a3a6190c89c442b885625da4b7d09b087e42624b3c8bd26da222a4aed2ff051522364d6897708763d34446895d03423ed24aecfc508763f1a445c88b12ba110c2228f2492bb3c7422391d4928719f49e88c4d208924b66278e7e8857288c14c842a8f6b1ed48b1490d921a3aba490c9210bfa17fc8be4921a1f617ec88347778eee3ad42fd8ec0923b1a640608656923745dc8c28eec921b) (q (ReplayFast.packedGroup 6 0x56a40f78d8e8de3393c9ff8c1913ca1bc24b4c78912ba0a2c3d0803d12d23b62378ce4f274e0fa424086d10b824ffcab488d30976391cad48e65245222ec253810501fe318c378850322b239fc14f82a91d7539ae7358e6f1e2a0a7c75a4e6f85520a7488d4e6ba2a23b5415090ee9ccb1b3490f81211b11393eae996492ca9391e04585c11c8e318c8de824114e1391e24093a72ad215b498142eb9c9e0bac15482a121d90bae768829f1d610956175825504e1318e72387b30cfe122c9d386990d3655a42ba8c62957710ac5288a39153a29cc55d826108420a148534e47aaa2118cb6c848d0e7138b69d395cc9c4b019404184752545386e133826115c538261308b0e8bc317848da4df9831a00426facee91dde143c7354d1f9a3e0a145d14ccf999e0dc26e4c2730da21334986808c9b6f51b49d34da991164eec66e4ccf8ca6333a6d1d4370d9235ca6cbc1931fce1afc3ed4d8382760e3411393ce9adb04ecb654d658c4a16bc3034d4b88da227a007c7790fe613cc23d800f0899352601d80752e1a039c83e4d35898a487a699ccab16ea0e6c5ef4d2b83e607d483343f387e6493a65ac449087a3bd2656c69718d1329eaa38460993f36a48d14c9da21a3bec15091a2991331040cd9646983303149ce4c0d8d324e3c3504bfd864a3ffc92c4bf397a62fcc6068c1917fa157c60f4c85ad7210cca57942a8853155c2144c4f9f4a40e2438c6c7245a21c2625d28d19f61602582c26106b12b7e2db93b2901b20348184a2989761b4cb1582de93ab374c94185ee936346ec09c485990b217aa4b8c1e50816434a466cd9b0d3122a63128aba914f2c540978a3890f3099cae0487395ca108456f46bd8e0e573a09fc54f027e32b4b61428187fe0a02341c70711510a0621086e524724944412855310c60a0439945b389561b94a8a455f8dbe10842ad925086cb389457f433f8ba24702095c8cd02562752160c1051e5d0a063338e7884ff035406b869482f70db40bd4235831e0e120c6c6290319086624784910e71070e0179354831b0af42e8818d14c60d0411a8218831b0af45828341031a070c4b88259072a157c36b92c310f2229c444888708fe214c3e487d32af22de4514834b2d66560495a91f10bd6588c1b2828104fe011408485b30cee21cc4d8873e831b174415e8b050682070c0c68d4105860cfa0c6c00b0722542c1a0854d045a0aac92486bd0d764f4c7619607005e48f4160809d0d0636740c68460960b1744531c2730385291e3328d82930b3de43008f9a92e74664300910e8c7f0b0c61f462186960d62098c1310a8214e452342bd8ba20af2214c55b15250eee1ff80b0857b08ac12c8429057a0eec00686212b7a4e2c5bb898517022df21ddc22b04b25c7411582592dde00445b98a41169a2b1c31f8e1b14c60d2444982c3077510a631784290d4b1b746d1822a88530af4115825916e64e2c52095c116f210a482293d10cfa09cc7cc93f921963b0c5b6801b2c563822214c25916ee1b64ae08b7921961a949568a6316da3a3c1a488871bd247ac5b883ed27fa41cc5be42bd8c5e0af411582592e3a004411582591c8e3a3c214863f9b4a2dda214c22b04b2298c44487c907160d6c73d8972857b0af411582591c8e1984b8e8b78857b08ac214904527a219f41398f99071e0d049fc82bd1d8640446c7801b0442382497a8545261615b41bd944c885308ac12c8e4704560964b8e822b04b22ddc7478a63263a22244b99360869f1144a9b422b808e10a40e18bdf14fe0d3c64d8b752b3e32ac008820b2c6232147658c4b04550d3e2148047069e2c145ba434f989e011c21481c314fe2dd46558011190a32f463b86f30c7e41c4093916d2a6219fc1a74c4f8386011c2148bdf14fe2dd4627839b024e04bc63b8c852a6232442b08d17033e3992627d4ff0f8e1f248f587e324d255c2582c047085249cc9c391cb2a610d3e363834e8757034c1d5806d26150eae1d5972b0d92006c31d46a38fc61f94351884c8757249cb95943727fa034c1d5801703f2066cb5f92530ad211748634a33a7fa49d406945b9825e0d6c2f095c8885318bc21485b8940b1f2467845b983861bcc1b6862f0022099cb7485b9135232244b98fce93a31424904498596e62d34520820b1bf22dba4b9ca41025e2db24aac6251d2124b62e88c82825714e409541d58e0e07523b7c37527691c3e061926a835b14f40d646f7862a1dba356c0ef13a11aae38892b68d1f0d048f346398192451a1acc54306b10f563708f1a8083076c02043ab81ee35b2035c97300d5070e31c862907aa070c1a095011a6625c41d58c432841070e0e1862907aa02343478638838718e431481c307a91a3e1b895af0cfe0cf41a286991b1e0eac39a87b30d8a2614737463f801a2e044d3442984ce5c721eac63907aa073c2148f3a846b5404a10868b046a4bd462784a51b4110a61d382bb25ea5944577868b1c9a4fe21eac3d5085218e40238389074e1ab4b3c96e88b731a3c5828e8e8853011c1ea8639074e0e24b1886ad0e9a59e49cc85b92bce10a22dcd3992db61bda214c6f511121f2477e8a3287ab011c31c842907120e9c79c874d2e860f5419e83450c7e3dfc06b96510e7235242dc870f125a5a242d4817301a252bc00e854b2d810f561d3838904660f52214c63929c2) (ReplayFast.packedGroup 6 0x3f4757810120f23bd475190ff113a2054177c7551f2d03c603e80651d4643fc77a830901e21ab440a90790eaa03ec75c4275800243ec03291031dea3a8c87f80f701ea43ac83c82ef21fa020c13a910706121ab213ad0fd07c603d483c80f721d603cc75780651d4643fc8818ef50cce118c13a90f888c700ec6a58815102641845c682a30fe2201c181840510a227d213ad0fd010603d483c80f721d6019475190ff1dea09d42c590e684eb015407b80f3018a336c17693f51f6209d2177cea321fe11c477a80dd094203d483c80f31d5e3a8c87f8ef501ba2054950800301ee43ac0798eaf1d4643fc0638dc5060e0c2418190f7220e439c32984631c3e0f6caa382ef11021cb42fb8df08003440c00088ef21fa0fbc6b78f7101ee356a6b7d103000223bc87e83ef13f23abc07e8d5ba1d60c24181910723fe439a4fccea321fe11c477a80dd275a27e2633c1a120a927e677a8f9691df3a8c87f84711dea18d440a88130eaa201c47790eb01ee03f475c8f7091df3a8c87f8307060643dc87388ef18ce43e2477c73d0a1e20461bd90548c6b3bd475190ff01ba126a000cea321fe440c23880011ee203cc07b80f521d618d475790791d4643fc77a80dd0007017c40a88110eaa356c00180748c6b3bd475188ef21fd000675190ff220611c477a80dd00fa000480f806103d6482a000c07d1d4643fc881847101ba031c06280bf000241e407d89f91d5e017c77e91d11ade415487b8eaf006a43ac77a80dd1f2e1d4c3ae8eaa80133abc01a805f21d601f475190ff08e23bd406e84b509360b3c40890e723a235bc82a837b21ed000603e8ea321fe440c2388ef5018a3bf43f68d5b00be00040048eaf01fa43ac90e90fd096a115c16582d3059e18d485193f521cd3bf677a8ea321fe037498d4efb9fb202ec87e4ef59d4643fc0638ef5220a110c9c190f89def06949478fc29deb3a8c87f90fb087a4412777c15d203d3ba674f81691fb13a7674e90ea9dcf3b9c757409585960252773d0fb1db711048824ed5888e441208ad34120a902ee0ce81a120aa045405d4ed19e4e439a4dbc1e103be440c4db90f69d97003c762c155203d3b0ea6190ea9d733e5c7574eab812a0b3c1bd90e69d47041487580ff1d3b3eb47574d91a0aa287ea45901e9233335cb6a47499b221c6a1b2c36504c24e341b287491d460cccb0189190e22597450f87cd072a1ef41c6819323de0e0a3a4c7490a6e24641c8936928750d9674e83650a6e2464a2f943b0e9306349c68749008e0964ade4e9dac063a74a1d8365123214dc00882c583260b12751d1b717b93a761b289190a6e517a748cfd51c860a647f14e8b895a04bcaa14d618a965b2a5afc41d274d2b661a5836292e30e9c1a0838f1b4250842438ad9244a03e490b496785760bea407c5391d8912fe41384be8b170c0c356448d8da248fa1e7c0e726cd055e37386df1781054e2c583cf0b52168c2a6815704564b3c9718929101e25c406d84910c52259c8ec91c702a612346114971804a00344a8900692cf18a4803458b8b52168c2a68157045641bc967858b00b6259a2c5c5a90b4615340ab822b20de222a1e7d2cf0b4615349ab415782ae162c2d489710d420f3c382497792ee222a4b8c5a30e324b8c49486a10dfe248c3628d61187d19ee528812f1711162e96785a30a9a19ec9678c7d0b46151464b81570b1620a49e6467b98fa04bc542458b84b219ea0abce8b02ae32a49678e8b02ae30bc318826712e1055e967840b0b4615142a687190b52199c9a492e30d421c1449183cf02ae531c0b68be9111612dc611880f1d720ec433c902d1a6630c4094826716be2d2c2c585c7179d2d7e0948c3316be481451f4e8ba8b23a2a746c261160d3a2eab986a10bea242c9ac88bd185d3a0e1ef8e03161a024a718c4851c6139fe36386c9024939e6040939e92df25bc73c8441087a3a3273cd09508923a2a45bc8b70669399653380850669382e28485769b9337242f84d9d84e637045a0c26704c22d026bfc20115e916e62dc9492999b070c230441b968e106a43bc6e306c6333443b4c278b7e1bb4b3289e501b20c9c9149442919b0a14b2e8333216d16e641087c91f5e150c2dc41ef83de35fa125c38905860d040e7921b1e8a002c0e18053049648d46ce92532add1ac60e1863a891b13cc81d44678a064d220f7c36d045e4bd20d5c08b03de55440d5846708c2031c06b88cc835707bc0d586a087fb108473541abaaa2391c6318e6507fa148c73c81ab250a123433e92a4891b118c2468e0a8cb709bc1368030835706ac7328e4718c60ff41ce85c128b514ae3588074835739e412c8e650a4614ac7238c6307fa0604195955103de022c368962b179a4c1caa68d47006217bc366839d048e242c32d94290356139c61384fd0dfa0db24b7c96f1d25309e5e18a65184e0ef43f187c927ca2d720d5c12709c222f46c0835b0f9e1e4453281ab1786309e1058c269cf307bc2f895550d31399673c85f11cf217bcaa881ef0116016c34c91ff1cc939e6aa886c70b825b645114e6f8f1a2fc2732cbcd070d391e0f786992aaa12342f7956907d247fca2d8699091a4b8c350808b1c8e04046cf8de52b51391e35085f10da24c2c17885450b4e14a4378c773070d07be2408e4f0b824e9c72395690de2151425288d30482)))) (q (q (ReplayFast.packedGroup 6 0x440207bc629195d03d621690fa81e7058483c40bb95e21a7a04bc0e51322024a020c159203d00262398471220e30e48814001808202ec881800920f2078475190ff0b0e11c477a80dd0936205c3cd821101e63f6400490790002030c0ce81a1012d03ce75190ff0176440c00490790b0e11c477a80dd007a06949598092801303ec080823e8003142400480f320aa03d47b881a1034641e47ec80fb0202000402b8cda80030004284800901e6415407a8f7103463f6408b80bb2b524d8a07ac0bb0002142407995a920aa00240ce80f520f2067c7ec8117144d03ce75190ff0176440c238800106f243dc1be81ed21ce04747b880f301ee03d475790eb20f23ee42c383b50f36176208ec00106f243dc1be90e70176440c0f68ea321fe11c406e811d21d603f4757805f05de272a08ec00106fa439c1bc90f7061a02ec88181ed1d4643fc06e82cf023e3abc07d90790b0e04744ec411f9d4643fc05d910308e2037402f80351141002675190ff0176440c23880dd00123dc408f907901f6040475790eb220205040ac901f04265a840f39054842700d402f807d0efe1d8405e832d0121079e08090eb01f63abc77a8275112d050605d910303ce07ac6c8411f8176440c0f08ea321fe161c06e8211023b02ec8818ea321fe3bd43ce40099d4643fc05d910308e2000477a80f301ee03d475790eb20f2017c0048ffb21ee0ed4109811f0f29002675190ff0176440c07a90790b0e03cc06e901f1c421e643aa80088177000477a8ea321fe03741ed90790942047487c81411d5e352401d87510ea61d5c3c1875d0f360cd482a80bb1a5e4abc1088f710b0603dc3e190eb0a120ed40c290f7021e094a05dc0bb00810cd608e90f91dea3a8c1ed81411d5e35243a887ed066a000487f80c30242066c75084628177047487c8ef51d460f6c0a08eaf1a921d443f6833520f2000487f80c3034202ec82a90fd0242066c284873c82830cd408e83db20f2000406180f31ee20ce40d081a520aa3f64090819b009605040b492c08673047487c8ea321fe03cc7b880fd21d600041ed907909423bd4697875b0eca1e0c40d8cf7220e0ce47fd837918d6407c97c9054867303f419a83db1dea149219ac11d21f20f6c83c8ef51d4643fc0ce833501fa03cc8758f711a5e1d9440d8cf7220e22dc87b83d7076a2f0a19ac33520aa067408e90f900020f6c83c84a11dea3a8c87f80dd1d5e352401d8ec90ea21d5c9578f710f061e6c07b821121d6160c1da87c321ee14247fd8185021e407a19ac19d023a43e475190ff066a3abc7648040866b067408e90f907b641e477a8ea321fe037407e80f321d63dc469782750ec61d943a3881b19ee441c45b90f7076a0ce208ec00107b641e42508ef51d4643fc06e811d1d5e03f4079804f21d63dc403e910126f243ec032846f096a149c0b48fd9039a00f413a80910eb6047c40290f706120cd4883452787b641e408e8eaf009e03cc7b89101096a03f40008ef50a4a3fec1bc901f20aa4c5c7744525a1d641e487b83d7262912d60ce81a1034a41547ec84e1209912860ef81dd21ee094e7fd901e8177069405d4145899e415208ec3db20f2047480f81dd00de017c0008ea321fe03749bc90fb08de051407b90eb096a1d5485990e704a61284041807f21fa41540908ce08943000403783db20f24de487d814501ee43ac02f811d203e077475190ff08de037425a87552166439c250837721ed12d60378008894301bc1ed907926f243ec0a280f721d63a8c87f846f00be273c3a88008823b0004061811d02a10f6e1ed90f9017e031c0628b6121d6030c5778f7101f63abc77a8f970ea61d7401a80010d8a1b2c06e80bf1b8a27844f48093059609d4851819d20aa016c9ad81a3179a101c8348fd887b702fc06380c516c243ac0618aef1ee203ec75780010d8a1b2c77a8ea321fe03746e284a120aa3b244f081a305960b4c7ec90a3022e015c6e7935b07b617448ee44a1818603140638aef1ee202fc5b090eb01f63abc77a827513c1118e284846284eb000436486c50d963714167827488c71cf487e42759a72439a004ceaf1dea3e5c0048f70817702ec7ec40979bce4152000c00101fa3a8c3504001812e3dc400090fb1d5e3a8c87f846f1dea0374a4e8f96828b3dc475780351d4643fc2378ef501ba0bbc3af8809102a126c2c187c30a1203740618e9f0126353c77d411f872a0ed44e783d71289025e0798eaf01ee3b0a000c00100833dc4079800981ee08fa000c00126f23bd475190ff01ba0024875810101fa41e47578097253e441c020946501e3586c87e4041a1f23a8c87f910500023bd406e80c31b8a183429290fd08da126c2c190b50f86547428485270c524154645811f16f601040a2901e812f0bbc40a400980023a8c6e280c706564dfc708860f0d3d000675190ff220600042c3907901f6040474e40019d4643fc8818ef5000243ec13a8f71012e41e407d81011d5e43ac01a80f121fa002419684b481e303ec757810121d603c475190ff08e23bd406e849b1026336c3ae887d05960b3c768409780fa019475190ff1dea1ab40788ea321fe11c44fc8eaf01fa43ac183830321ee439c31a8813100e1d7404b90fd07c6380c408409781ba031432989e921464fd4165837b18ce025a177cef505dd03c688380f121d6) (q (ReplayFast.packedGroup 6 0x361c82a8d9500fe042c0ed85490af2119410090f71fbe439c32994bd220e43ac18a87c4814b06ec87f81a321f2000c0049079000a3f64b8687510f0602942c18d87022902960dd90ff034643e4b8687570f3611bc0328003001241e4077808b000a3f64000810f01b60c0405d90550a5233042c0846500360fdc3489405014902ee03f81db033e0f3a001c00920f206ec87f80ef034643e488181e10b0e0104108819d10923abc22280028083072c0d190f90f321d54b868eaf2542440c08f8a608013440400484811cad00260d190f92202022c00090ff03e23abc02f80eb2e1a1d443c18213008243ec24483ef0012036c6b18de503b207cc881905521ee11c48e88315061a11a488340098116440487f81f1008243ec244946502b2407c0d190f91d5e5c343aa80d521fe3abc075805f000202ec87b81e9166e00243fb89cb21cd02ee19480ba80834404020846f2202084c0d190f903e23abcb8687510ef21d54075805f0002113488185971b0e358c82a830100fe078c9514213800a3f64084804083e305bc88041cba43a43ea0d1d101000a3f640e58f71243a43ec0dd90ff012603940d281a320f241540b78eaf121a14ac3a88159203e003c50891028377440490e84810375072e02a800101464cfc1f496f1081905961c59368828b00147ec81f103ee051483c4093a202059487f80e5000a3f6401e81cb21f6487487e846d01261d6c3b287ed1036127c109816f26f241e42c391028427160c90e90fd21fe43e439e85090426440c2c3816f20f1084e9bf848f1b6a15e20e5d0ff000a3f6401e846f039643e421b8096839705940e4c00111f106ee01d8e5720f1068680f8005085a05e487d95b528e906160028fd91f865c3c3bd408f9f86407a01dd0fb090200046e2808f00763abcada84a7220606847b88049014a0aac424403b811e43ec0028fd900de039c0c287510eae1fcc3cd803b033a06947b88f431eb214a4a969103001e287a01dc001037643e48828413220e1a5c4db81c921d6363c0db803a8377120400083e91982129c881858325a9061607380051fb200dc87d8edb00e9023e10180051fb24154085819f03b6023c757803701ce072c3cc87970eaa1e1403a8185037654b20e5c203011e3abc07380051fb241540ed819f090200049798210811f415424080050002129c2cd808f1ee2012497080a283930c7419490eb036e43da0ddc50923f906de07693228343160c0d081cb20f1068603e847b00ca00147ec800103c203840d2936704220c043cc8d8f0efa07dc80f84f325bd023e0028fd90b0644042d09079011e1e5c3c2934082c30424226411f89e604767779100822f1a849a385f081e7000407988f901e60f9c2c190ff000a3f64757803701d648a4235910508924eba087c0051fb207fc0fa81fb203e41e482a819f1c4103ce88090f90b0643fc0798597220611c408b816f1d5d03ce88090f90b0643fc83c80f31d5e014408f40f3a43a3bbc87f90fd08da03bc2c180051fb2077402e8f71109206740dd8e2080a35c3497d8d4a807707e487b4005a20200ec00292f721f1001600281691d5e043c7b8803501be160c07990ff0b42166c2ca90792206078408e90fd08ee0f7c0b090550342176402882131011014687e80511b8a115422b85091bce07e487b83b521d61a5ca9583750e35068606f81c882c30684741411da43a00ea079c03b02d23abc079846d023d043e0008051272d00ee0b48eaf21f600ec87f890d08de03cc87c80eb00a200142c18001205e3dc49d68f968077014401d90f909c2405a01dc0050b4241e42ca910302d23abc07390fb087600ec03a8ecb0ea103ce0028583022d01466e2800501e63dc40008051264d03ce0879055036e03cc87c80050a9a4404270811c821f094c83c81611d5e03cc87c80050b06023c3cc87550efa3e5c13a9101000a13842ca91f5220605541f3901f21f6043c2264275aa7e4de4486425382c2067400281650397168488041659d5e43fc88280350892059208ecd59081503ce08e80df01c203cc757411d800a440408e901f02d206742c18eaf1d9243fc2d090791c420726109879882cb3e5c06f937682c305a4880411d82aa440201cceaf000722740f080ef102a205c00187550f363e5c01c85d91ee20cc485192a921d5045eb8687591036227a078c0011aa20c1c8838a6721ed0016880800502ca41e2002c161000244040b48005022e41a40aa901f01e247ec87d952d184613cc72a910281e344040b48eaf000a43e487f811d21f243fcb8687591036039c18590fb243a03c20b0d10102d23abc0b0800521f206740e590ff03923b247b841cb82c244040b48eaf01ce094c0e4c1c903964da2129c00521f244040b48eaf007606740008f7101261d7c3aa8f9726de54b2109c75503cf4bc48824161a202045c2834141869649bca7f4005a20205a4757811702ca41e40aa901f0a0e050487d816121fe001427991030d3208eca8e84932a363b3a0b0c0011caa440c88284f30882308a0a0c11700b24db208bc1172201047e90e90fc823b11140b48eae822f138487c811721fe131c08e90fb02d2487475790fd088a00ecb8683df0805047627090f9022e43fc263843707ba05a4757803b08065c3208bc001022e4dbc72a90fb220644040b4952d184613cc762411789c2) (ReplayFast.packedGroup 6 0x386a0e5c7170d7e0e120e4c543056106ee60f8d3704162b0a01bc003006e32ba0d1c1930a92504c9f786bf00da3b1c79a953b075a3a1c73b869c83430e4417d837b2d05067e370855b09561c1cae790df0d06220c4d9874f03be03bc4188473062a06cc27d41858c562d620a4ca57196a46542208ef8828b17046b9826d04de5cbc22f8030823f172c57982e2823b0a1400141158b7e17bc9c18eb6821f016c207410ba4fa045a07aca9d084229ca079cfd31fc20a6472040f18d8e17b427540ebadf242ba073d5392ae63adc02d936c81770d0497a822f043a3d72057c549058902b6199839b2b450296a3d885b0fa202861aa86af0bc9024e0718e51011f023c0498f2b05464392049c2a9054a3aa2047d15b1dc20a9c85f4075859a2452024c0111375010689983a5033500ee36c8156807300e401bd5f90565002690f85f0800b03240fd8e7f0061000e00190ff0076002483c8c552201000e00190fd008243e41ef80051fb200e4757803701d61114b86805123ba1d443a985830ba21fb402480d10e7a3124881404180760f9c9149663250600ec01c842d21fe08fc883803b091e440c01c8eaf01d617dc02f800920f2000c87e808300821bdc87b4041878e552c579403b801241e401d8159220100ee0008039801207c483c400f89261cc49124001a03e43ec00190fd000a3f64757803700023b9c00795e280033abc80f90fb09e6440c8808edb000a3f6401b800321fa43ec23a800121fe03ac4fb4001801241e42cb81f521f6000c87e8001242a46f428491051a9e00344048c4325422484b2b400f8ff21fec9138759015a4b7a004c00f01263dc4004805f07c10026004800f21fe161c077800321fa11dc0f08083267a003c0498f71007243e400490ff0b0e03bc00190fd08ee078401d901f008201d47b2910706120c3c87590e7014206741434075801e43ec03a80e7121901d600190fd07c61d54950800f21fe03bc0028fd9084e02948a48eae8083003c00490ff0b0e03bc00190fd102a484201dc03b21d600147ec8109007243e400780931ee2002487f858701de000c87e847703c2127c40a8819102e1df4420879b02921134108821521f606741d9839727064a0c05090f709222bcc2fb91072a561c7433a403b800a3f64084803921f2002400790ff0b0e03bc00190fd08ee07840418a69220e127c40a877d089a3d9487d4039801e024c7b8800921fe161c00190fd00a20f82007d101001e00240f0800321fa00147ec808f00723dc40708e9f00ba1d7c3ad85550efa34947e180408073440400780390012078400190fd000a3f6405790fb0176389403a877d007654b203ac00f000a3f6401c90f9008a00240f0800321fa02ec71292a10eaa01d2047c00321fa00e487c83df000a3f64004847701e23dc405790fb2e02023a03ac0752bc6029475740af8002371405740f187be3a7c5868454815f47ec00d936f01463a045a2408f801e000c87e800908ee0784041806501761da201dc15d023e023a007c0010076003c75780a51f7e43ea052c11f0011003e01c90f91daa00e40378301000a43e400482030002003c87d848323f600a406d80f102e9003e0028fd9008a02bc03a8751000643f423b84171432003c80f80a521d61a5c490910481e3000c87e81f72bfe051201dc03921f200ec7578ed5184500ee01d811c81cf057488040a580020c1c181830921ee439c8838089268900ee0028fd91f8600ec7578185014900ee9138757015e00e40f390f8807300e493e8eaf220a110407a4039807644040789055010e03cc0fb8039000643f4004847703c200147ec800100be00dc07380750ea21d5c3f987ed1a4a1e6c180821101b6121c241910721f60f8caf196570aaa19ac22c40f3801200147ec901f01e63abc01b80e700ea1d4400780f481e7080c0d08c2281e34404004800321fa00147ec810b0a1e133c7c18eaf0f0e1df40ae901f089a03d201dc0051fb206740d28f591ee100268809103001200ec0788093014a2432078d103000256c2052ce631ee100ee88180012b6200147ec910301e63abc01b80e700ea1d443c18755014a002487d80931ee20154087901f03ba00ec078410fa20602940498f7100aa002487d80051fb203cc757803701ce01d43a8875503fe03c40ed948b20a903c6042800321fa11d403280830002201418080f101b643ac24991071cf252f487340f383920292049c0051fb2069404940bb81c2039c1f08f70814b000405284850176129a052c00321fa002487d83e321f202ec052881321fe03bcb0d40bba1f2000c87e800921f611d40028fd90b06165487f80ef00a2126c7578813102e1d743cd8e9f1ee221240ce815d1c42407a052c0051fb2011400190fd0002012472a90fe80931fbc403873d080a14242e880d10aed00ee0fd81148013080c000800901e64dfca8d848f24520fc400d8001000a00249bc850726125b0c2bc80a303f63dc43d780928013123cac34003a43a000c7b8800920f200147ec81a5012600ec880404180be407c01cc15d1d5d000e0049079034643e40dd90ff01de000c244848b21f6440c020843703c2161c108819d109200e2001c1cb000644046e280a51d5e21244c183930092163c38d4049814a3abc4c182cb1092067402481bb21fe11bc0328003001241e407780051fb2))) (q (ReplayFast.packedGroup 6 0xfac0928e4b00610496092815f02ff458c13840418b8a1b24012850502fa01d41098017008217d41378057290605fc10f83892465087e109807502fa009428286c90b8a005c02085f504de015ca41817f210a05f403a838703fa570a0bfc11b02ea32241c4836c80831b4426680250a0a16fc02d804700aa170c28091f5002e374c2e286c902fa01d4109817f1e764214020821e82ff009428285bf00b6011c02a85c30a0247d42e2817d00ea08c40ba811b02fd08c6012821d8a0a0db20bfc2910461009601281890d821bfc01281890002006c2df843100ea169400c854b0a9a16a40be821d008e17d47ac91f502ee05fc08d821f06d908c62158a84843f3cec1488aba843b00940c480010d9201d42d28719002e00642a6821304de32220c4d3850be1009600080750b4a152c2a685a9125205f444c80250bde062401285ef000201d42d2854b246e5b0444c89290a9a1bfc80b86c504e252240edc11b03fa559a0c4d6c104e2405c0bb817f03120db2012c07502fa00042d2854d0a96226436085c30dfe16fc21885ed19ba00920c4d50128424d1497a417d800201d4368817d0be217d436486c1009e35ec9de417da68e013435084a500f1045614d8e1681333db47bc82991c5100966118c2f14ca32f461040018002009408a80990ade1dac34d86a102af129462141158002084c06b81fb040215c408a81571d9e55cc85082e50705055e100807500024bd412b41158da2000410082ab00ea4bd40ff80c3022a1a842ca8e5b0a220db40be41158002009403a81570132045410092f482af15bc2b889230ed632e43504115804a084c04c80d7022a09fc12a869a800300940ab800103122e049a48c4b0b2a1a820c4c15704260094000861f1896026413f869a8003055c0c480250aa6076c2b88be500021a343988a71192e18f4657821319161b94b3a968d00ea1b442598cb3160e3a342db8333099a370c542821d06b604bc76e8c7c843b1f343e387bd24ae1d1416e851506920ad499540018312322c000818903b618f4657821d0b6e30bc583862b21e62dea10ec1db0c7a4dfc1098001031232bc63684210c56473a0edd32d02ae312c01282130d36026453381fb04fe55cc0f886f082af076c0ab802500ea1b447c4869b01321a640ff85950465076e0ab932d004a084c9888a6703f609fcab981f127a9055e012857102ae1a8434d868d14e106261098011031216443508f890926011c10981f1004a0d144bf8a6703f64f520c4ceed043d026699693131109009606680c9017e022404382130b020094a7c868f1e71009606680c90b02009431e8015004e02648d9827104a5026604c838b0da208c204cc0cd019216040128027017e005410e87312e8209c2012c0cd0192160405f80150da2248ca8e858f197213fc38d86990d4222641e480988003199c0c480c9019a160400086990b2a248a000c1890196009c06680c90b0218f414780290cce48a405f801500f2009404480870426076c0fe83a706da004449e8001050a2872129c0cb004e0a3c01480cd245202fc00a8079008e28744f58265130d06268a986672576062412982550946129412b93190946160431e8caf26fe0db40fa42578b221b4438d838b25190956368869918ca3e242ca871b26265164178928c84a74aec368833d00ea454c4c085950b2207fc119d3b1228508c67c4871a8313062410fc2130021085671c869883130cf4023934700ea1b4434c8f89130216549d88b3a82af15bc2b8897e82a72e14b2e8b1080eb1b4403a85a10b3a1a849718153282649520a9c0750b421a842ce85970da2483a03ac0750da2054c2cc85931b3e1a841e6871b05e246ca0a9c2130da2054c2cf8189043e08541188dbd099a1b441e0839502ae080c74a9413001a24044dd894b0d460ee2118c1530b3e1b4410f8215078201d4494869b05e2527a10fc6d1240d054e0a98698842b087c11382130e32168c0c480750da2504c0f8929b0de1055e03a82130da2055c25185a10b32167c727892326921c1437f86c326a214b41e582310d364ca4912827f28261b1410a42318d8a1ca4178928d276e08565d28d8a82af084c34c81572e76367c0a941578b3a165c35081010d3201d43689369241e026617893a280eb01d4282945880eb01d434c815700ea08cc11881f702a605bc0b886d128264e8c04c95731aea336a0abc253043e08c411395730426165c2c98287042a124c0078ded01b60c9c0238caf2a1259d49f48d590cce154c988815704aa39741b9825704ea43344d98cb6850f01d434c4275a582101c90942559f2a202a129c075043e08c434c821d9886011c4dd4075843e08c411385a10b32167c10e9457008e128c39b87331baa2bd434b8e5b010a003403a41899d2e0622120c5c30be506267278188843b084c0239573196e32cc1198caf17ca19a410188e916f5085606580cd0d29084e6d382130b8217bc10a8545266617046b98fb0842b17049ff86d10e36085412a865c842b084c34d972d0d4212946cd85c1048217bc72388d3266638c40fc88428427084c2e0972d0bde391c4698e7b06de5664340869715e23b72109d3ff0b8219741728fb084230e94ac541f78b3a164c0a941f59242433a0f8c2472109079e13382611685078e55f8ab52dce29420edd619070d07661828b330416) (q (ReplayFast.packedGroup 6 0x62c18b89fd05822b5428d447788ee11e44dc8999132a01ec1b58c170a0612046e38389106a211c1b2807f0916275c5178d1689171554259807b06d6305c2818481107a371c1c48793106e20bc1b2807f00fa3edca8d89ab24e2232c4c5939329b5120603f808327be478c4e0447988ee28244f9901900f61eac507893513be1b8c29b8c1700fe020c25985611dae20dc411882f0a0613e44ba8c75084248e494a89ab07f654e450144779372267c3678477284e234223bc3892d9e263c03f807d025e3edc3c788231d0a265223ac54111a111ce2a4945e88d30634239847508d25a4c444847715ba20d46fc82bd031a02bc2388bda88ef11cc0c68bdc88e34d9423891e288eb06345ec847388e635c415e44738c5e11cc37d88890f9211a423a8cf1158d11d638f8df888e71bec44391eb111220841b28df9057a11a423980af08ea328c5be8c7f191a32641a5923908f23d2a23ac3650df611a444391eb08e6442c6fc82bd015e0e4c37d88930fd6222423a94bf2e3a0d245b68b6f1c0e2dc223ac707173237e40c682590bae034c519832b06921d2c590887f13ce12ac5b6447396122bfc563964f15f511c60c084511b4511b65e6838488d30af46b8836519a5118e5428be50416328222cca7316d62f4c6378ead18b904f609e82f688ab04dc0bb444da5d20bfa215c36d195e04745bd44278cb241ac32e442393123f5c68444198e0e5a1a209d1c7222e0a84788440f8966171a201c2852231045625d93128133026408a8e1505423da208ac2a70229023e20c89bf011d0fde12689bf05ed0fc636786eb07e50fbe133826116010fa6031965a8793099c1e443e3917a4a0c44543e185fe013479943cf879e04721edc39129b50f5e6818bbb19be2af4255854329950f4655e812f19bd094e1298aa8879f0c944df83d0879b04bc52543cb95e237321e4c26116390e66095862907324b0c44483c90796442c3319048879740545934399a9fa18a4592839919850f26214855b0aae4cec5e28cec878f436477543c1a1d20a6c14c8ecc872f0cec346869a870f0d2cb7b839b2b4a0a5c43b43758e264d3c3e8971484ab1b4412a8910867b16bc52343398b5e33c413386252a090cd62e8826704e6436a196c12f064f099c1ad8dbf097e1f3a18ec213061f0004159430d90a6099c4bd4145ae5a0512056c6e3015906de0ef81b68617153c6b64303a6f62ee215bc2b706c90bc60b58cee85df05cc27642e187260b82104c54304110b761b5850514d90b562a082d305aa594a167c3511e8909fe16186bf297209fa166cba91a620e6c604425b85ca1a6c12d86a0858b2fe45d642b3a84236842439501114625c497a42b186ca0ac463a42a589ba102a143d6f91d7d09fe1c5863e84eb1b9431592e684cb4904823425787160cec4b342558da217046e4942716bd05160a2841a84a704bc63a41d184ce0ccc71d81d0846719f447088a50d35084ea9c8eb707ce309cab941db871e0d047158da082af151479b81db042640d47ad8156846326147d4421f9bf6087621d8df68427076c1098f5b0d1635aa0edc4230ad615140ed896c8427108c2b585450e6e076e3618e58824b1a2c621857519a1044e126928705ed01d63748e8a80030494000854502fa14b42b580010a8a1b4403a801b11e22264a09928080eb00042a286d1282601d400081250a8a05f429681db0b2a129410f85692452202ca4594830426044c10e8cdd23ea39a210ecc23185a05f43688c310dc2087210fc5112721087629685532a9a30c4327821d06561a6c33389b28227076c000854502fa341c092852d0ada16542b492291016154c368930b00ea084c273946f1d320e241b983750332049c93e8d470062044c2f886cd048a0db412c86d52692087c34d8667046208cc6184231846208ce39193611155087e1958697043a087c118cb7d19623484646421f843e2f8c5f085b70cd208c45a6862b21e508c6439862b0ba5087ead28b7916ee18ac321421d978630c4ad28b5c83b700042a2817d024a14b42b4807504263b3cab9953900b63b742064125aaa204920bfcb15114e4a9a0bec4bb07d50496000854500ea084cb6c95d30b4d010609792a6804b13cc77b4001804a000428086c10bde5b040c482310081046e36095e08083000436085ef004a14040c4840d0be21b44020869b1d4a1c6c178928080830094280850500021b042f885ef246e0624b6086c502fa01d402086ef002609c44a881db02e90106012850100021b042f885ef246e0624b6086c50a0a05f403a86d10fba09c4155895102ea046cab34001804a140402085ef03125b0410f8025043a01042f780250a02062420683e7246e5b042f883eb0a0a05f400080750da2049439b86cd002625440ba827104261b440a8861b282609fc7524125808217bc01285010be20fac91b817d00ea1b44a41895102ea3fec3664041804a14042e28041113204942a6926504e104962e28025008205f40bf8075024a046c0ba8231843a087e28088990da209c4968838f143505fe0128501008222642e2807502d605fc0208213002200940938501113209642828ccb121e42e463e4125804a140402088990da21b249de85bf1ba6084c2d6850502fa01d409280112d1a2ee410f8c3b18a629cc7458b6a843f1a4c4468a84824b1b2444c85c50b86) (ReplayFast.packedGroup 6 0x4745cb40b3a31e17fc8bc40a9acfe15641c49424813b121476040838da21c6c622946706de318a040c001071a064c0468b1b0b8206246e4846c80ff107c2128c2280f709649ff85f10d821714a2c82910e0242140b983c0800f01ec444800723d2001c03d88891c7e24aa03ec8f10c7501ee03d807d07165b3c054807d000e0e2c41a8995133211c473d899e80fb263c03d808300fe20d49ef878d015201f44cc8fb7015e234203dc0b3013a23fc12c87b900f601f4040833305b502ce4d287b900f601f4a9a88fe8153001c03d83b3002101ee00380a90dba1b5c03d40a98152001c31486f480f702a4003807b12822e0483689aa815325240548007031a2692054c0a90166001c0238001016a0bb40ed40b58da255340a280b7016a3d4205bc51d073902d600386290da25534041807d0a463e82059c8890da2553429b8007008e096441a87c900fe020c9f2892f2aee1462055c0010aa102a605585c104aa1b44aa6807f00fa02040548fb1119e02cc21385231e9102ce7d8800704aa02a402382c70ca62e946c495391c5a02cc1bd81aa816701fc03e8f4f1e7a3d52055c007248e02ac0f880468157001c3148083010244da04ec047000f071408f809d11f6047c04e8473000e241c9f6878f249a26e49f2950f19e2096448190051211001e04e811f137202ac05b80b3016a0004484850511f64d241a589ab19e2099c31282850dce16bc3e687c710ae1ea443187d32592179c157860706ce1c3421d800709e2171a04ec261066611cc04e807f00fa020416d87bb0f7e49343c893ed0342080c7db816506b624d449281272a6206f20d0c7bd0fce4b5a0b2c34b00fa020419982611af1047e08f89b92d6e06b40b281c7034206bc4e28c75129e120441993ec835f01fc03e8fb7035e1e3c497924d2a1d06be03f808300fa0b020d6c16506ca071c04e807f0106237c46c870b27be20dc41d924d08ea220a0b2c9b9035a14dc0b241ad93721b3c98f807f010606b43c7878b249a495c0d781c7013a237c4e2812f29fe24ba0d6c1c7013a01fc03e81ad11be3edc4e241ad813a01fc04181ad11b2230c9ef8837249a33c424541ad80fe020c0d681afa7be146425989c0835b20dc92681ad124a33c40e541ad80fe01f47db411f838e027403f808300fa047c50088f7035a0b044eb41ad88ee047c507809d11ee071c500853d00fe020c03e89ef096614640d6883d04061e4c0d781270379047e23b899f073e047c246883d0f260e2c03f807d1f6e11e2246c07f01063b5c4ca447993721b3c38d854b131d047e23b809d11c611e441c886b023e23b49f9848b8002239208fc4791076047a23cc1c7013a11e446f411f813a230c0d088c7038e22c4ab882c30cce047a23cc07f01063b5c46e447788e606840e3807f010601f423b8a0112c6082c0d684b313dd11de03f8083038a4fb43c592570a2e0e7e4cc81c7834201fc03e847308ee071c1c596cf129e3edc097901a838f11cc23c89b9073e11dc36781a100fe020c9f6820b0f1e1e4492687e927ca0ef41dc825906560e54833838b28260bfc28f851d038e412a23cc39f02ae267a1cfc47708e60e7c4dc81a112c6122c23c8a0e89174fb43c7924d29fe543c0938a5f13ad11de1cf8477071606844b1847308f2283c9f696cf0f1e275c411812f1d0a27ba23cc38b074626e223bc157126a26e436784c908e6068448b892527da04bc3c788231d0a24aa23ac8c327ca237412c882309565c0c91c85ad0bae0fec2f988e488e7027446843a38a8a4da21cfc1c513721b3c1cf95db133d0e7e04e847511a2265473793ec838b06844a441bd8a963b742808d6122da3d648fe85a51cba3d4204ec9b9034227b47308999123e02746b8898f00fe020c9ef8837249a597447f409d813a01f4041839f01023dec7a8837b031611cc0de91f30aed06f6a2f839f010601f404e8f9f01023dec7a8837b20ce3e440da89bd037a07147b1439f88e60e7c16195de873f11cc04e8f6f03160e8c1cf95de87470de41d1969d15e50e8e3678465194e486c3758acc873f249c5a382e32aaa1ac20e2c08300fa1c847d184871f3a161c4cf41bd813a01f40418f5101023dec1bd8f91031611cc1c9807b0afa3e7c9b4876b137a06d47c08f63076a254c2ab8956813b06f41d186eb0e3a02741c982cb0d9e02ac059807b00fe020c04081a3072e0fb4b4f81c520ae412c17490590eda0ebc1cf906487470e4c03f8083212e26f44cf89491332145c2ab883b11623a2448f41bd837a517a0d0c477034208b62828c16839700044e441a188ee122c0d08a2108ee4fcc43681cb122608b498e89d283974fcc43787c10cc201f40408a2483430e240e5891307460684479847700fe020c03e871b2616152c4fe82c113a50e8e03e80810da61b444e98a17045a1efc70941cb834223cc23b807d01020e3c98e89d305860e8c98581cb1ad20664513812f1b090e8e479807f010601f44fe82c1a7be20f43c98fb6845b0684479807f00fa1e447db41a188f20b0423b854d045a0e441d283a324560d0435f81a10b6a0274a9f8e650d39122e0008a1688f3244c23b848d142e0b042a6839104c601fc040871b04e636bc1bd8d98858311dc11692f508ee30d4195822d072201ec03f808300fa0204489826105b635e43db86b50692495c1c091332a76))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee2f786c1000200dc18f86d10bea1b1c10d94ed174a351c029808d0b5a09640548117012e05ec2fa82150bde1b040028001006e02343228097025a199c2d682590d420cac0ca8c22842b17d401b81f10492459a0bdcd431146308c34d895d0cce05ea0ffc1ff05e239ac2108a8083ff0bc4099ca4514b228c40998a98836f077c18381b7017b1e6c05e417b825228fc0bd8a6e832b04940948b5d02f70a1409bc6e506964f943e687c710c61f4c305412596ce29bc61b8c5927362f3a054c0a90bde1b040bd40a9849249f497186a101fa0d1c01b813724fa1a84971869901fa0d1c1d397430492000409280a882f71b442fa85ef0d8e5aaa0a1c1730dfd04b610a869a822f335c14880978c822e02049d49f1a81007e061928d1a8100262038240800b025c0ff803700021b444788d41017e001425d801f261210240a18d47001200c2002c0970d4200046a080ff0d361a1433381ff0da200142f886c70125001604b86a10002350407f81ff05ae00143688ba50ee6045c2f684d909b605ea08bc0970ee62e940008d41018602fc01b85ef0d8e171409c8d472c52066c38c9646814f00442154097814e025c0ff80052366007e4788dcb0b8a007a053c13b014d007e2f8801f0bdd029e6b88097800207fc18f8d4305ae23c491483cb05be029c04b841f185e23c40ff831f0002350c34c92e309fa4d1c08b80670bea171432881950259025e0238629268e13f48bd91871fde3e34a56846f2012025a20fc901056e26ec9258046879700040ff831f000a0f2c6b88df287534d1c48585f4863f1a2c7ab93b885bf00141b682d783fe2f2214ac36d195e02d4001829508420a145b54295a04e0c7c5bd41ff8dde00dc00280110d82000447885f1086207fc059c6ef0dd632bc1b6899d03ea000c395811f016507fe36086ef11e210c42f881890bde1bac01b8005002232bca778143006209141b69353192a07d2002c037000a1b1409bc6c10be207c48b340838be200049a38965022d00163689637074e020c000803705ae0a5420384090da21cd439b868b0af207fc16f85f10b8a351c09b800485af021c79c429580021b2c0be80a881071b44b1b80828437015c16f4083800200dc1d492c701061a2c8b386c512f1020e01b800107524b1c1d3821a806f00dca3388cf188a333c2a38082806f000414a82d7006d0a56b96867f18ca00042834037ae5a19fc632836d188a2e0414a946728ca00dc2e086f306da56bc9ec864c8753035406c83a90d1a54420e4ca3703922c4a202c0ef07bd0fde5098b3e87d30e1c91784ef0b8d001e00383e887c3001c9b941b3800e06ca0cfc007033d0f7e00393668783001c9b8439f800e24e219ac00725710cbe00394c885b7001c7c742d3800e1d9a162c0070e750b060038770817b001c05e42af800e2012132c0b5195d09564ce83f6841f0e243b9837e83972bcc6bb41c59e06114c94a41798aae15845c741478cca179203bc5d100ee051c139817904ce07120bcc6eb0d9e1d3418d81792dd65adc2629296838b051c1fa807723663094b0a84bd2a3a32b437586ff03960cd20a3c147184a0954311820f07ea01dc13381c510b61f441328ae12cba2d4a132c07704ce309412a8623041e174413990bd097a436c210833316310956107825507ea01dc2e88c03165609a41398333217909566129615041f1bac37f820f2a961a1465c869e841f0954107425d8cca09a4a8293e484ab36b4aa5420f875e3094b0a807704ce17441398d2b07ea12f483a90bd21b643441da8c0308422fd20e5d0dd02e610fc75341c5aaf234744ee8b2c80ef187c03b41798dd6552c34285c880ef30940e2807707da099c0bc83af0716216c83387d12cda50920e2c1c504ca072ca7089312dce27ea0e5c1c52482071481941c79cc60f820e2cc250ba25adc0e2861f2605071620586cf0c3e06bc05f8105020603fc07c8b812d7247cc66e951d02d6504c2a894a9037b0dec0e641af894e395446b417989ee5aec649416196ca31a2099c62b1199039627f8c1681bb0d6c38887cd10ae37ba03bcdb52a950196032816923190196032807701f6423c07e914501ba398c7c694ad1fde03948048ed90ebe1d843ba879b036e45940b0902b02f204240ee8e21035e04cc2c183b3098e191ca8e850682c305748c640e5a28a3e3416582d32a464b9486440cf800e07740848fc30ece1dec3be875d0f320244197820e804b07742c3802480cb001c7318f8d00f2144402590c91fde01948c780e522f611ec0b0875f0f3246340ae816f205643548479009021213cc07080cf1db2083c3b3914505960ecc180834681cb4634032918f00f2012c7f788f922e2006c7318f8d02de4024914921d23f603948c19187140e418a032ce6300f2012c0328fef037a4022032c07900360714032922922f5019603291872b6a46320e2c48f090a45ec0329186837b05bc8c641618efa46340ae81612055019600388f922e20f74032807900963fbc28890c90066398c7c68d2f086e1d7c3f8918d080a05742ef825d02121cfa072c00708d645c47c684890922123c2419183231e461c1ef80e51a5e1d6c3f68457128e0dec8b281ed07d2093400141af9cc605a47c694ad129a3fba0d6cebf1e2a180479541a1a042057c89241659a520a145d3411f995e347c1628555016b) (ReplayFast.packedGroup 6 0x1ce439b868b085e02ca04ec38b2d2e17c400087c3007a0e0c1728d40807b02740fd8884801f00f436894130d921b0400795670a3e1cda007c6c107161b24a2980b71d8e16fc2e186c705120ebc007876b14461a840cc865b1cb502de34d87351f7a1cca01ec39700464a5c2f7803d0d0a3b8a01ec5ef07f617c412c8189072e008c368941305124a5c1c596cf016e14dc07382cb014e248c375951d0ace057c0be9017081a3b1c366817100520d246328185032a14d48058575001e1dac1c1878905d60a2c1768f470f423b6401e893f0eb60ed43c19053294240720cac37906fa4c820c2c185190e0d543e78827247231e20c2c285030a293c5c38359172906162db870916de16cc5b6414f94fa10a45434145a84a15e2083cf591fe640ba073c31d0da20e3c0a794210682368405d80131cb60bb438d848712320004073950105960acc2a887a5094e54e426388f109c603fc32d810712d1039e00081db0f6a06141e29421051237a400080e7032a55cc79d81451cc61b1c26185f303fa0fda0cac0bb030a0deca10838f1bd25404000826f04da37640a285bf0d0e516c1bb823d0a69051605d818506f60d040a285352686194c9124145828a003a0c2c18501cf37a4073830e830b0d0400081ef1a8102eea8083a70175053e00081da82931704161945b26f9051e1cd834b0fd61f44128944a824b5974a4292d681bf096406f8bd717f62d643108a5c81bf4d1c12c80010656049406f8495028e32bc1b6850700224d7c48d85c117d9051e24a934704b20004195812513aa13f400e88bd07f605c44b78147101a161c63a8e0d1551051e2c6814e81bf037c5d485631499037eb0f80cf87a20f5a01ac0cf00b64b341d496f90002067401a838d1cc230fc01086c504e21bfc1658b5d11ce0a1436d8f77112e3af201ac6d1286618ac06785ed259a0ea408b8be92df200040ce854f0a92234c2bb841d000e13f440688bd181a34440f6815f02e205ac16596e512de317c0128311050a313c2c38404804b3afc7bc911b2042448406f8024800f1a5c71c8d43119208c40d682cb08d607b402f803501be02443ad82af000e0c5489540cf8bea17bc36485c5019e1c641bf412d938625ca08bcbe92df2000408b85490aee32744d786db0c5605244b986971505045e9328e39181a17040d5865c819f49940968db7271d02ae7c98f7305423872054c34117ae008c148819d059617c42fa889928b21b042e1804f00661c04218815f11ce5b9417384d301321a5c10682070122023c3ad82af06260c548528eb1054e443a04bc38b01564da203fc269028d01ee0d58fb080a7065403f807b072a00dc00081ff00a60fec1248117012e00141b280a90f92208491c8185169e2b240678b86830b0a14001836d07e23484b2e8aec815301fc0ca86e500f60e5401b81ff0022014c1fd80a90492045c04b80050faa1f8c3fe882d0342496c10a951d12460fc40b8821916962d3c0c28421239a477c2c3909884330edcb56832b07fa2b1210acad72d5a2d6a0d0c85f0faa01fc0ca86e500f60e5401b81ff0022000492d8bab0b6e2eb4000893716c631943338274832b01fc03d839503fe000402983fb0152045c04b800506ca06543ea87e303422d64b568ad283430d9437481a104322b620d0c3b72d5a3eec45a8b10832b1f24410923902a501fe03d839503fe025c03f8bfb17262c7c0b0c34b0fe901fe0ff8097022e00dc0088133124609241f8951d000201ec1ca8053015200141b2807f16a22b2c5ca80cf8666198c96d407f984618ac0b8816b050a39d414381a11fc6420403f8071087e01cc08481dd05a644841808d1b1c723de417880cf21e904ce1b6826480f707fc02980a90492045c04b8005006e00043688215011a491c736952f13aa405c1f596c1246e007c842815106fe1c642968d27052a1bac4cd84d30132038c0b0807b184604cc0d2819518be18ac67a407b800200dc04b811703fe085492389d500a6001491b801f02a20fac12496c1210a0dfc38c852d0aa60a54736808d1a4e02a41b286d100f60b5c120429580220a5216bd2372d82405ca9783fb0dd6266c269809901c605840ca8a810dca108469092511485065610581a518be18ac5f0407b842a00dc9238241000a0fac12480532d8242141bf87190a5a154c91b800103fe007c0a8809713aa0234a978e6d022e004405486d1025230b414a86eb24b21b344cd86670b5a0264071832b032a01ec1688adb20be28b2120c001012e014c1fd8037011a001463a81ff0956086c1b28117002248e440f882b042a491c12486d113aa0facb609237003e42140a8837f0e3214b42a982950dd61b342d691cd025257a45b1421b975208245544219850a0d2c5fd8ae517de2004b344215842a00dc0ff801100a6092404b800500021b445d292810bda1e040598219086908560ff80a9022e00042f886c10e6a1cdc34687c3068e038a0ffc3f5000a07fc0548117012e00044ea8c230a0e104c10a81290c5232bc57b8b6b0bfe17e42fd8261026d085602980a9022e001410a41ff87ea025c02980a9022e0014000850703fe0856aee94dc83ff18a43158cae82f70c7c06d8c430d360c6c39a4053812e17d494085ef0d82493ca768ba51a8e014c18f80a9022e001401b800102f6337400e85071a8654741b5808d03fd)) (q (ReplayFast.packedGroup 6 0x2ac04e810701ea56f45ba40f5806e055c04e81072b7a3a3c07a4107813a00dc35c8259099a08aa07ac6a92b7a0d32079d00102d645ea035c0f501e600dc35c82ab0dd603840ab86ef195e02ac06f968d199601acaf487c72a1e2ad445481e281eb1bac07086ef195e02ac06f803702ae5a346658b410a5e03ce3758b7b01c3026400840ab800200da035c037000200dc0ab86eb0dde01ac6578ccb171202a466c406b98ee1b5437c8889006e1bbc35c82bd0a9a10540688a5b0c5a38ec0358b10806f027404c80370daa1be444487c908d202ac5c193e504b232ec41a8c7500221b04115867f0cae11448f193ef198900de1b2809d08d200dc36a90cb0df222243e480ab19224fbc11592bd149500de04c8011006e12b404c80110daa1be44448821106a134464d84ad025e1b0433f865708a2146428991e30aa62e4476f87b306964c3a055c09d0132004401bc0ab006d02ce36086c50165037e2d785b71a7902ce9fe872d2809027604e80b3017719fc85880368167001c02940ab8e3e001a04ec09d0dd632a204ec09d0dd61bbc65780a9015612ac63e40ab8dd6322a054c5c70e1a0ce204ec6eb16f5026604c80e700a6026605d8a62812f019427e40939b922d7a014c029183a008c1b5811b0e010246383925e80f71ddc0d640298002008c0148053042601ec67d809080f700a4011928d00a62b3403d40919a863b3a03ed02d190e04b48884035a236112488a40298046014c34d8213000200a45988d408053008c34d86a1090e014c109802900024df42e081ab006a305c024c647012500d6281945a80534ca43298fb0804700a436894130046001c2a3807c8053170400340238292001e00780070052008c364804880470e2c0118001284a08f48de848f0926535c738402980020e2c00780070052025c01a80cd0121025e41f8619092608f2048c0070002003c85a8e55006a035c4424035800242d472a8ece80530e2c000848f047a1b1436485ef248a2752012c1eb05a5001e007838b01ce000401485f10bde012400392450d8a1bb401283e72452598c8fd80d90d3e0b9461f402586da000c008838b28a618643439041004a08fc14f906f24fa44fc89e9083087a3172012c065047d001e01480490bde17c40c4839d001e0e2c01180e700020b2c4ea801101225a5c04c88f1013a096c08593c506fe0e0c19d92cd0d8a522c38086ff02d605c405480b3006a025c31c876b08d602ac8878fe321023de48938007004902ae142828316ba3e9c86a80f301be02ac7f8909101c206ca079d013206e3eac79f8421034a291206fcfa701be390c71493d71d25037e86a807305b606cc3be8fcd0b9a0532059d2cd0002037c7178117135e0d7c7d340a9a59a00041ce80a901be06747178117135e41fc05980f31eee537c75e40f38542389c72f95891c8102ce88c82a11e2502a696682590c5604a46118b5d050a02a483d8fdd1d6a112c7ba40a98bf617e409b409d86da141caa08cae81330e2c0c485f104b63142048c0e7001e2bcc912864715e60004047c4a70d3101260118291031217bc1c58023253209341bf8c5107ce186a014c00f0d9216fc0148049013a039c36085c30da21b1c94882bb1abe02cc05487010dfe05cc218956729165b9412d85f502e205ac281838b28a60004165809711324f14083819700661dac2698099011e327c07981a50121023e195811f011e2d74611855b187a2f549cd8a74811f134c173848701ea023a08fcc870ab6033a07ac0990c5604b47488007834a001a059c0e7002102a607384310716000465780a904de17d4b1a83fb009e102402a8bf30a0e0bfc1958f23016622f424a856301ea104a059cc230ab631ba054ccaf0862354c4d6836d0266301422c409d8b8616fc21880490d9200a494882bb0d821b1c00780e700021b446af809d002202a437f825b0a062262054ccaf18ba33e46908bac813b000413785f5081231d400b8a13009e0fec04e8c870956086a04ec001013a04bc99b834b16ba18ac748409d94d62a546908a4880931b2401492910576559c0c0838b28a616fc2e186c10b5a1b1c007802301ce000436882cb033a192c5e8818b031e53f4019826f013e26c42fa82e11abe0bfc218801306ca0fec9b491f5009e11ac0da948b2dca012404882cd18ea348c5ff881f095a495caf4851502f22eba048c09d08d6134c04c82e703be083404884870eb6023c18a82ae813b134c11180988093000419585f507f60d9400980e705960124054809d193e38dc269809903c2253204ec3b70fc62084a67404986ca31d469188251052218c3f583b718122f2c5fb812d04e900a600780e715e616fc007838b0d9237c4a2980011d9e1a6c981876a801f0e2c01180e700021b441cb94130022003c01486c90d82170c2df94531ce20c7c05b80490e6e0ebc1d6876b0d42311c07c82ff05f6196c1bd809d2de25adc542836d1f16047c001409d800204d42a84049871600040a24029801e039c0088001013a0ebc014872f063e15e2014c0e70022003c04e83af031217bc2f886d1072e0e2c01180012a9602cc39980290d2e264c3b680f905f60ddc3668871277900a6aa585ef0002039c008800f0be20274059831f075e0624350876b00520124b5b840c816702cc396857b0d3102762f785f1072e039c000874d013a) (q (ReplayFast.packedGroup 6 0x4d2468a82850216326461286eb17fa4504219812d0842445a085c0bb0002043409b8d19026614149a48d150dce0a141a58aa1021604c40a6839b0282152c3f081a703a904de098810d026e057c65783391745057e09b8267021a2e8c4ff813102be438c5c08c9882bf04346e14137821604c405d850500ee4d2464c8707026e2e7c5519203022d04de03b8c990e0e04c419c862527523912098c1370262142a0a7c111165504c609b8029021a02ec5978665026104de0868c9700a202ec08594130a961c342828029026e4d240a68b71132e0444649414d95422e746628d15025e05161428140826f326403b8c90826b0ffc012413180023462095c051282502ee05d812b00523242095c0bb00ee3264383810b026a1f343e387d10f92215c8f587d30fc604dc389813106ca0d2c744923b098e140c0a7828502564d246864137826a1f243f187c70fa647ac05d807719321c1c085866116e20d2c1cd86e31d1255c484e923b07720edcb11847f03d60c4c076811f022219da09accf116e104ae03b8c990e0e3324b1695c50a064d246f78b9e817702ec085c10b17b502ee6478c97026a04dc05d8c99283a2244425812b14f6082ca1e8c80826f042c008413582520af45ce410b821a042c64b410d84560964ade8b708217305c2828029026a042c0868ce9173a4cbc550410d983a00a4662410b983a0d941b5802502162dfc03b8c990e0e546c6638623067a2c2c1c7810c821704d403b8c99183a0d941b5802507fe042c549855f2a362a8a09acc1d06ca2a7c5cd8c75207a339a099c029173904b60148ce8825318a4352411f8fbe2104160833500c60d8207bd5392ae6039caee4091849a5bfa028c09100a21c5c08f85d501ed047eb89809081ef024407b81731b76047c36886cf1681047e31480f713c6024207bc6d10d9e1b4c0128deb081637843148a5281a317fc07b40918da21b4c205809101a20094223843b00a2047c34d8dfb053a0a8c6e897211b81047e0288ddc81a301446ed82a91bed024606880910da61b3c368840b1aaa07940708025092a105c5cc86291005024636886d3004a102c0488d5c81a30144350406d879a2e0a02ec10316d10146028805d023d01460368051112a3572036c0510d761ae403696651aba006c906406d80da52bc6fd8697025901b602886d10d9e01b44d3895e80db014436886bb0d721b3c30b95fd01a23574314806d04e62d046a640d181fa01e400d861280a3034435d86b900a247ecb5c802f0d2e0a3430b405181a24874037805d004a1b4436786d30816222c283858300a2047e03693c680a3380470280511bed034601286d10da6102c0378091043d017636882cb04e60172048c0910f5a355a048c4390882355202ec05d05960344012811f1c0a35f473197231aba24ec048411f804a1b4436786291682359c6dc8e630451034602e82cb004a1b4436780d1023e1a5c31495fd168210b40df8128823f0b2c02e80251afa398c68d8d5d1bee10ec6fd91fb00364c02068c0250da21b3cb5c89a71bf635f47318d1b043a357202ec2cb0da21b3c08f831700ba04cc71c86972bfa269c53180d080bb0b2c08f8135062e1c5436887170da6370406882d901c2079c6f59003298e0d942d58dab0b0605ac733805d0e9104d636886bb0d721b3c4d38ff72d1212644b54133862e47ec90e96b9005e4f44164412d804a1b443698e05086e271a08fc6d10da6102c09686d10d9e1b4c0f282cb14c6047a096cdb305a2375a094cd4d088e36ca08fcef30d9e0db436886d304e636c45a08e1b2d5e038456681e70736377a080c101046d034636886cf1b3902462228df6804b009406886b701a20094afa80911785046e2ab8132812303440148c61004a0344094811b0122045c233836481232d8c08d80d1004a4d24611850306ca024208dc02501a2047c1198678822f051c38940259856034408d8117004a04a42e886250cf23912086c5f7079d009608f8c6101a200a4012812d2a02092cad64025821a00945e1410d821a04b42fb8bc301a200a4ad6838f0682073c0e39050821b308c0688029185204a413383e916b900960688029185204a412c8b5d050a587c61980a9070e48bc1f4814106620cdc338810d004904ce25693aa825b03440148117185204a431285db1c89044613386df01520a141a5839b025a48bcb0f83e90fc219cc3388111073d04b61cd834b0dbe16bca5d8c33115622b4459826b04be17743e4887f0fae21843f5860329fe043484e83b907ca13c40ee83e0823f00a40684117822e14dc06886cf28262baa08bc11701a200a461489dd10b61f043f5853720324da41c68b4b035228fa08bc0d1022e046e0148c28822f1c4419c40d1985e034408b8df91851045e00081171852047c08d853724ca360408d411f81a2046c0468d808237046c61780d10c5204a45ae86dd06d1046e08b8c2901a2001a08bcc2f1bf2034608d8c2901a230bc0c6811704fe2d74ae58aea823730bc5ae804704b25c744a191e08083150c0204117985211a426682bc8217099c706410798f6041c2e8863101a1041e2e8836500d6041c09782f317022ae454d828101a1041e2e8836501a20ffc19340a184ce028207ac351257d038605980e0816f02bc1f640b380d619fca7080b6815738ec57c409d82e60192035c06b0166) (ReplayFast.packedGroup 6 0x203c313422fa5ea08bc16ec3411a810b6e097822a84970e3c021950101ce092a16cc3b3036e001c00886611ae20b5e13f81ff05a208cc35e82408313082c0c44011802232a206fc01101bd02d600880b485ab004433d42d38022108a168c01108c505fe008817e859b004445341bb802206ea164c011195d0b1e0088b40857b00446e141e58022079215dc01119950ace0088c4c8563004449642af802217a2155c01113590aa600885bc854f0044866429d802242a214ac01109390a36008850c851700446a2428980225a32143c0112ce90a0e008961285030044552427f802258d213ac011127909be00888f484db0044505426b80222582132c011197d097e0088b9684b7004463e425180222dea127c011160d09060088c8a847b00445f2423380223282118c011136908ae0088a84845300445564227802228e2111c0111711087e0088b14843b004459c421b80222ba210cc011169108560088914842700445d6420f8022307a0ffc011196d07f60088d0883f7004469b41f180222f020f7c01119c907b60088ad683d7004456141e380222c8a0eac0111539073e0088a8e839300440738c82837f188c01241bd8022320a0dbc011196506460c88076836712ec03b415f81da0c240af4021849a0a441928020835b03b40db41ab9c1204bc18240f1974a1b042e280f114521c6464441a99b5200920d3c52d00ed024ead480768103020404941a5804a55ac34b88ea806b0094319862b195e16fc00685f1170206840098619034a110401a86971cd5069601286330c5632bc30c80030f624ce434b8ebb05e22a1201ac025088200d401286330c5632bc0d0c40711f9066621c84411d660a7c7694195837a0bea0c7c4b31f82197c4558181106a0d3c6d141898312498cb29418d874e4f520c4c7110d5650d43c78791249a1fa41ad82d5077904f68b791690a1e416a028c051027906160288e3c82fb014469a417180a20fca0a9c0512615051e028923e8277014478c412980a20aaa07bc05113350386028876e81730144915409980a2244204bc0510171020e02893b080b70144aa6405580a2093a024c0512ac9011e02892068087014438d401d80a21b32008c0550de6000400e80e10026011c00380110b7e18a437d888f10c622243e483650092010c31480e127023ff402d8a4f2cba072202dc663012d012607086290df6223c43182b115562abc554835d14910046023801100aa007407b80550de6011c003801d01c2004c000805b0be6096431480e12aa61bd444788630092072404b82b10087432c02140498c520384aa986f511121f241b2965d00920d6c5df80831ffa04bc3318a4e812f28ec51a835d1455010e44487c902a6010c041cb8714862f145644043911e218c44487c90c52038414280432486597430284b880b7015400e8047000e51ca024d3e505622922023c055003a011c024805b081a05249404049a74e015200ec0550de6026400280130002092400e85bf128655cca9c8189002218a4a768ba518b64b941228083248a3b8c30786890d0e59f402480c3216a3df40cd861d041d012602880251a82129c04b86091179007602a88f10de602640028013000200940238049002218a421880ab0252144436085ed003a28a472a839917d504a602a8099000a011c0248011015607c431480010bde3504107805107860efc26e918c81570d149e0404980a200142e093a703124b9420e85472a9a3ec40d5800100910266011805580aa00940948099024e051c09d80250c5a41c204cc0ab00a20262055c0ab027718b409d9490815711a415e82270c5a1b7437a8889104202ac1dd814fa6ea01da09dce3b158d015609482bd027601520a3c0510252026615e82ab08d101560948469057a02640088e9b1b060c2c1c694d90d8e3cb402a865d058e33aa094c14716ea35c4094414781322f7c070814f11262dd407081471955057e23f83de829f50743a141338a021e8c6b0409994c6053c0c6809902be507444391eb031a04cc64d415f80a2053c2a6922a81330264655414f831a18a411582592e3a2dd2099c05107220d0457e8fe700ed04c600089a68123184404840bba562463203bc07702662f6a03bc13101760b7403b414d8742009203bc14f06ca04c40128c8f18e600a4648807707fe3264640836b0abe05320a7c1312d1e02ea0a6d51b192505061619291187e2bcc19485ca826704c4099807719321c1c5b88141029a045c3328661120a2cb4119814e829b2dc4098813300ee326405d819d04ce04dc619961f2dee48bc076858503c211fc184806107bd05060a6853702810536099813100ee32645b88117029a1c1c4cb8110829b04cc09884f70466324a08bc707022d0506098945f017504de1a5839b0f9504ce6488029026302ec0988c99192e35c4070413180a204c409980bb192e004409b82cb012630045ce839b099a053209bc0510266325c09880bb026e0aac0af8c01173a342c1cd814082bf04dc64b813100222d1c05d414d9a1605066828ce8826f04cc64b8131002202ec0498b288267014464b80bb099a11a2098cc97031a04c46488c97008e02ec07392810b82372421341319922039c9ca80ba825b0144266410d968e001a049c5c10125042e1cd87c70f9247ac3f1944f1d1102ee05d8001021a04dc68c85050266)))) (q (q (ReplayFast.packedGroup 6 0xb1c15740538dfe1c0406f808e804f1914006831f0d42038c8d9928d00ce003402e80270d96015407180e100a639cc06f80d081c70034350864510ca0e9c79c967f068a5d0c01e40e180ba3212068c27306da2312013c05d02e219140068865004e435c8b386a1068e03f4029827300ba06c473980df058e0db486190c901a2000a06fd6b70815036e04f94251885027e3998737075e310a013c02f004e0064322800d00ba0a4c029809f2cfe4ee439b83af0d42019c05b836d0dfe140c208808e816f09cc46240af82860db204fc0530c8a009c00680af075e0e9c398869f19f6019c04f40af808e0034432808d0e6a02bc017801906fe03845e340af801a1a84029864507120d1c07e809f80ba05c49b58e72811325dc012400d801a0174b7c4085836e005603b870b0592004406f83030576453c982400d801a011c981400d808e306402e8047001a00940428015001e04ac0578d410d36040c07c80ff0cce226c77282b504b202dc04482c9036e004431188508113096429b802500ba011c37586ff0e02419c9bf80db054a027c071851f0111036e023813b23e502de09580471a8203e4772825911360ad41c5844d0d36199c07f81030a6e003c012805d0e5a001c1bd83770dfe1c0425e80e301ce02dc04fc0db151a027a073d63d01ed027e04f8adf1561027e04f885081c70094071840b02d62232071c4df09ba2232057c9810d2e32b40038738810b56bc1b881051b1d005600a800d010a32b405740db9566140c08340af805209cc07140898336048c09080ae810b011c046802500ba0b240db805304fe004431182c72b810056023808d001a03fc06d81af1c9a06dc1438395074e1c24089400d808e021c0448085017e0034a70818d0176023400a82370ace06dc10a826d04d609d413787090cc60d2c2a092610416413c7b340bba9c2003c1c5950a802b0224043818d1c720052059c00d059206dc008821504ea16dc12e4015a9c20054013804701c6096413c8029000a06dc10a827506ca1c243319454815f173c00e405580aa06c2047c4bd011d027e0cc8e6a811f05cc739407594ee29fc5208a79038a2a02034c261023a07b202ec6850d361d34aa5805d13461a1434c405d8d0a011c05f80cd011d011e0ab80770c3e0904259805d049e00040088047036e16c43858bbd04a1017630f80010022011c0db85b102ae01dc385812904560904992825b00ea094202bc06b0e6d011e381867f02ae01dc30f8001002202cc73d8241049e12cc1288269008e45049fb836f0b95011e0ab80770e16187c37785730591001e1ca80b900ba011c02b81b70e12001c008866102565bc429b810080af0174023871f0172191c0e580571ae24d744d4405780ba011c38f80b915e6039c1c58257124e30fc36483790cba56a40118ccc808f039c02e80b9008e015c822841b0592004438f80690e1a08f411881ff02220942034c04700ae106c008805d072a02e40348267032901a602e80b901ce011c1c582f706560d941ca80ba80af015c05c838b01ce011c17b833b00ba01a461f81cb0d960de41ce853480d3015c0db8007002216c438481bd01720e2c073804705ee0cec02e8395187e0aec1b28349034607c4169806880af0e2c073804705ee0d0c25b805d02f5011e073805d008e0e5405c809f075e00dc38f81b7000e06f438481d3071602e40ed8d9702a205f413b836d00ae01340ba409f81ce01741ca809f029202e412c8195208a0b241c580110b5e08cc0ff825b0dbe06ec057807702360d240a041bb847a0b442dc822a832b1c1c35782b3041e1f2c05781ba813f02e41ca805d000e0a2c0de81d301ce0e2c6cb809f06f2065204fc0b9072a0174003828b037a074c07380470fb6072404f93a083b70d4c11a41d386ca04020e4c00706a209da0d1c07705560a3416993aa832b01dc00381bd051601741b280e707160e140c082ab051a1f62073c04701ce0ba41bd81950586001c1c581d301720e540db8537037a0cac38480ba82f70ebc01b817a832b0b0c00381bd036e1c2402e83950172044e13f810081cf0b0c0db80070022198402e80b901ce09fc0db8709072a040611e82d125dd039e1618007057e0e2c02380b70172044c4be40b785da09dc02b819480bb017405b80e681f70e2c16740e7825a0e2c19095f3141a1a8205bc05d0002004405c83af0e1e0ad416181b70d36199c982886b115e08f4128957103fd01761c5815300ee39ec00080b900ba035c0fc820106da02dc0f2840b027902de1c58153025a0004232846103860eaa02ec05d071604b419080b907610176000838b075e039ca85876a808f0e5405c81f300ba0e2c566812b016e011c73d81f70b2601ac39940b7825614dc1c5832b040602e4080810d034602dc14481bd25da08f2073d1411cf601aa05dd1f90479017605c836d0d4207cc05c805d020608dc1c995071b7a1a6a02ec6a1017603ec251805d0a220be496e884881771a8425185a10d3600946de8e19017502e61c780b9025254041a08da1284257cc25184a50646036c110821081730d04350800b01ce07940088341049606dc0e485b12842076c6a08667056a03e43248e0f1e75002e1c78e7b06821a8411783951bd201dc1c7834101ce12541d380b9074a08cc0e382dd01f2040c79d844d0016403c169815102ee) (q (ReplayFast.packedGroup 6 0x27c4164408b86ca00ec0468123056e022a053c03b049d022e1c680ad036604fc2a7838d015a029c07a8dff269902060408098806302b4018407793422b3a018c005013e00c404580bf0192032c0668acf00ee051c15c4031825a027c002803b011a05b401880db00ee037c2498d0082db0e34af8838507061b24b924031813e00ec04680a7071a03d410b8dfd17a22f340188385032242d46bf40a7814e02ec06f412982461c242598d3f04a100ee00281290075043643a825080770434008816d036e16c401d809f015a0e34158800707025bc4365836501be114488f416d807602b41c6817080770e3401d816d02e30b0c003838282db048c0ff810d00220ac405c823d022e094201dc18103fe043400882330aae00ec1588d71131a096a01dc557000e369410282e305921144333803b2ac2145a03bc0ad013e01da0adc12f03d5055e162875a810b02140a3822d000202e400882c7059a199407b81e50bd6216c3e893e505a904560e192fc810b049c0028e7d1b1a45b4042811481cb30748f64035806a119c0724153812e069a048d3d1208a22ec04886548293099c0084035806a04c607b8010806b00040728c192ae649f401a89e50342186434b900c806b039400093032ae6102493e8005017209c45d28245006a0a7c15081a11dc646f40a886971c46392412040e581ca03e416440e5826203940a0c029000a03e407b8c871a7634a42ad8c1d181e3c346878ab12de22cf2098cb77005218945ba40e58262394c0728f5f02c635ec0a08001028703e407b8bb08283154c30f800101f203dc60783871a7504ee083918682670a0c0fd855503f9048e29c823280ff093c0ff870700fd00962278024824310dc012411d887a009208dc4970049044e21d8024820f10fc0124103888a0092038c071004901ce03980248203112401240ff8882009207cc62b004903de318802481cf110c01240e388720092070c447004901de298807681bf14cc03b40db88ba01da068c19700ed02ee22f80768167116c03b40af8a4601da056c19300ed029e2608076813f152403b40978a8e01da047c54500ed02162a5813280fb1b9c92d40138052004a035c4c700d501d629f819e80d7015c1b2853b072201aa037c005002501ae0a9807680cf04bc49940658e0e017600281fe80af09441a58057057a0a9c13f85370a0254c4093835700b6042c11e405784fe0af40ab81fe80a7089c105821a807b00a401e805d00a6003c3338065000a03fc34b8fff00ce1bfc382816724fa1b0c27485111606015c6078bb1015a34ea033c0ff00cd019602e800f1ffe1a5c07f806500cf05cc28895a080cb01740078fff01fe00f401480250c56144402a828522490156b5790e080731084012402789ea366a007c0ff00ba003c01c927d00a6276c01e8027004a18ac002927b13cd009e0128055004d00e64ed80ff02e601e42c4803880bb4d240b9951a801f276c029803d24fa00a407f8005001e009403c85110a0a012c9448b0300aa009c02b8c0f17620e6c69d4057804a18c419f826321a50156a4f869a801f321c007853706ca140c1778704801f00944ed8053007a49f401480ff092a01bc00280790a220064148805502e6003c318805d00ae079c870405d966a074460440578d061784870400f805200146078bb11a760e6c007405580ca000c896829b0872430a029cc1702e61c0436080ff00f20064a8d829113b600a4282851102de00f493e8495000a0e241ec83d30d2e0e5448e8a150a0a140c1b28025013a07d4643805307aa033a029c637225900f601b87b502e6305a01bc38b24fa00a407f803702e6140c04b80250a22546cb7c803d0c6e44b404e403da4fa00dc0b9951b13b65be407f85110716398c17f8697000a56d401e81f5190e156c658403d804a02748bc843922dd00de07f870502ce49f437f86c309d24d24b7c89db02560e2c014800502da056c2888e63038e0bf434b8037094e3954579807d13ce00949a496f90052001401e91c1174232c201ec4212392445c2fe91c6806f009429b85910746273403b80370aca0dec03e89e7096634cc01e862324f500f68e08b77041231e201bc0750049009e5da9192802b08f40148bde801f2ec459e8161181d00364758024800b0034002812b01761a64350868b0ed60ebc00785470aea015a007c005001a1a64432800f0256017400a8067004e13745f48e72804f003400280bb0d321a2c350876b075e0d0c33392e310ca003c1c5805d00d6036c04f8349007a0e0c15a80530109005600280bb001a1a6434586a10ed60ebc1a1866725c62194007838b1b420174013806b01b6027c0578349007a1c041c181b7056a0052013c005001a0e2c02e82551b422194b5b80a6800b003402e8047004e00dc37580050592004402a808f004a188c0b9815d04a21a64350872d112a4b12047c047004e00dc002800d10ca017404784331ce602cc898872b0d3102ce01386eb008e0fec02e82c9006e001400880250c46003443281b70e120aa404682812085023e006924080ab003402e805501130f8c012406780ba022202ac05d001a219401386eb008e00dc00280b3001a4b8c34c86a10d16019c02a838925190156013872d0cce00344328047006e001437582a9002206dc362805d18820dfc01782b5260a21a442a81a507f6) (ReplayFast.packedGroup 6 0x55a048c01303d2077c81481592111023e000803f2a36267201fc001005243141f790c5007e44fc04782f9049a0a5c001408f9cc60a8c775403f8002004c01f8f871cc60bd41e380030632010ca8d828f054a00bc015403f80020b2c8628013007e546c1a1833b011e05740b4816f121601e48148feb211245ac00c801b02123b6414784310eb6000c8ba83dd065d023e00080130a060f1c001828f005e2304015405b81ae031c06c848500b5022e2818000810b1414000408391b6000203fc4670001007e638801f00fe009c63a8bd722aa211442791eb0fd63f04333802717ae082c51e83bc80ff0014000802717ae007c63a820b17160d2c0928b17005231dc678826701ee1f243e596e70fc60e5467183bd27fa0b0c19580fa803f0004013861f003e2e2c6388bd700521adc63b8cdf0152046425980a3162d009635b8000803f31c45b6802700022f5c1c38561011e154c1a5839b0dc214142d1810b0b4a12549f282032a661f8400f87e505321f5c3ff909d09e6009202cc879170d009e000836b000200a4000822d00ba009c02c80830f6a021403f80f90286321c5588cd5265e34a2042c001045a01641308b3307923824042923115a1021602c81aa810703dc133807f8f6a09cc8644077826a0c9a037ce351fd203fc7f7403d807a0002035c13509ad01a621a814c80cb15542b08ca2804f00041c887b50e021b0411683db044a0f641a2808d074a009c48e405daa36000202dcd8f014d0126000829300921b1c9e54059983a000202bc0e101c63c3a01dc03b0202039c08e8f00807700ec78581211e29014e8e281131e41013e027810101ce3c22027cf1f01c246ba025c001005205040a1403b8206041c8d5400b801604f2015c4310299007e371834b073604dc14d87e0802f0a4c14880d500560542008c2850075002e6fa81130135002600086ff0d86007c004801100521bb42a7854b182e2fa49b5804b04ee002c8f68016803f000437f86ed0d8a248c04b854f0a961c6460b8be9003e012ca34800b2916597c8f684548097000401e8187001900de3858bd9180e2d542078c0880634d2400040178022002400b8f592e521a8200bc0010e320bfc014801109c6152cb1e890b02ee002c981815080231394a3784e92ada00240088001000e378c38c8c17006e4d2471981050dfe06a4b5c80c107f1004e38280008023000427487050dfe1bb40b3808880130044274804b001100460008e990a9e152c00b84e3009e004407293031a250046027800b80021bfc37680888013000400d8059269206a2003c0290003002411e8007000a004c02e800700020904119822b1e1a0942003c1310012001400880070062015c03f4009800a014c005800900b601dc02b838900d20a2c0324069a7a20244035804280b7014c005800912860a1a004c0b9010a014c004806f2ce6016c43d400980a602140008741001210c4164808300d202d401c90c28107014c04280010e82001403780090862059c0b5808b012e020a045c1331c16022a041c08310b9022e16487410482094401c840280df022ca76806e811702140028053015a000420482490be24ffc2e280ab052201e46a08867118901be0428053015a01bc5d28c5b00b70e2402d808b012d02b602982490bea17bc9d394ed027203c2053c1b302a5021600882c90c4a0214029800b05390216029800b058e0b2400885af19fa029c02b922280d7274404b4065849e5a1c128405380ee02fc032836500a602e400280cd00d602b404280c9044502b608a80ae810b3a1441490df0fa21c1c3579669043101ae0328053017200140fd821d04261c1c0328365019a5a1a032c25b0002052406680010022014c042806b01ee04d442c405380ee019411e8053000a0d9406680ad008207ac96c81d4815b07bc63a81cf01860992032c25b000200440298005019a0194018870700ae014c00280cd06ea09a4003817e80cb010401881ea80a708f403b83fb000a033402b80cb04b601940868053015a02ec130952881771c1c3578115160a07aa056c057000a03340568707109a22ac05d4053800a086416680531266078a05dc057017607540f5964f00e901960658001058e015c05f80cd00ca54a208ac70703f9043600281fb0e0e08a410e80cd117e4814af7801081eb0a1439240cd80ee033414e80010466096c05f824124620942066c0b90197001400340c39e1a088a05dc12f031102be8a5825e813745e482e850f22e500ee64385612301008e01180ff023a3baa011c13b1de1001e04d80a30046004400381b70cc200ec16b40a3811e04aa04dc0230022001c0db8661051600ec02b80a3013616c433087130f3e032c3e890230219028e0118011000e06dc2d88661071639ec09482d917b1026e02b82d5052a045c0564007800e008c01d838b0586081417183830d02028c04d811501a1026e17186812e82366c3b5809b2435028e34082c307160bdc4938343008602bc051801b25f9026e161929106a60e2c1c182050186026cb2f80bb1799032e8a581f08193087c20c81ee817f0b6c12d40ad82b607ba053c70b012e016a045c02b06a248d41238c1b2cbd020670d8b3303ce5abc0ec8c5680ef00ec0028077010200c6096808b0022029c01d808d000a35c41698031051a04cc128870b0cca0d2c891845127a2))) (q (ReplayFast.packedGroup 6 0x2602791b923ae040c794400380fe0024003810700e600bca37800326d6403a001c009002a041c00180271dba01cc017946f006a438400991db1ffe4562009c0090a96001c023812b002500562a58007004e3b74039802f28de00d4023812b04e61a5c87091db002700340f34009805e0024045800301fd00260098007000a35c4004812b0116012c00a827321c1002604580088027004c0538093012e00e4019801d005e00ac04584e48057001caae401d805e139c0158d4300861a6c1b99555003900e600980a70166036caf240138026016c019c08b0111004e01780970066037c00290b528ca129c00981012cf900ce06880050afd00be361808b01c1009e04580268053099c0178c32801b00343338039006200944a1808b005200ec1b2803f017e04d42559239104e208438396330b622fc404d402980720094018808b06ca1c744a1800d0cce00ec01980c9007e02fc337866d022e028c38e947700520f5445c81dd01de02f413d403b873603341a5869b0d320cac1db87e50fae48ec13e8619215a061201cc0390002329201cc001015a0034017c39b00020d2c6788267070e1f1c09b961f08fe1f4c0f0830901da48ec08f829f1ea619da006c001001a2ec4010c943176600945d3803101162e445c184d500e900360008b77006200944a1808b06ca099c07b80592b8204d45d58b95061a2fc2000c007005e17dc0a18007005e00040458009025609cc02a40018cce17dcb7a8007005e0004022840b0bee2fa40038039007604d41e680f32955000633385f717d2001c0178021071a102c01c803b0002004c7358043020a52ac2cd809f1caa05e44644001805a0004006403b8cce180408981212242000403d4039a356180488940379b264f92017c285006e00bc01b834b0dbe1c1c01c80bf007e04d40df85af095616cc38885e2807300dc0df85af06961b7c2fb8707007e00e4303885f10fe12a4259809700ae022c8e34037806e0b2c01d80070bee09cc078828501f203aa01dc0370736058201bc34b0cd2199c01b839b18261f5c3f28f30806f001c38e80bb01920244171940507160b0c01b810d0d8e1b24360904100a100de06982e3280a0b0c08c86c90c2900ce00380b8805f0d2c1cd86df06c628143ea4027804e002404184e68007059c001402d82e6000a015c0d50005009e0b180028047121c24180490c31005e057834b002e04dcb7b93e5245e30ccb0f8207041a16142ae87c700c20c2416090e30fa61f7c5468c130ced006e1338a7e802f04dcb7b922f1866587c0f0806102bd004e01d8036802304d4655400b80ca01c2001c05d0016004c00b815d02aa0214045801b000e000c0378053013e042405b400380ba002c00980170006522c0ac815502ba02140458007000a382c01181cd00a63fb4008806680472314b8c823e803710c4219802d01ae054200cc09f0211002e02e811d00d60064003801b004609cc0e18109047e027c003810f068600ac9dd80c11caa002c0da81b902e9008e08e8019000e231400dc2930522036460c802f26d601a200cc01301160474035816902de001c2058005003631d400c80c501fa039c149800302ca053caad8081004d0066009808b023a01ac0b4816f1cc6001c205801b18ea06742888079003200cc148800302ca556c81290871f0a43040ee82631fc9006e01e800500c601e400d8431007a008c0028e63039a021c1c6814f0316075c705806d0232048c08a806522f204848b7406d871a00f400381c70d3a366c04c40638046046c0ce80c5018e03f407390b5052610cc841812300060454031814f00ca06b4846406b8026022c003811d06ca01740368067000a01ac05f801f009a23545458a9106721c1c088406b86960254918806b02510256643809501f201dc67f4095807e0514643406786ca01140a1807700ce00145db406780ee04940948b91012a082c033406d80ba0474093810b00a7000c00980e300a601140368143026a02748b8945d1189014e1428c8704a6033c2ad838700a5042e08e8293052203140858019212504a65d395d919e5049654b8a4b24622a9a091d15d0242457a07fc00909cd02068ae913b076a421a02bd21d26fe069a029c0bf025e030a01bc03700ae014a01bcf05236203fc8d34027804e00da00ac0270101003e01380148003003c000411da8fe000208cc0271599045e0138d32822b009c4f3410d804e2bca085c0271a590426a2f8000820f3d7c00041018476000207dcae7000103c60138e1a81cf009c32340e5804e4e22071d51d0001038637f800081ab1bf400040cd8dda0002065c02717cd03260138c108187009c52e40bf804e2f5a05dc02712b502e60138958816b009c5f140af804e2952056c02717c102ae0138bde8147009c603409b804e302a04ac02716ad02460138ae2811f009c56e407389fe0002038ccff0aae33ca026c01f1511011600f8a42807f009c5ec4029804e30543938c0680470004013808f0006018c01f802901b2031c2888eeb004645d490e848f092245fc8c4852106262bcc8b080912c8a01cc038913f27ba4b341a3875b012a3e1a011c03f0052031c2888022805300040148001011e000c031803f0026140ca2e81c304e645ac91482cb22ea05341ee815d02d2398c0b7804d20523fac7c3908904ee04240228ed90472) (q (ReplayFast.packedGroup 4 0x2dda008c00f000200440028017002a00bc0098001149a00a455e40038006016201bc00318e900d600183648067000c704402f80060702015c0030815009e0018b0e803f000c5c1401d8006338a00dc00318ed005e001801f003a005c02240158022003c06680fb12860052009c12f00250046001804d001e006c00280212a1e4e943e3801123d60034ab8402180022ec40108bb68037292c01580178036005a00ac003026a0d9400280f7065a21e45608029149d003e0078003015604b40728025000602fc09a8001018603dc196400f800602ac05f8135000a00041b280ad0196250c38380b50cc20104057800f002a023a007c003017e006413385ba80030004013800e8003001c000402b800a2ada000c027005e00040158b74805f009c0028caa80570d2c1cd80f4804f000c01580bf005e18940138b6c805f00ac001800518fd00ae017812f00562904002802b16fa000c00082670c4a00ac096836516e60294ae08e8f16f200640c78b6e805f004c13380dc805716bc3128267006e02a425584af09620a1413386250dce0d2c2d7840109965604abf93610f8e017c3d387d510be0ab403e814b06ce0f044aa8d6501d21df40f4824308fa39e2013c001050a0e6cab88725115a1acc40e401d8006007c548401584d20dd2009c0f700ed) (ReplayFast.packedGroup 3 0x7002200044a18003011a00940004003800200c4042800f000a004400c8001000600c4015802d0042382c005800918324c0c00682e104b25bdc655400d819a008a001c003026a004400680190162209442b88290fa203dc1339716801b000400889430305000e00280010022250c001801b003a099c07b86612af2216c09687d1006a0282001c00f0006003401380330666587c00f400d800200c4008800f010a006401b8557070e007a001c00f0002250c06680f7005203ec01a8002800300140008cb1001e0034009802106961a9c61982972981004e00780290002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37382 : (runProg 6 (evenMask 217) (s37382,get4 s37382 0) p37382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h100 h102 h107 h116 h118 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R Z7156 u116 116),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),Z4647,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1732,Z5626,Z1732,Z1732⟩,⟨Z2632,(R Z6666 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R Z7421 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z922 20),(R (R Z5007 u38 38) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2007 71),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2854 120),Z6781,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4212 u38 38) u102 102),(R (R Z7593 u28 28) u44 44),(R u71 Z368 71)⟩,⟨Z1129,(R (R Z5262 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u76 Z2281 76),(R Z5809 u107 107),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6856,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z599,(R Z4505 u100 100),(R (R Z7755 u28 28) u44 44),Z599⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5466 u91 91),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2453 u107 107),Z6114,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3430,Z6986,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7225 u116 116),(R u65 Z26 65)⟩,⟨Z794,Z4715,Z794,Z794⟩,⟨Z1773,(R (R (R Z5653 u38 38) u100 100) u102 102),Z1773,Z1773⟩,⟨Z2668,Z6724,Z2668,Z2668⟩⟩,⟨⟨Z294,Z3877,Z7490,Z294⟩,⟨(R u20 Z980 20),Z5030,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2055 u56 56),(R (R Z5736 u38 38) u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6801,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4328 u38 38) u91 91) u102 102),(R Z7625 u116 116),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R Z5281 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2326,Z5831,Z2326,Z2326⟩,⟨Z3231,(R Z6876 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z654,(R (R Z4528 u38 38) u102 102),(R (R Z7792 u44 44) u116 116),Z654⟩,⟨(R Z1579 u29 29),(R Z5484 u91 91),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2498,(R Z6310 u28 28),Z2498,Z2498⟩,⟨Z3501,(R Z7025 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7294,(R u1 Z42 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4955 u38 38) u91 91) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1828,(R (R Z5673 u100 100) u107 107),Z1828,Z1828⟩,⟨Z2732,Z6745,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z319 71),Z4056,(R Z7523 u28 28),(R u71 Z319 71)⟩,⟨Z1056,Z5053,Z1056,Z1056⟩,⟨(R u121 Z2126 121),(R Z5760 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z6817,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4367 u91 91),(R (R Z7693 u28 28) u44 44),(R Z491 u90 90)⟩,⟨(R u120 Z1223 120),Z5301,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2364 62),Z5862,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3323,Z6909,Z3323,Z3323⟩⟩,⟨⟨Z690,(R Z4555 u107 107),(R Z7823 u44 44),Z690⟩,⟨Z1635,(R Z5508 u91 91),Z1635,Z1635⟩,⟨(R u121 Z2538 121),(R Z6394 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,Z7070,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R Z7359 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4989,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1919 u102 102),(R Z5693 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 Z2777 62),(R Z6762 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4092,(R (R Z7562 u44 44) u116 116),(R u7 Z336 7)⟩,⟨(R Z1101 u30 30),Z5239,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2177,Z5784,Z2177,Z2177⟩,⟨(R u57 Z3030 57),Z6838,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4464,(R Z7736 u28 28),(R u76 Z583 76)⟩,⟨(R Z1362 u28 28),(R (R Z5446 u91 91) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2413,Z6030,Z2413,Z2413⟩,⟨Z3376,Z6939,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R Z4596 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),(R (R Z5603 u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2579,(R Z6538 u28 28),Z2579,Z2579⟩,⟨Z3614,Z7104,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3665,(R Z7170 u116 116),(R u1 Z11 1)⟩,⟨Z773,Z4667,Z773,Z773⟩,⟨Z1758,Z5633,Z1758,Z1758⟩,⟨Z2638,(R (R Z6694 u44 44) u116 116),Z2638,Z2638⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R Z7448 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,Z5015,Z935,Z935⟩,⟨(R u71 Z2016 71),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2858 120),Z6785,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,Z7598,(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R (R Z5267 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,(R Z5816 u107 107),Z2295,Z2295⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6860,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4510 u100 100),(R Z7762 u28 28),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5471 u91 91),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6131 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3446,(R (R Z6997 u28 28) u44 44),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R Z7252 u28 28),(R u65 Z30 65)⟩,⟨Z798,Z4732,Z798,Z798⟩,⟨Z1788,(R (R (R Z5657 u38 38) u100 100) u102 102),Z1788,Z1788⟩,⟨(R u20 Z2675 20),(R Z6729 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R Z298 u102 102),Z3881,Z7496,(R Z298 u102 102)⟩,⟨(R u20 Z989 20),Z5037,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2083,(R (R Z5741 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z6805,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4334 u91 91) u107 107),Z7631,(R u26 Z446 26)⟩,⟨(R u71 Z1175 71),Z5286,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,Z5838,Z2336,Z2336⟩,⟨(R Z3235 u64 64),(R Z6881 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z667,(R (R Z4534 u38 38) u102 102),(R Z7799 u44 44),Z667⟩,⟨Z1588,(R Z5489 u91 91),Z1588,Z1588⟩,⟨(R Z2505 u128 128),(R Z6334 u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3512,(R Z7036 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7300,(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z4959 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R (R Z5679 u100 100) u107 107),Z1837,Z1837⟩,⟨Z2741,Z6750,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z324 71),(R Z4074 u100 100),(R (R Z7529 u28 28) u116 116),(R u71 Z324 71)⟩,⟨Z1072,(R Z5212 u91 91),Z1072,Z1072⟩,⟨Z2141,Z5764,Z2141,Z2141⟩,⟨(R u121 Z2962 121),Z6824,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4427 u38 38) u102 102),(R Z7703 u116 116),(R Z514 u12 12)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨(R u126 Z2384 126),Z5962,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3331,Z6920,Z3331,Z3331⟩⟩,⟨⟨Z695,Z4567,(R Z7829 u44 44),Z695⟩,⟨Z1643,(R Z5590 u100 100),Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z6422,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z7076,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,Z7378,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u26 Z882 26),(R Z4994 u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1923,(R Z5700 u100 100),Z1923,Z1923⟩,⟨Z2836,Z6768,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),Z4102,(R Z7576 u116 116),(R u7 Z340 7)⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨Z2186,(R Z5790 u107 107),Z2186,Z2186⟩,⟨(R u57 Z3034 57),(R Z6842 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4474 u100 100),(R Z7742 u28 28),(R u76 Z587 76)⟩,⟨(R Z1366 u28 28),(R (R Z5450 u91 91) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2429,Z6054,Z2429,Z2429⟩,⟨Z3384,Z6946,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4614 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5608 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u58 58),(R (R Z6554 u28 28) u44 44),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3618,(R Z7130 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7189,(R u1 Z18 1)⟩,⟨(R Z780 u12 12),Z4676,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1762 u100 100),Z5639,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,Z6715,Z2657,Z2657⟩⟩,⟨⟨Z268,Z3863,(R Z7459 u116 116),Z268⟩,⟨(R (R Z967 u84 84) u91 91),Z5020,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2022 71),(R (R Z5726 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2865,Z6790,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z402 1),Z4239,Z7604,(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),Z5272,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,Z5821,Z2313,Z2313⟩,⟨(R u62 Z3191 62),(R Z6865 u44 44),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z632,(R (R Z4516 u38 38) u102 102),(R (R Z7768 u28 28) u116 116),Z632⟩,⟨(R u126 Z1542 126),(R (R Z5475 u91 91) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2482,(R Z6162 u116 116),Z2482,Z2482⟩,⟨Z3456,Z7003,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7267,(R u65 Z34 65)⟩,⟨(R u76 Z802 76),(R Z4928 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5662 u38 38) u100 100) u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u20 Z2682 20),Z6735,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z306 7),Z3885,Z7500,(R u7 Z306 7)⟩,⟨(R (R u20 Z995 20) u28 28),Z5042,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u57 Z2093 57),(R (R Z5746 u38 38) u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2945 57),Z6809,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4340 u91 91),(R (R Z7650 u28 28) u116 116),(R u26 Z460 26)⟩,⟨(R u20 Z1187 20),Z5291,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2345 u125 125),Z5846,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3257,Z6889,Z3257,Z3257⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4539 u38 38) u102 102),(R Z7810 u116 116),(R Z678 u30 30)⟩,⟨(R Z1604 u91 91),(R Z5494 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2512 57),(R Z6362 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z7056,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R Z7316 u44 44),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R Z4964 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5683 u100 100),Z1871,Z1871⟩,⟨Z2758,(R Z6754 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4079 u38 38) u102 102),(R Z7537 u116 116),(R u71 Z328 71)⟩,⟨Z1082,(R Z5216 u91 91),Z1082,Z1082⟩,⟨(R (R Z2159 u44 44) u58 58),Z5770,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6830,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4434 u107 107),(R Z7716 u116 116),(R (R Z545 u91 91) u107 107)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5434 u91 91) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2396 u102 102),(R Z5990 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3351,Z6926,Z3351,Z3351⟩⟩,⟨⟨Z701,Z4576,Z7834,Z701⟩,⟨(R Z1654 u128 128),(R Z5594 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2560,(R Z6442 u116 116),Z2560,Z2560⟩,⟨Z3570,Z7086,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3820,Z7400,(R u20 Z157 20)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4998 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2842,Z6772,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4114,(R Z7584 u44 44),(R u7 Z344 7)⟩,⟨Z1113,(R Z5252 u100 100),Z1113,Z1113⟩,⟨Z2204,(R Z5795 u107 107),Z2204,Z2204⟩,⟨(R (R Z3069 u91 91) u107 107),(R (R Z6846 u28 28) u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4484 u100 100),(R (R Z7746 u28 28) u116 116),(R u76 Z591 76)⟩,⟨(R u93 Z1476 93),(R (R (R Z5456 u38 38) u91 91) u102 102),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2437,Z6070,Z2437,Z2437⟩,⟨Z3390,(R Z6961 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R Z4620 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5613,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6610,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3635,(R Z7143 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,Z7206,(R u65 Z22 65)⟩,⟨Z787,Z4690,Z787,Z787⟩,⟨Z1767,Z5645,Z1767,Z1767⟩,⟨(R Z2662 u116 116),Z6719,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3873,(R Z7472 u116 116),(R Z272 u38 38)⟩,⟨(R u20 Z973 20),(R Z5024 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2048,(R (R Z5731 u38 38) u102 102),Z2048,Z2048⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6795,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4322 u91 91) u100 100),Z7615,(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R Z5277 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2320,Z5826,Z2320,Z2320⟩,⟨(R u126 Z3209 126),Z6869,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4523 u38 38) u102 102),(R Z7780 u116 116),(R u93 Z644 93)⟩,⟨Z1559,(R (R Z5480 u91 91) u107 107),Z1559,Z1559⟩,⟨Z2489,Z6238,Z2489,Z2489⟩,⟨Z3471,Z7019,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R Z7285 u116 116),(R u1 Z38 1)⟩,⟨Z811,Z4935,Z811,Z811⟩,⟨Z1821,(R Z5668 u100 100),Z1821,Z1821⟩,⟨Z2722,Z6740,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z315 7),(R Z3927 u100 100),Z7516,(R u7 Z315 7)⟩,⟨(R Z1049 u29 29),Z5047,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2105,(R Z5754 u107 107),Z2105,Z2105⟩,⟨(R u121 Z2949 121),Z6813,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z473,(R Z4350 u91 91),(R (R Z7683 u44 44) u116 116),Z473⟩,⟨(R Z1206 u56 56),Z5296,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2351 62),Z5855,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6895,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z685,(R (R Z4547 u38 38) u102 102),(R Z7815 u116 116),Z685⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5501 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6382,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3528,Z7062,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,Z7347,(R u65 Z70 65)⟩,⟨Z864,(R Z4982 u107 107),Z864,Z864⟩,⟨Z1897,(R Z5688 u100 100),Z1897,Z1897⟩,⟨(R (R Z2767 u118 118) u125 125),Z6758,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4083,Z7549,(R u71 Z332 71)⟩,⟨Z1095,(R Z5221 u91 91),Z1095,Z1095⟩,⟨Z2164,Z5777,Z2164,Z2164⟩,⟨(R u57 Z3020 57),Z6834,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4445,(R (R Z7728 u44 44) u116 116),(R u76 Z579 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5438 u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2406,Z6003,Z2406,Z2406⟩,⟨Z3359,Z6933,Z3359,Z3359⟩⟩,⟨⟨Z705,Z4588,(R (R Z7849 u44 44) u116 116),Z705⟩,⟨(R Z1658 u128 128),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2570,(R Z6479 u44 44),Z2570,Z2570⟩,⟨Z3579,(R Z7097 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3825,(R Z7413 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z915 u90 90),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5712 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u56 56),Z6776,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4120,(R Z7589 u28 28),(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),(R (R Z5258 u38 38) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2210 u44 44),(R Z5800 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6851,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4492 u100 100),(R Z7751 u28 28),(R u76 Z595 76)⟩,⟨(R u93 Z1485 93),(R (R (R Z5460 u38 38) u91 91) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2449 u107 107),Z6082,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3422,(R Z6969 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),Z4632,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5619 u107 107),Z1706,Z1706⟩,⟨Z2616,(R Z6639 u44 44),Z2616,Z2616⟩,⟨Z3647,(R Z7150 u116 116),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3658,(R Z7163 u44 44),(R u1 Z4 1)⟩,⟨Z758,Z4651,Z758,Z758⟩,⟨(R Z1734 u38 38),Z5627,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2634,(R Z6674 u44 44),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R Z7434 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z924 20),(R (R Z5008 u38 38) u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2010 71),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2855 120),Z6782,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4215,(R Z7594 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),(R (R Z5263 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2284 76),(R Z5810 u107 107),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3120 u128 128),Z6857,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4506 u100 100),(R (R Z7757 u28 28) u116 116),(R Z620 u29 29)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5467 u91 91),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2454,Z6115,Z2454,Z2454⟩,⟨Z3441,(R Z6990 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,Z7240,(R u65 Z27 65)⟩,⟨(R u76 Z795 76),Z4716,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1779,(R (R (R (R Z5654 u38 38) u100 100) u102 102) u107 107),Z1779,Z1779⟩,⟨Z2669,Z6726,Z2669,Z2669⟩⟩,⟨⟨(R Z295 u102 102),Z3878,(R Z7491 u28 28),(R Z295 u102 102)⟩,⟨(R u20 Z982 20),Z5031,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 Z2064 120),(R (R Z5737 u38 38) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2938 57),(R Z6802 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4330 u91 91),(R Z7627 u44 44),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R Z5283 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2330,Z5833,Z2330,Z2330⟩,⟨(R Z3232 u64 64),(R Z6878 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z657,(R (R Z4530 u38 38) u102 102),(R Z7794 u116 116),Z657⟩,⟨(R u93 Z1581 93),(R Z5486 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2501 u128 128),(R Z6311 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3505,Z7026,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,Z7295,(R u1 Z43 1)⟩,⟨Z833,(R Z4956 u91 91),Z833,Z833⟩,⟨Z1830,(R (R Z5674 u100 100) u107 107),Z1830,Z1830⟩,⟨Z2735,(R Z6746 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R Z4063 u91 91),(R Z7524 u28 28),(R u71 Z320 71)⟩,⟨(R u93 Z1058 93),Z5056,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z6818,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4422 u100 100),(R Z7694 u28 28),Z493⟩,⟨(R u120 Z1224 120),Z5302,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2367 62),Z5864,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3324,(R Z6915 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z691,Z4558,Z7824,Z691⟩,⟨Z1637,(R (R (R Z5587 u38 38) u100 100) u102 102),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z6398,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z877 20),Z4990,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1920 u102 102),(R Z5694 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2781 62),Z6764,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4095,(R Z7564 u116 116),(R u7 Z337 7)⟩,⟨(R Z1102 u30 30),Z5241,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2180,Z5785,Z2180,Z2180⟩,⟨(R u57 Z3031 57),(R Z6839 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4467,(R Z7738 u28 28),(R u76 Z584 76)⟩,⟨(R Z1363 u28 28),(R (R Z5447 u91 91) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,Z6038,Z2423,Z2423⟩,⟨Z3378,Z6940,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z4600 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R (R Z5604 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u58 58),(R Z6542 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3615,(R Z7105 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3666,Z7175,(R u1 Z14 1)⟩,⟨Z774,Z4668,Z774,Z774⟩,⟨(R (R Z1759 u100 100) u102 102),Z5634,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2639,(R Z6699 u44 44),Z2639,Z2639⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R (R Z7449 u28 28) u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z5016,Z943,Z943⟩,⟨(R u71 Z2018 71),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2859 120),Z6786,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4232,(R Z7601 u44 44),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),Z5269,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2300,Z5817,Z2300,Z2300⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6861 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4511 u100 100),(R (R Z7763 u28 28) u44 44),(R u93 Z628 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5472 u91 91),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6138,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3451,(R Z6998 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R (R Z7255 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z799,(R Z4922 u91 91),Z799,Z799⟩,⟨Z1791,(R (R (R Z5658 u38 38) u100 100) u102 102),Z1791,Z1791⟩,⟨(R u20 Z2676 20),Z6731,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z302 7),Z3882,(R Z7497 u44 44),(R u7 Z302 7)⟩,⟨(R (R u20 Z991 20) u28 28),Z5038,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u57 Z2086 57),(R (R Z5742 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2942 57),Z6806,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4335 u91 91) u107 107),(R Z7632 u116 116),(R u26 Z450 26)⟩,⟨Z1182,Z5287,Z1182,Z1182⟩,⟨Z2339,Z5839,Z2339,Z2339⟩,⟨Z3254,(R Z6883 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4535 u38 38) u102 102),(R Z7801 u116 116),(R Z675 u30 30)⟩,⟨Z1589,(R Z5490 u91 91),Z1589,Z1589⟩,⟨(R Z2506 u128 128),(R Z6342 u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3515,(R Z7051 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7301,(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z4960 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1839 u44 44),(R Z5680 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2744,Z6751,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z325 71),(R Z4075 u100 100),Z7532,(R u71 Z325 71)⟩,⟨Z1076,(R (R Z5213 u91 91) u107 107),Z1076,Z1076⟩,⟨Z2145,Z5766,Z2145,Z2145⟩,⟨(R u121 Z2963 121),Z6826,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4428 u38 38) u102 102),Z7713,(R Z515 u12 12)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5431 u91 91) u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2386 126),Z5970,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3333,(R Z6922 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z696,Z4568,(R Z7830 u116 116),Z696⟩,⟨Z1644,(R Z5591 u100 100),Z1644,Z1644⟩,⟨(R u121 Z2550 121),Z6423,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,(R Z7078 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R Z7381 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u26 Z884 26),(R Z4995 u100 100),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1977,(R Z5701 u100 100),Z1977,Z1977⟩,⟨Z2838,(R Z6769 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),Z4104,(R Z7578 u28 28),(R u7 Z341 7)⟩,⟨Z1107,(R (R (R Z5247 u38 38) u100 100) u102 102),Z1107,Z1107⟩,⟨Z2187,(R Z5791 u107 107),Z2187,Z2187⟩,⟨(R u121 Z3045 121),(R Z6843 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4478 u100 100) u107 107),(R Z7743 u28 28),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R (R Z5452 u91 91) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2430,(R Z6062 u28 28),Z2430,Z2430⟩,⟨Z3385,(R Z6955 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z4616 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5609,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u58 58),(R (R Z6562 u28 28) u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3619,(R Z7132 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7200 u116 116),(R u65 Z19 65)⟩,⟨Z782,Z4680,Z782,Z782⟩,⟨(R Z1763 u102 102),Z5641,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2658,Z6716,Z2658,Z2658⟩⟩,⟨⟨(R Z269 u38 38),Z3864,(R Z7466 u116 116),(R Z269 u38 38)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5021 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2023 71),(R (R Z5727 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2866,(R Z6791 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z415 65),Z4247,(R Z7610 u116 116),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5273,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2316,Z5822,Z2316,Z2316⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6866,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4518 u38 38) u102 102) u107 107),(R Z7772 u44 44),(R u93 Z635 93)⟩,⟨(R u126 Z1546 126),(R (R Z5476 u91 91) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2484,Z6178,Z2484,Z2484⟩,⟨Z3458,(R Z7007 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7273,Z35⟩,⟨(R u76 Z803 76),Z4931,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5665 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u20 Z2686 20),Z6737,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z308 7),Z3886,(R Z7510 u116 116),(R u7 Z308 7)⟩,⟨(R (R u20 Z996 20) u28 28),Z5043,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2095 57),(R (R Z5748 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4342 u91 91),Z7668,(R Z462 u12 12)⟩,⟨(R u20 Z1193 20),Z5292,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2346 u125 125),Z5848,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6890,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z680,(R (R Z4540 u38 38) u102 102),(R Z7812 u44 44),Z680⟩,⟨Z1606,(R Z5495 u91 91),Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z6370,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,(R Z7058 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7321,(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z4979 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z5685 u100 100),Z1888,Z1888⟩,⟨Z2761,Z6755,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4080 u38 38) u102 102),(R Z7544 u116 116),(R u71 Z329 71)⟩,⟨Z1088,(R Z5217 u91 91),Z1088,Z1088⟩,⟨(R (R Z2160 u44 44) u58 58),Z5772,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6831,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4439,(R Z7723 u44 44),(R u76 Z573 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5435 u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2401,(R Z5991 u28 28),Z2401,Z2401⟩,⟨Z3352,(R Z6928 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z702,Z4583,(R (R Z7838 u44 44) u116 116),Z702⟩,⟨(R Z1655 u128 128),(R Z5596 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2563,Z6446,Z2563,Z2563⟩,⟨Z3572,Z7092,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3821,(R Z7407 u44 44),(R u20 Z160 20)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5000 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z5709 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,Z6773,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),Z4115,Z7585,(R u71 Z361 71)⟩,⟨Z1114,(R Z5253 u100 100),Z1114,Z1114⟩,⟨Z2207,(R Z5796 u107 107),Z2207,Z2207⟩,⟨Z3071,Z6848,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z592 76),(R Z4486 u100 100),(R Z7748 u28 28),(R u76 Z592 76)⟩,⟨(R u93 Z1479 93),(R (R (R Z5457 u38 38) u91 91) u102 102),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2441,Z6074,Z2441,Z2441⟩,⟨Z3412,Z6962,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),Z4623,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2611 u118 118),(R Z6614 u44 44),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3642,Z7145,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R Z7211 u44 44),(R u65 Z23 65)⟩,⟨Z788,Z4696,Z788,Z788⟩,⟨Z1768,Z5648,Z1768,Z1768⟩,⟨(R Z2663 u116 116),Z6720,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z285,Z3874,(R Z7481 u116 116),Z285⟩,⟨(R u20 Z974 20),(R Z5025 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2052 u38 38),(R (R Z5732 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z6796 u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4325 u38 38) u91 91) u102 102),(R Z7616 u116 116),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z5278 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2321,Z5827,Z2321,Z2321⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6871,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z647,(R (R Z4524 u38 38) u102 102),Z7781,Z647⟩,⟨Z1560,(R Z5481 u91 91),Z1560,Z1560⟩,⟨Z2491,(R Z6279 u44 44),Z2491,Z2491⟩,⟨Z3472,(R Z7020 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R (R Z7288 u44 44) u116 116),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4936,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z5670 u100 100),Z1822,Z1822⟩,⟨Z2725,Z6741,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3931 u38 38) u102 102),(R Z7518 u44 44),(R u7 Z316 7)⟩,⟨(R u93 Z1051 93),Z5049,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2115 121),(R Z5755 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2951 121),(R Z6814 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4352 u91 91),(R Z7689 u28 28),(R u76 Z479 76)⟩,⟨(R u120 Z1212 120),Z5297,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2354 62),Z5856,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3317,(R Z6897 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z686,(R (R Z4548 u38 38) u102 102),Z7818,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5502 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2524 57),(R Z6386 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3530,(R Z7064 u44 44),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R Z7354 u28 28),(R u65 Z71 65)⟩,⟨(R u26 (R u20 Z866 20) 26),Z4985,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1908,(R Z5689 u100 100),Z1908,Z1908⟩,⟨(R (R Z2769 u118 118) u125 125),Z6759,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4086 u107 107),(R Z7550 u116 116),(R u71 Z333 71)⟩,⟨(R Z1097 u30 30),(R Z5235 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2171,Z5778,Z2171,Z2171⟩,⟨(R u57 Z3021 57),(R Z6835 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4448,(R Z7732 u116 116),(R u76 Z580 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5441 u91 91),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2407,(R Z6014 u44 44),Z2407,Z2407⟩,⟨Z3372,Z6934,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R Z4592 u107 107),(R (R Z7851 u44 44) u116 116),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5600 u38 38) u102 102),Z1659,Z1659⟩,⟨Z2572,Z6502,Z2572,Z2572⟩,⟨Z3606,Z7098,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z194,Z3830,Z7416,Z194⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5004 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5713 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u56 56),(R Z6777 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4195 u91 91),(R Z7590 u28 28),(R u71 Z365 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2212 u44 44),(R Z5803 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6853,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4494 u100 100),(R (R Z7752 u28 28) u116 116),(R u76 Z596 76)⟩,⟨(R u93 Z1487 93),(R (R (R Z5462 u38 38) u91 91) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2450 u107 107),Z6090,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),Z4636,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5620 u107 107),Z1712,Z1712⟩,⟨Z2619,(R Z6646 u116 116),Z2619,Z2619⟩,⟨Z3651,Z7153,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z7165 u116 116),(R u1 Z5 1)⟩,⟨Z761,Z4654,Z761,Z761⟩,⟨(R Z1735 u38 38),Z5628,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2635,(R Z6682 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R Z7442 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z926 20),(R (R Z5010 u38 38) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2012 71),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2856 120),(R Z6783 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4221,(R (R Z7595 u28 28) u116 116),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R (R Z5264 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2287 76),(R Z5812 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6858,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z621,(R Z4507 u100 100),(R (R Z7759 u28 28) u44 44),Z621⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5468 u91 91),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2458,Z6122,Z2458,Z2458⟩,⟨Z3443,(R Z6993 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R Z7249 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),Z4718,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1782,(R (R (R Z5655 u38 38) u100 100) u102 102),Z1782,Z1782⟩,⟨(R u20 Z2670 20),(R Z6727 u44 44),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z296 u102 102),Z3879,Z7492,(R Z296 u102 102)⟩,⟨(R u20 Z983 20),Z5034,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u120 Z2076 120),(R (R Z5738 u38 38) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2939 57),Z6803,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R Z4331 u91 91),(R (R Z7628 u44 44) u116 116),Z436⟩,⟨(R u71 Z1172 71),(R Z5284 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,Z5834,Z2332,Z2332⟩,⟨(R Z3233 u64 64),(R (R Z6879 u44 44) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z663,(R (R Z4531 u38 38) u102 102),(R Z7796 u116 116),Z663⟩,⟨(R u93 Z1582 93),(R Z5487 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2503 u128 128),Z6318,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3508,(R Z7029 u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7297 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R (R Z4957 u91 91) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R (R Z5676 u100 100) u107 107),Z1831,Z1831⟩,⟨Z2738,Z6748,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z321 71),(R Z4064 u91 91),(R Z7526 u28 28),(R u71 Z321 71)⟩,⟨(R u93 Z1064 93),(R (R Z5210 u91 91) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2131 u107 107),Z5762,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2957 121),Z6821,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z509,(R Z4423 u100 100),(R (R Z7695 u28 28) u116 116),Z509⟩,⟨(R u120 Z1228 120),Z5308,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 Z2377 126),Z5871,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,Z6918,Z3325,Z3325⟩⟩,⟨⟨Z692,Z4559,(R Z7825 u116 116),Z692⟩,⟨Z1638,(R Z5588 u100 100),Z1638,Z1638⟩,⟨(R u121 Z2542 121),(R Z6410 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,Z7074,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,Z7364,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u26 (R u20 Z878 20) 26),(R (R (R Z4991 u38 38) u100 100) u102 102),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1921 u102 102),(R Z5696 u100 100),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2790 62),Z6766,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4099,(R Z7566 u116 116),(R u7 Z338 7)⟩,⟨Z1103,Z5242,Z1103,Z1103⟩,⟨Z2183,Z5788,Z2183,Z2183⟩,⟨(R u57 Z3032 57),(R Z6840 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4470 u38 38) u100 100) u102 102),(R (R Z7739 u28 28) u116 116),(R u76 Z585 76)⟩,⟨(R Z1364 u28 28),(R (R Z5448 u91 91) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2426,Z6042,Z2426,Z2426⟩,⟨Z3380,(R Z6942 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R Z4602 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R (R Z5606 u38 38) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2582 u58 58),(R Z6543 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3616,(R Z7124 u44 44),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,Z7179,(R u1 Z15 1)⟩,⟨Z778,Z4670,Z778,Z778⟩,⟨(R (R Z1760 u100 100) u102 102),Z5636,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2651,Z6713,Z2651,Z2651⟩⟩,⟨⟨Z247,Z3861,(R Z7450 u28 28),Z247⟩,⟨(R (R Z964 u84 84) u91 91),Z5017,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2860 120),Z6788,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4236,Z7602,(R u1 Z396 1)⟩,⟨(R u7 Z1143 7),Z5270,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2304,Z5818,Z2304,Z2304⟩,⟨(R u62 Z3181 62),Z6863,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z629,(R (R Z4514 u38 38) u102 102),(R (R (R Z7764 u28 28) u44 44) u116 116),Z629⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5473 u91 91) u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6150,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3452,(R (R Z6999 u28 28) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R Z7261 u44 44),(R u65 Z32 65)⟩,⟨Z800,(R Z4925 u100 100),Z800,Z800⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5659 u38 38) u100 100) u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2680,Z6732,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z304 7),Z3883,Z7498,(R u7 Z304 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z5040,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u57 Z2089 57),(R (R Z5743 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2943 57),Z6807,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4336 u91 91) u107 107),(R Z7641 u116 116),(R u26 Z457 26)⟩,⟨(R u20 Z1183 20),Z5288,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2342 u125 125),Z5841,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3255,Z6887,Z3255,Z3255⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4536 u38 38) u102 102),(R Z7808 u44 44),(R Z676 u30 30)⟩,⟨(R u93 Z1594 93),(R Z5492 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2507,Z6350,Z2507,Z2507⟩,⟨Z3517,Z7054,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7303 u44 44),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z4961 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1842 u44 44),(R Z5681 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2745,Z6752,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z326 71),(R Z4076 u100 100),(R Z7535 u44 44),(R u71 Z326 71)⟩,⟨Z1077,(R Z5214 u91 91),Z1077,Z1077⟩,⟨Z2154,Z5767,Z2154,Z2154⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6827 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4430,(R Z7714 u44 44),(R Z518 u12 12)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5432 u38 38) u91 91) u102 102),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u126 Z2390 126),Z5974,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3339,Z6924,Z3339,Z3339⟩⟩,⟨⟨Z699,Z4570,Z7831,Z699⟩,⟨Z1646,(R Z5592 u100 100),Z1646,Z1646⟩,⟨(R u121 Z2551 121),Z6431,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,(R Z7080 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,(R Z7390 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R Z4996 u100 100),Z897,Z897⟩,⟨(R u7 Z1981 7),(R Z5703 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2839,Z6770,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),Z4107,Z7579,(R u7 Z342 7)⟩,⟨Z1108,(R Z5248 u100 100),Z1108,Z1108⟩,⟨Z2188,(R Z5792 u107 107),Z2188,Z2188⟩,⟨(R u121 Z3046 121),(R (R Z6844 u28 28) u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4481 u100 100),(R (R Z7744 u28 28) u44 44),(R u76 Z589 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5454 u38 38) u91 91) u102 102),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2431,(R Z6063 u28 28),Z2431,Z2431⟩,⟨Z3386,(R Z6957 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z4618 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5611,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,(R Z6587 u44 44),Z2596,Z2596⟩,⟨Z3620,(R Z7134 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7202,(R u65 Z20 65)⟩,⟨(R Z783 u12 12),Z4685,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5642,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2660 u116 116),Z6717,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3866,Z7469,(R Z270 u38 38)⟩,⟨(R Z969 u91 91),(R Z5022 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2030,(R (R Z5728 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2877,Z6793,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z418 65),Z4248,Z7613,(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5275,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2318,Z5823,Z2318,Z2318⟩,⟨(R u126 Z3205 126),(R Z6867 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u93 Z637 93),(R (R (R Z4519 u38 38) u102 102) u107 107),Z7777,(R u93 Z637 93)⟩,⟨Z1553,(R (R Z5477 u91 91) u107 107),Z1553,Z1553⟩,⟨Z2485,(R Z6194 u28 28),Z2485,Z2485⟩,⟨Z3469,(R Z7014 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7275,(R u1 Z36 1)⟩,⟨Z804,Z4932,Z804,Z804⟩,⟨(R Z1817 u107 107),(R Z5666 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2719,(R Z6738 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),Z3899,(R Z7512 u28 28),(R u7 Z309 7)⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨(R u57 Z2097 57),(R (R Z5749 u38 38) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4343 u91 91),(R Z7671 u116 116),(R u76 Z467 76)⟩,⟨Z1196,Z5293,Z1196,Z1196⟩,⟨(R Z2347 u125 125),Z5849,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6891 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z682,(R (R Z4545 u38 38) u102 102),(R (R Z7813 u44 44) u116 116),Z682⟩,⟨Z1614,(R Z5497 u91 91),Z1614,Z1614⟩,⟨(R u57 Z2516 57),Z6374,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3524,Z7060,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R Z7322 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R (R Z4980 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u38 38),(R Z5686 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,Z6756,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),Z4081,Z7547,(R u71 Z330 71)⟩,⟨Z1089,(R Z5218 u91 91),Z1089,Z1089⟩,⟨(R Z2161 u58 58),Z5774,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3018,Z6832,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z576 76),Z4442,(R Z7725 u116 116),(R u76 Z576 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5436 u91 91),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2402,Z5998,Z2402,Z2402⟩,⟨Z3353,Z6931,Z3353,Z3353⟩⟩,⟨⟨Z703,Z4586,(R (R Z7844 u44 44) u116 116),Z703⟩,⟨(R Z1656 u128 128),(R Z5597 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2566,Z6447,Z2566,Z2566⟩,⟨Z3574,(R Z7093 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3823,(R Z7409 u116 116),(R Z163 u12 12)⟩,⟨(R Z913 u84 84),(R Z5001 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5710 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2846 u56 56),Z6774,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4116,(R Z7586 u116 116),(R u71 Z362 71)⟩,⟨Z1116,(R Z5254 u100 100),Z1116,Z1116⟩,⟨Z2208,(R Z5797 u107 107),Z2208,Z2208⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6849,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4487 u100 100),(R Z7749 u28 28),(R u76 Z593 76)⟩,⟨(R u93 Z1481 93),(R (R (R Z5458 u38 38) u91 91) u102 102),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2443,Z6075,Z2443,Z2443⟩,⟨Z3415,Z6964,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),Z4624,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z5617 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6615 u44 44),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3644,(R Z7148 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,Z7216,(R u65 Z24 65)⟩,⟨(R u76 Z790 76),Z4704,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1770,Z5649,Z1770,Z1770⟩,⟨(R Z2664 u116 116),Z6722,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z287,Z3875,(R Z7483 u44 44),Z287⟩,⟨(R u20 Z976 20),(R Z5027 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5733 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6799,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4326 u38 38) u91 91) u102 102),Z7620,(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R Z5279 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2323,Z5828,Z2323,Z2323⟩,⟨Z3211,(R Z6874 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z652,(R (R Z4526 u38 38) u102 102),(R Z7789 u116 116),Z652⟩,⟨Z1562,(R Z5482 u91 91),Z1562,Z1562⟩,⟨Z2493,Z6294,Z2493,Z2493⟩,⟨Z3475,Z7022,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R Z7290 u116 116),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z4953 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R Z5671 u100 100),Z1824,Z1824⟩,⟨Z2729,Z6743,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z317 7),(R Z3939 u107 107),(R Z7520 u116 116),(R u7 Z317 7)⟩,⟨Z1053,Z5050,Z1053,Z1053⟩,⟨(R u121 Z2117 121),(R Z5757 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),Z6815,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4364 u91 91),(R Z7690 u28 28),(R u76 Z481 76)⟩,⟨(R u120 Z1217 120),Z5298,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2358 62),Z5858,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3319,(R Z6899 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z687,(R (R Z4551 u38 38) u102 102),Z7820,Z687⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5504 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),(R Z6387 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3531,Z7068,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3784,(R Z7355 u28 28),Z88⟩,⟨(R u20 Z868 20),Z4986,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1911,(R Z5691 u100 100),Z1911,Z1911⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6760 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4087 u107 107),(R Z7559 u116 116),Z334⟩,⟨(R Z1098 u30 30),(R (R Z5236 u38 38) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2173,Z5781,Z2173,Z2173⟩,⟨(R u57 Z3022 57),Z6836,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4450,(R Z7733 u28 28),(R u76 Z581 76)⟩,⟨Z1355,(R (R (R (R Z5443 u38 38) u91 91) u100 100) u102 102),Z1355,Z1355⟩,⟨Z2409,(R Z6022 u116 116),Z2409,Z2409⟩,⟨Z3373,(R Z6936 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R Z4594 u107 107),(R Z7852 u116 116),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z5601 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2573,(R Z6526 u116 116),Z2573,Z2573⟩,⟨Z3610,Z7100,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,Z7418,(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R (R Z5005 u38 38) u102 102),Z917,Z917⟩,⟨(R u7 Z1996 7),(R (R Z5715 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2852 120),Z6779,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4208 u100 100),(R Z7591 u28 28),(R u71 Z366 71)⟩,⟨(R Z1127 u118 118),(R (R Z5260 u38 38) u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2213 u44 44),(R Z5805 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3107,(R Z6854 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z597 76),(R Z4496 u100 100),(R Z7753 u28 28),(R u76 Z597 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z5463 u38 38) u91 91) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2451,(R Z6094 u116 116),Z2451,Z2451⟩,⟨Z3425,(R Z6980 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),Z4643,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1714,(R Z5623 u107 107),Z1714,Z1714⟩,⟨Z2620,Z6650,Z2620,Z2620⟩,⟨Z3653,(R Z7154 u44 44),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R (R Z7168 u44 44) u116 116),(R u1 Z7 1)⟩,⟨Z768,Z4666,Z768,Z768⟩,⟨Z1746,Z5632,Z1746,Z1746⟩,⟨Z2637,(R Z6691 u44 44),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R Z7445 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z928,(R (R Z5011 u38 38) u102 102),Z928,Z928⟩,⟨(R u71 Z2013 71),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2857 120),Z6784,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z387,Z4227,(R Z7596 u28 28),Z387⟩,⟨(R u7 Z1137 7),(R (R Z5266 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5813 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6859 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4508 u100 100),(R (R Z7761 u28 28) u116 116),(R Z623 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5469 u91 91),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2463,(R Z6130 u28 28),Z2463,Z2463⟩,⟨Z3445,(R Z6996 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R Z7250 u28 28),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),Z4720,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1787,(R (R (R Z5656 u38 38) u100 100) u102 102),Z1787,Z1787⟩,⟨Z2674,Z6728,Z2674,Z2674⟩⟩,⟨⟨(R Z297 u102 102),Z3880,Z7494,(R Z297 u102 102)⟩,⟨(R u20 Z986 20),Z5036,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5739 u38 38) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z2940 57),(R Z6804 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4332 u91 91),(R Z7630 u116 116),Z440⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,Z5837,Z2334,Z2334⟩,⟨(R Z3234 u64 64),(R Z6880 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z665,(R (R Z4532 u38 38) u102 102),Z7798,Z665⟩,⟨(R u93 Z1583 93),(R Z5488 u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2504 u128 128),Z6330,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3509,(R Z7034 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7299,(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R Z4958 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R (R Z5678 u100 100) u107 107),Z1834,Z1834⟩,⟨Z2740,Z6749,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z322 71),Z4071,(R (R Z7527 u28 28) u44 44),(R u71 Z322 71)⟩,⟨(R u93 Z1067 93),(R (R (R Z5211 u38 38) u91 91) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2136,Z5763,Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6822,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z512,(R (R Z4426 u38 38) u102 102),(R Z7701 u44 44),Z512⟩,⟨(R Z1229 u84 84),Z5309,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2380 126),(R Z5939 u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3326,Z6919,Z3326,Z3326⟩⟩,⟨⟨Z693,Z4560,(R (R Z7828 u44 44) u116 116),Z693⟩,⟨Z1640,(R (R Z5589 u100 100) u107 107),Z1640,Z1640⟩,⟨(R u121 Z2544 121),Z6415,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,Z7075,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,Z7367,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z4993 u100 100) u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1922 u102 102),(R Z5697 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2825,Z6767,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),Z4100,(R Z7568 u28 28),(R u7 Z339 7)⟩,⟨Z1104,Z5243,Z1104,Z1104⟩,⟨Z2185,(R Z5789 u107 107),Z2185,Z2185⟩,⟨(R u57 Z3033 57),(R Z6841 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4472 u38 38) u100 100) u102 102),(R Z7741 u28 28),(R u76 Z586 76)⟩,⟨(R Z1365 u28 28),(R (R Z5449 u91 91) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2427,Z6046,Z2427,Z2427⟩,⟨Z3382,(R Z6944 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4608 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R (R Z5607 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u58 58),(R Z6550 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3617,(R Z7126 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,Z7185,(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z4671,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5638,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2656,Z6714,Z2656,Z2656⟩⟩,⟨⟨Z261,Z3862,(R (R Z7451 u28 28) u116 116),Z261⟩,⟨(R Z966 u84 84),Z5019,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z5725 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2862,(R Z6789 u44 44),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z398 1),Z4237,(R Z7603 u116 116),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5271,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,Z5819,Z2310,Z2310⟩,⟨(R u62 Z3182 62),Z6864,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4515 u38 38) u102 102),(R (R Z7766 u28 28) u116 116),(R u93 Z631 93)⟩,⟨(R u126 Z1541 126),(R (R Z5474 u91 91) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2481,(R Z6155 u44 44),Z2481,Z2481⟩,⟨Z3454,Z7002,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,Z7262,(R u65 Z33 65)⟩,⟨(R u76 Z801 76),(R (R Z4926 u38 38) u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1814 u100 100),(R (R (R Z5661 u38 38) u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2681 20),Z6733,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z305 7),Z3884,(R Z7499 u116 116),(R u7 Z305 7)⟩,⟨(R (R u20 Z994 20) u28 28),Z5041,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u57 Z2091 57),(R (R Z5745 u38 38) u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2944 57),(R Z6808 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4339 u91 91),(R Z7649 u28 28),(R u26 Z459 26)⟩,⟨Z1184,Z5290,Z1184,Z1184⟩,⟨(R Z2344 u125 125),Z5845,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3256,Z6888,Z3256,Z3256⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4537 u38 38) u102 102),Z7809,(R Z677 u30 30)⟩,⟨(R u93 Z1595 93),(R Z5493 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2509 57),Z6354,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7055,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R Z7305 u116 116),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R Z4962 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1843 u44 44),(R Z5682 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2757,Z6753,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4078 u38 38) u102 102),Z7536,(R u71 Z327 71)⟩,⟨Z1079,(R Z5215 u91 91),Z1079,Z1079⟩,⟨(R (R Z2157 u44 44) u58 58),Z5768,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,Z4431,Z7715,Z519⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5433 u91 91),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u126 Z2393 126),Z5975,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3341,Z6925,Z3341,Z3341⟩⟩,⟨⟨Z700,Z4572,(R Z7832 u116 116),Z700⟩,⟨Z1649,(R Z5593 u100 100),Z1649,Z1649⟩,⟨Z2556,(R Z6435 u44 44),Z2556,Z2556⟩,⟨Z3569,(R Z7085 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z7398,Z141⟩,⟨Z909,(R Z4997 u100 100),Z909,Z909⟩,⟨(R u7 Z1984 7),(R Z5707 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2840,Z6771,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z343 7),Z4108,Z7581,(R u7 Z343 7)⟩,⟨Z1110,(R (R Z5249 u100 100) u107 107),Z1110,Z1110⟩,⟨Z2202,(R Z5794 u107 107),Z2202,Z2202⟩,⟨(R u121 Z3055 121),(R Z6845 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4483 u100 100),(R Z7745 u28 28),(R u76 Z590 76)⟩,⟨(R u93 Z1475 93),(R (R (R (R Z5455 u38 38) u91 91) u102 102) u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2435,Z6066,Z2435,Z2435⟩,⟨Z3388,Z6960,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R Z4619 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5612,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6602,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3633,(R (R Z7135 u28 28) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R Z7205 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z785 76),Z4687,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,Z5643,Z1765,Z1765⟩,⟨(R Z2661 u116 116),Z6718,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z271 u38 38),Z3868,Z7471,(R Z271 u38 38)⟩,⟨(R u20 Z971 20),(R Z5023 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2035,(R (R Z5730 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u120 Z2914 120),Z6794,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4319 u91 91),(R Z7614 u44 44),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),Z5276,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2319,Z5824,Z2319,Z2319⟩,⟨(R u126 Z3206 126),Z6868,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4521 u38 38) u102 102),(R Z7778 u44 44),(R u93 Z641 93)⟩,⟨Z1558,(R (R Z5479 u91 91) u107 107),Z1558,Z1558⟩,⟨Z2487,Z6202,Z2487,Z2487⟩,⟨Z3470,Z7017,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7276 u116 116),(R u1 Z37 1)⟩,⟨Z808,Z4933,Z808,Z808⟩,⟨Z1819,(R Z5667 u100 100),Z1819,Z1819⟩,⟨Z2720,Z6739,Z2720,Z2720⟩⟩,⟨⟨(R u7 Z310 7),Z3923,Z7515,(R u7 Z310 7)⟩,⟨(R Z1044 u29 29),Z5046,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2099 57),(R (R Z5752 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6812,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4344 u91 91),(R Z7676 u116 116),(R u76 Z470 76)⟩,⟨(R u20 Z1199 20),Z5294,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2348,Z5852,Z2348,Z2348⟩,⟨(R (R Z3260 u125 125) u128 128),Z6894,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z684,(R (R Z4546 u38 38) u102 102),(R Z7814 u44 44),Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5498 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6378,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,Z7061,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,Z7337,(R u65 Z69 65)⟩,⟨Z859,Z4981,Z859,Z859⟩,⟨(R Z1894 u38 38),(R Z5687 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6757,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4082,(R Z7548 u44 44),(R u71 Z331 71)⟩,⟨Z1092,(R Z5220 u91 91),Z1092,Z1092⟩,⟨(R (R Z2162 u44 44) u58 58),Z5775,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u57 Z3019 57),Z6833,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4443,(R Z7727 u44 44),(R u76 Z578 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5437 u91 91),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2404,Z6002,Z2404,Z2404⟩,⟨Z3355,Z6932,Z3355,Z3355⟩⟩,⟨⟨Z704,Z4587,(R Z7846 u116 116),Z704⟩,⟨(R Z1657 u128 128),(R (R Z5598 u38 38) u102 102),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2567,Z6462,Z2567,Z2567⟩,⟨Z3575,Z7096,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3824,Z7412,(R u76 Z178 76)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5002 u38 38) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5711 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u56 56),(R Z6775 u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4119,(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨(R Z1124 u118 118),(R Z5256 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2209,(R Z5798 u107 107),Z2209,Z2209⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6850,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4490 u100 100),(R (R Z7750 u28 28) u44 44),(R u76 Z594 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z5459 u38 38) u91 91) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2448 u107 107),Z6078,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3417,Z6968,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),Z4628,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5618 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6622 u116 116),Z2613,Z2613⟩,⟨Z3645,Z7149,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R Z7217 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z791 76),Z4706,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1771,Z5652,Z1771,Z1771⟩,⟨Z2665,Z6723,Z2665,Z2665⟩⟩,⟨⟨Z290,Z3876,(R Z7486 u116 116),Z290⟩,⟨(R u20 Z977 20),Z5029,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5734 u38 38) u102 102),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6800,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4327 u38 38) u91 91) u102 102),(R Z7623 u44 44),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5280 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2325,Z5830,Z2325,Z2325⟩,⟨Z3228,Z6875,Z3228,Z3228⟩⟩,⟨⟨Z653,(R (R Z4527 u38 38) u102 102),(R Z7791 u44 44),Z653⟩,⟨(R Z1577 u29 29),(R Z5483 u91 91),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2495,Z6299,Z2495,Z2495⟩,⟨Z3477,Z7024,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3753,Z7293,(R u1 Z41 1)⟩,⟨(R u1 Z825 1),(R (R Z4954 u91 91) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,(R (R Z5672 u100 100) u107 107),Z1825,Z1825⟩,⟨Z2731,(R Z6744 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z318 71),Z3955,Z7521,(R u71 Z318 71)⟩,⟨(R u93 Z1054 93),Z5052,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2119 121),(R Z5759 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),(R Z6816 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,(R Z4366 u91 91),(R Z7692 u28 28),Z484⟩,⟨Z1222,Z5299,Z1222,Z1222⟩,⟨(R u62 Z2360 62),Z5859,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3321,Z6904,Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4554 u107 107),(R Z7821 u116 116),Z689⟩,⟨Z1634,(R Z5505 u91 91),Z1634,Z1634⟩,⟨(R u121 Z2535 121),Z6390,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3533,Z7069,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R (R Z7358 u28 28) u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u26 Z873 26),Z4987,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1914,(R Z5692 u100 100),Z1914,Z1914⟩,⟨(R Z2771 u125 125),Z6761,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4091,(R Z7561 u44 44),(R u7 Z335 7)⟩,⟨(R Z1100 u30 30),(R Z5238 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2175,Z5782,Z2175,Z2175⟩,⟨(R u57 Z3029 57),(R Z6837 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4452,(R Z7734 u28 28),(R u76 Z582 76)⟩,⟨Z1358,(R (R Z5444 u91 91) u100 100),Z1358,Z1358⟩,⟨Z2411,(R Z6023 u116 116),Z2411,Z2411⟩,⟨Z3375,Z6938,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R Z4595 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R Z5602 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R Z6534 u28 28),Z2576,Z2576⟩,⟨Z3613,(R Z7103 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,Z7420,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z919 20),(R (R Z5006 u38 38) u102 102),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1997 7),(R (R Z5716 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2853 120),Z6780,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4211 u38 38) u102 102),(R Z7592 u28 28),(R u71 Z367 71)⟩,⟨(R Z1128 u118 118),(R (R Z5261 u38 38) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2280,(R Z5806 u107 107),Z2280,Z2280⟩,⟨(R (R Z3118 u116 116) u128 128),Z6855,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4500 u100 100),(R Z7754 u28 28),(R u76 Z598 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5465 u91 91),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2452 u107 107),Z6098,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3427,Z6985,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),Z4644,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,Z5625,Z1726,Z1726⟩,⟨Z2623,(R Z6659 u44 44),Z2623,Z2623⟩,⟨Z3654,Z7155,Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37382 ok37382)
