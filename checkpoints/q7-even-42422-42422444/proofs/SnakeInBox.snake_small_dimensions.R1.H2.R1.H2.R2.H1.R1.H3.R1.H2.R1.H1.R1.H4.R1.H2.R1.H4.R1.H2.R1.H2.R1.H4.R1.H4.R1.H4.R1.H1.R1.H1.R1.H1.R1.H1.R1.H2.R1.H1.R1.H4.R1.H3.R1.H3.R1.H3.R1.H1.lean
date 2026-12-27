import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s41730 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 891813892295540772) (lf 90117)) (node (lf 123705863905425) (lf 119852807913483) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602263833815416992) (lf 9150620990736868098106) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332689952801) (lf 1103509465343000646) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112709673787525) (lf 3227973) (lf 7674737344151785357360) (lf 112709673787525)) (node (lf 12550758563) (lf 85772108333084) (lf 12550758563) (lf 12550758563)) (node (lf 598085) (lf 1144024264971419720) (lf 598085) (lf 598085)) (node (lf 66527500755045) (lf 7305676342096147333132) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (node (lf 401425) (lf 1144034162321113178) (lf 401425) (lf 401425)) (node (lf 5436465227) (lf 1144037459110953056) (lf 5436465227) (lf 5436465227)) (node (lf 7449944145) (lf 891813891221798932) (lf 7449944145) (lf 7449944145))) (node (node (lf 1279038238836817932) (lf 1008892084880637963) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844155546) (lf 8043681230626878980140) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120967253) (lf 134702523744288) (lf 8120967253) (lf 8120967253)) (node (lf 2105533) (lf 828759098794573850) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1204359) (lf 3522845) (lf 7453250308979743342630) (lf 1204359)) (node (lf 12013838499) (lf 123151745466379) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 981890277923536960) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7010429357724455305228) (lf 1859683) (lf 1859683))) (node (node (lf 647185) (lf 3490125) (lf 1071965575314260038) (lf 647185)) (node (lf 130304007577771) (lf 918836588766134330) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 1117004865827799116) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1044936278015803404) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83572884127876) (lf 3391869) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550824099) (lf 837755299309240348) (lf 12550824099) (lf 12550824099)) (node (lf 16040714443) (lf 1103472078054785036) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 7305631311597431685142) (lf 1007699) (lf 1007699))) (node (node (lf 8117288054694580748428) (lf 864793387331960843) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823216705567) (lf 1116987273641639980) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610379350219) (lf 1044925281758674980) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304358756543) (lf 8560226083593100328986) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 1071957877524906022) (lf 2483134469)) (node (lf 11544076450) (lf 1035947767908483083) (lf 11544076450) (lf 11544076450)) (node (lf 918844288368394372) (lf 918844280784126024) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616135) (lf 6125012663782550487052) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 3359067) (lf 8781695121958818873412) (lf 1433735)) (node (lf 8707709976289488437388) (lf 1116998270905679936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162635) (lf 1117015860944044116) (lf 59928820162635) (lf 59928820162635)) (node (lf 130857723052202) (lf 8191291194421656813580) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 101715631349909) (lf 85772108652572) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819259543) (lf 1116978477548601372) (lf 12819259543) (lf 12819259543)) (node (lf 123709085556937) (lf 1103472078591655956) (lf 123709085556937) (lf 123709085556937)) (node (lf 1108019663920054450) (lf 891813891356016662) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805829787) (lf 105562176667712) (lf 10805829787) (lf 10805829787)) (node (lf 17114325179) (lf 9150449853951027707962) (lf 17114325179) (lf 17114325179)) (node (lf 15101304989) (lf 1103496269324222506) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 7674638256163890004000) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106507) (lf 3473723) (lf 999900283755282474) (lf 106507)) (node (lf 401445) (lf 136347495727115) (lf 401445) (lf 401445)) (node (lf 1035937878814244998) (lf 1008916274136924232) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608413863) (lf 7453205258689818394636) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3375461) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 10201251924) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849485) (lf 136347495727190) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 6493974571253223391252) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073885339) (lf 123155503644683) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 7084387488397454164012) (lf 1531963) (lf 1531963)) (node (lf 119860928987282) (lf 1103478675795738646) (lf 119860928987282) (lf 119860928987282)) (node (lf 206716307161192) (lf 6125057707475405668378) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 87046201075363972919820304) (lf 981894679258415176) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 1008908577555513402) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 111063023444042) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195149) (lf 8191102056431446442020) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3293463) (lf 1071957877390688292) (lf 286731)) (node (lf 8264866511433774596240) (lf 9060515924) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5033746499) (lf 8043681241621995257920) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 1103509466014089296) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 95118293049477) (lf 3227975) (lf 8560226095687728234544) (lf 95118293049477)) (node (lf 26941055131661) (lf 837764098891923500) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 1117004865827668044) (lf 7047094345) (lf 7047094345)) (node (lf 7047274569) (lf 8560054939110678544396) (lf 7047274569) (lf 7047274569))) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961004) (lf 126454038577252) (lf 105564995961004) (lf 105564995961004)) (node (lf 5302214727) (lf 1117019159478976612) (lf 5302214727) (lf 5302214727)) (node (lf 7315726385) (lf 7674728321559367811092) (lf 7315726385) (lf 7315726385))) (node (node (lf 121506840682651) (lf 837764092583575563) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107373) (lf 9150503889449974857772) (lf 12685107373) (lf 12685107373)) (node (lf 1549291054145634376) (lf 1103509462792863776) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1941725) (lf 891813891624452122) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335435) (lf 3277089) (lf 7305703377987562766374) (lf 1335435)) (node (lf 15235080355) (lf 9328951382) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 8265123235300205346880) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 7674512144379207122956) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 3244369) (lf 999913478834339920) (lf 647199)) (node (lf 103915728511141) (lf 1008908581313708090) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175256455500754599946) (lf 9372062994310682837068) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355080093896) (lf 7674701295563557027852) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 152834129715218) (lf 3506557) (lf 152834129715218) (lf 152834129715218)) (node (lf 169328146415636) (lf 8486367050803601473564) (lf 169328146415636) (lf 169328146415636)) (node (lf 8781650092566125297862) (lf 134702523580428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 8560027923010472411158) (lf 679987) (lf 679987))) (node (node (lf 8117414157133615890572) (lf 102260353220619) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11732696719070832476190) (lf 1008900881242652716) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245066955) (lf 134702523793446) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708850118878) (lf 6493992592248802672672) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 8191246172719034187814) (lf 11074117765)) (node (lf 1368103) (lf 1144034160575987723) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 918844281857867848) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 7010456379322219577356) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695919) (lf 3490139) (lf 8781650087062056714310) (lf 1695919)) (node (lf 4228259887) (lf 109961364029512) (lf 4228259887) (lf 4228259887)) (node (lf 59928820162573) (lf 139646433263700) (lf 59928820162573) (lf 59928820162573)) (node (lf 893029) (lf 8781695091172493295628) (lf 893029) (lf 893029))) (node (node (lf 101165808427158) (lf 102264782405643) (lf 101165808427158) (lf 101165808427158)) (node (lf 16577454231) (lf 85768618557468) (lf 16577454231) (lf 16577454231)) (node (lf 1008921229322191048) (lf 792714906532446228) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 7305766419586253045782) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671579287) (lf 1008911878707740736) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 8043681238323460374586) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701915) (lf 101166881923120) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 7305766425083811184672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155211) (lf 3244351) (lf 882806693846089776) (lf 1155211)) (node (lf 1400875) (lf 1117019159478976523) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 1144024264971305032) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 6493992581253686394892) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 3506533) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 136349643374676) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 1144050653250650198) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538181550126) (lf 8560009907512451268628) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6862900449933387776138) (lf 136349643497592) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11585104751532957909034) (lf 837764095402262572) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6376054855) (lf 1103490770423824406) (lf 6376054855) (lf 6376054855)) (node (lf 9445854497302812360888) (lf 6272640667264605274138) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 106113677910173) (lf 112155958018059) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 102261292974138) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202833862815) (lf 122058139721822) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326221) (lf 828755800930730020) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548899) (lf 3244315) (lf 7674737337554715590692) (lf 548899)) (node (lf 8265006124671490523280) (lf 136348502523988) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13624713411) (lf 918839883811356736) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 5534689831825006821388) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 6346382602072256233604) (lf 3162443) (lf 936853188446388286) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 94568201240620) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107132035271) (lf 1035940071327055948) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032805) (lf 7453277316283856453644) (lf 8121032805) (lf 8121032805))) (node (node (lf 5704491029) (lf 3408249) (lf 5704491029) (lf 5704491029)) (node (lf 105564995944592) (lf 1144050654995529848) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449731143) (lf 134700241739798) (lf 7449731143) (lf 7449731143)) (node (lf 1657385143260282928) (lf 8191291198819703324692) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 121506572230797) (lf 94563771711499) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 1008900880974118956) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 134702523777060) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 1044936278955327514) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3227943) (lf 8781442903887011250214) (lf 1597603)) (node (lf 1351717) (lf 136347495612427) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1008911876358930496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 6272568601973985820684) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187975) (lf 3391829) (lf 1071978769453793374) (lf 1187975)) (node (lf 130304007577741) (lf 1144016570135068730) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 126450683002964) (lf 13758980291) (lf 13758980291)) (node (lf 16040960171) (lf 7674737324360576057356) (lf 16040960171) (lf 16040960171))) (node (node (lf 1252047977422446610) (lf 3408255) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12416606359) (lf 900805693153017884) (lf 12416606359) (lf 12416606359)) (node (lf 6510223437) (lf 1103496267310956556) (lf 6510223437) (lf 6510223437)) (node (lf 2007251) (lf 7674593214670058078230) (lf 2007251) (lf 2007251))) (node (node (lf 4228128799) (lf 102261292744715) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117051) (lf 1116987273641754668) (lf 140200686117051) (lf 140200686117051)) (node (lf 999920078253867210) (lf 1103490771497566246) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1148553160883421374) (lf 828753601639006240) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 8781650069469870669862) (lf 13221798021)) (node (lf 127005338427555) (lf 1035951066443415563) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736550504451858498) (lf 109956934828104) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 131407277777123) (lf 8191048000041778364428) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 2214731789) (lf 3244383) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1035937875659374664) (lf 7449468971) (lf 7449468971)) (node (lf 12249124497688531337228) (lf 119853479051350) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693613) (lf 5903651739295679725588) (lf 7315693613) (lf 7315693613))) (node (node (lf 85231410240267290920763402) (lf 109961364430920) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107986675349635222) (lf 981870487385358364) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008921229322158224) (lf 1103492969312894996) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798679) (lf 8781541974282720559126) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966579351) (lf 1035933476472012864) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 9150485882748046737466) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451415) (lf 1103492971191943216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3482023) (lf 8560226086891635212320) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 3375425) (lf 999900284157935664) (lf 1155085)) (node (lf 10994520702000933650442) (lf 1144050653250650123) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874311) (lf 9150566955237920948296) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 7305658327697637818380) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 10201366614) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 1035947767908565082) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 7674584206371291693076) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043618172539877081226) (lf 837755296490422283) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559979) (lf 864785692227010604) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641372183) (lf 765696607303057434) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 6494019610548032061466) (lf 1040507) (lf 1040507))) (node (node (lf 123708011454623) (lf 112156897542155) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 9150566947541339553850) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008928926708908190) (lf 1103496270666399806) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 8781587017975575740452) (lf 1204357)) (node (lf 6644097059) (lf 139646433132555) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 105559827841088) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564941984) (lf 6124985642184786214924) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7527046286980775231620) (lf 3375437) (lf 909835988728627270) (lf 7527046286980775231620)) (node (lf 11068532859376786243596) (lf 1116987275789402156) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1044949476249747652) (lf 9150566957436944203852) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047258185) (lf 891813890684928012) (lf 7047258185) (lf 7047258185))) (node (node (lf 86321931657349) (lf 3539321) (lf 86321931657349) (lf 86321931657349)) (node (lf 417811) (lf 9150359765465805717532) (lf 417811) (lf 417811)) (node (lf 14966989007) (lf 134705744666728) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 6272586621870053474326) (lf 974947) (lf 974947))) (node (node (lf 121506840682637) (lf 1035922479140667403) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244511) (lf 1144008871808499756) (lf 35738356244511) (lf 35738356244511)) (node (lf 12765696389844702937114) (lf 1103492970386636836) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902398014) (lf 8560172040397571784730) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 172037) (lf 3162411) (lf 909828290939273254) (lf 172037)) (node (lf 303109) (lf 1008926169741606923) (lf 303109) (lf 303109)) (node (lf 112713432342723) (lf 1144019866924908608) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134550210374361710628) (lf 8191029985643268849676) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1302667) (lf 3178841) (lf 8560181070686570725444) (lf 1302667)) (node (lf 8707709976289488486564) (lf 105563317518400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 1117012562409111636) (lf 14698504387) (lf 14698504387)) (node (lf 16040681643) (lf 7674755338759085572108) (lf 16040681643) (lf 16040681643))) (node (node (lf 711652314142883974) (lf 3539327) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416508055) (lf 918820092602056732) (lf 12416508055) (lf 12416508055)) (node (lf 101553310987325458780586000) (lf 1071933685383413772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 7305703369191469744150) (lf 2023603) (lf 2023603))) (node (node (lf 6375596059) (lf 900825487650652224) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117039) (lf 864793388674187322) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305051) (lf 1103509463195516966) (lf 15101305051) (lf 15101305051)) (node (lf 17249018081) (lf 828755800662294560) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1630343) (lf 3522869) (lf 8560081977201117233194) (lf 1630343)) (node (lf 3288653861) (lf 1144037459715145824) (lf 3288653861) (lf 3288653861)) (node (lf 127007083520195) (lf 1035937872303784008) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 6125039685380314759180) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 401425) (lf 3408225) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 1008918476918358092) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 1035951066443415638) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 7674539170375017906196) (lf 15906480301) (lf 15906480301))) (node (node (lf 102815008792731) (lf 10201653334) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 1116978477548732444) (lf 16711688377) (lf 16711688377)) (node (lf 6107603027) (lf 1044916485665652756) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 6272613645666841002010) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528777233) (lf 1144019867529101376) (lf 53328528777233) (lf 53328528777233)) (node (lf 175926222913568) (lf 918836585276473402) (lf 175926222913568) (lf 175926222913568)) (node (lf 105785658228184424664186958) (lf 1103512762401538096) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227913) (lf 828753601907441700) (lf 3227913) (lf 3227913)))) (node (node (node (lf 80999653353768227677749252) (lf 3506497) (lf 7674701315354766327856) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 918820096091717660) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 9150593976835685220424) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 8560036924712169029644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 1008926173499752538) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132620) (lf 9371981937213971415130) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712428351662) (lf 7674593213570546450452) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 15944730714125) (lf 85767544340491) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 9150449846254446313516) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510272585) (lf 1103472079396962336) (lf 6510272585) (lf 6510272585)) (node (lf 25502367852) (lf 7453250302382673575962) (lf 25502367852) (lf 25502367852))) (node (node (lf 106113677893777) (lf 1144026463994478603) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545776) (lf 9150593969139103825978) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1144036915530023070) (lf 1103509465208782916) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195157) (lf 7453277329477995986980) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 936849888569327652) (lf 155653)) (node (lf 123708011454617) (lf 123154362794068) (lf 123708011454617) (lf 123708011454617)) (node (lf 1597507) (lf 9372062984415078187066) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 1103512763877933126) (lf 6510223393) (lf 6510223393))) (node (node (lf 95118293082253) (lf 3342661) (lf 8191246178216592326704) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1035913686403563548) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028805) (lf 9150620998433449492552) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 7453250294686092181516) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 123155503677536) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 9150621011627589025888) (lf 5436465223) (lf 5436465223)) (node (lf 7449944113) (lf 936849887495585812) (lf 7449944113) (lf 7449944113))) (node (node (lf 1279039888305586188) (lf 1035913683047514123) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 846779546229620890) (lf 900814490185564204) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120868937) (lf 101165808181280) (lf 8120868937) (lf 8120868937)) (node (lf 2007277) (lf 7453277323980437848090) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1335431) (lf 3178785) (lf 828759099599880230) (lf 1335431)) (node (lf 15235063971) (lf 123154631229526) (lf 15235063971) (lf 15235063971)) (node (lf 42336097181763) (lf 1008911876090413120) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 7231790286609372577804) (lf 6913040483) (lf 6913040483))) (node (node (lf 253963) (lf 3539277) (lf 999910180299456586) (lf 253963)) (node (lf 103915460059301) (lf 102264782618682) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033081294923) (lf 1144026463994675276) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355080093896) (lf 1071957875780075532) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 85771907383428) (lf 3416479) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824083) (lf 9150422815860589019164) (lf 12550824083) (lf 12550824083)) (node (lf 14966972615) (lf 1103473177566429196) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 6125057705276382412822) (lf 1007667) (lf 1007667))) (node (node (lf 8117414157133615939732) (lf 918836583665713163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732417495893935505438) (lf 8265123224305089069100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610379350171) (lf 1103512761596231716) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204310388959) (lf 8781587012478017601562) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 7305793449980110340134) (lf 4630618117)) (node (lf 11074289796) (lf 1117012562409111563) (lf 11074289796) (lf 11074289796)) (node (lf 109964384813188) (lf 918844280918343752) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029942616103) (lf 6272586616372495335436) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 3391835) (lf 8191291226307494019142) (lf 1695879)) (node (lf 1433647) (lf 1144019868669952064) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 1144037459110920276) (lf 44535388921869) (lf 44535388921869)) (node (lf 129757540335786) (lf 8781587004781436207116) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 828750302635278484) (lf 94568201642028) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12013854871) (lf 1144000075715477532) (lf 12013854871) (lf 12013854871)) (node (lf 114912724066449) (lf 1103473178103300116) (lf 114912724066449) (lf 114912724066449)) (node (lf 2040053) (lf 936849887629803542) (lf 2040053) (lf 2040053))) (node (node (lf 10805829783) (lf 105558888153099) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866543) (lf 7527172404258653405242) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832738461) (lf 1103503965905731626) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 891813892027105312) (lf 3195139) (lf 3195139)))) (node (node (node (lf 221195) (lf 3506491) (lf 8560172049193664806954) (lf 221195)) (node (lf 860197) (lf 136348770959460) (lf 860197) (lf 860197)) (node (lf 1035941177416278150) (lf 109957874368584) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 7674566187574735667212) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 3391845) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 123155503644756) (lf 12819226795) (lf 12819226795)) (node (lf 130305886871693) (lf 139646433263702) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735119) (lf 7010483405318030360596) (lf 8523735119) (lf 8523735119))) (node (node (lf 120407194820755) (lf 10201653348) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576115739) (lf 7527109346167288709164) (lf 34638576115739) (lf 34638576115739)) (node (lf 5704818709) (lf 134702523662358) (lf 5704818709) (lf 5704818709)) (node (lf 136905775456441) (lf 6493992588950267789338) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10625756967207516225552) (lf 1008916276754251848) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389089) (lf 102261292957754) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862875) (lf 134704134553680) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3326231) (lf 7674701308757696561188) (lf 548875)) (node (lf 8265006124671624773784) (lf 6711574539) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5570617411) (lf 8265042170506912530496) (lf 5570617411) (lf 5570617411)) (node (lf 141302345490641) (lf 1103512764549021776) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479093893) (lf 3260743) (lf 8560289146082511536176) (lf 112710479093893)) (node (lf 24741897609229) (lf 864785696656195628) (lf 24741897609229) (lf 24741897609229)) (node (lf 860233) (lf 1144026463994544204) (lf 860233) (lf 860233)) (node (lf 860263) (lf 8781415867995595816972) (lf 860263) (lf 860263))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 136349643374692) (lf 97318457409680) (lf 97318457409680)) (node (lf 6375989323) (lf 1144040757645852772) (lf 6375989323) (lf 6375989323)) (node (lf 7047094321) (lf 7674737328758622568468) (lf 7047094321) (lf 7047094321))) (node (node (lf 86322065875085) (lf 864785690750451723) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 9371864818334892130348) (lf 12685107357) (lf 12685107357)) (node (lf 1549304248285167688) (lf 1103473179177041956) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1941693) (lf 909828290133966874) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1597579) (lf 3326241) (lf 7453277330577507614758) (lf 1597579)) (node (lf 12013887651) (lf 126450683002891) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 981890278594658368) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331))) (node (node (lf 647215) (lf 3260753) (lf 1044949475108126800) (lf 647215)) (node (lf 97318390243469) (lf 102264782749754) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 119852807929940) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644907208) (lf 8191210129628363997196) (lf 16644907208) (lf 16644907208))) (node (node (lf 1252047977422446610) (lf 3539325) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 20669825044) (lf 9150449837458353291292) (lf 20669825044) (lf 20669825044)) (node (lf 1712209) (lf 1103489670241091596) (lf 1712209) (lf 1712209)) (node (lf 13651140118577370775602) (lf 6494001593950499291158) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1302559) (lf 981886979388424203) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 9150593961442522431532) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 101166210834470) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708850118846) (lf 7305649331493499338784) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 8191291208715307974694) (lf 13221601413)) (node (lf 6912598055) (lf 123154362826848) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 8486421118188385828936) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 7305604284502109274124) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7600842271574581133446) (lf 3539291) (lf 8560289163674697580624) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 981894680130830408) (lf 7449485359) (lf 7449485359)) (node (lf 12249124497688531386436) (lf 1117019159478976596) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893005) (lf 5903633724897170210836) (lf 893005) (lf 893005))) (node (node (lf 101165808427156) (lf 102264783069242) (lf 101165808427156) (lf 101165808427156)) (node (lf 855785096216887446) (lf 1035913683047989276) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8265082710607389065360) (lf 134702523645972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 7305793441184017317910) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095707) (lf 1008911876090232843) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 8265042167208377647162) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701911) (lf 1103486374122078256) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326211) (lf 8781505950983259668512) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1269899) (lf 3277119) (lf 891813893100847152) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1117019160754192486) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528773) (lf 8265123239698251857992) (lf 4899528773) (lf 4899528773)) (node (lf 135805726941351) (lf 8560027917512914272268) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 3539301) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 139648178307156) (lf 16040583343) (lf 16040583343)) (node (lf 121510062301325) (lf 1008926170010091610) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 8781370836397368541204) (lf 17114718439) (lf 17114718439))) (node (node (lf 8043492070650799079562) (lf 139648178380926) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104751532957909018) (lf 9150422824656682041388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6376054807) (lf 1103496267982045206) (lf 6376054807) (lf 6376054807)) (node (lf 1153058410315284664) (lf 828753601236353050) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123705863954589) (lf 112159514869836) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 1035930175722405946) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612367) (lf 134705745166440) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162383) (lf 7010528450110397169700) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 9518817198302440800260) (lf 3277083) (lf 8560181053094384680996) (lf 9518817198302440800260)) (node (lf 1335331) (lf 136347495596043) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8486421113790339317824) (lf 14161584323) (lf 14161584323)) (node (lf 141302345375905) (lf 5682263784414951669772) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7526974222789667537028) (lf 3195211) (lf 999903583229689918) (lf 7526974222789667537028)) (node (lf 11068532859376786292772) (lf 1008900884732313644) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 128107132035269) (lf 1117004865827684428) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258185) (lf 7674638245168773726220) (lf 7047258185) (lf 7047258185))) (node (node (lf 5704425477) (lf 3424633) (lf 5704425477) (lf 5704425477)) (node (lf 1466419) (lf 7084324429206577840156) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 134701181263908) (lf 7449862223) (lf 7449862223)) (node (lf 1657385142991847472) (lf 8560226080294565445652) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 88521223348365) (lf 981879282806915083) (lf 88521223348365) (lf 88521223348365)) (node (lf 864795044787617948) (lf 94564711563308) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 52232909840411) (lf 1103486373316771876) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 1071957876719599642) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 855785095410728998) (lf 7158066364012550996100)) (node (lf 303139) (lf 136348770959446) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9150593972437638709312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 7010438364923710062604) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1302673) (lf 3424597) (lf 8560172060188781084734) (lf 1302673)) (node (lf 103915460010125) (lf 900825488791502912) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698520779) (lf 136347495612500) (lf 14698520779) (lf 14698520779)) (node (lf 15906463915) (lf 8191246158425383026700) (lf 15906463915) (lf 15906463915))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 12819308711) (lf 8043681221830785957916) (lf 12819308711) (lf 12819308711)) (node (lf 5436448785) (lf 1103503963892465676) (lf 5436448785) (lf 5436448785)) (node (lf 2007219) (lf 8191102048734865047574) (lf 2007219) (lf 2007219))) (node (node (lf 6375612447) (lf 1035930175722176523) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 1144008871808630828) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867162) (lf 1103492970520854566) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249067257) (lf 7305658338692754096160) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 882795696851353733) (lf 3424565) (lf 8781695105466144456742) (lf 882795696851353733)) (node (lf 15503515811) (lf 1117015861950873696) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504854519879) (lf 981894675970031688) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 128108608643271) (lf 8559982881516640485388) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288473613) (lf 3277151) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1117002668952191048) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 1035947767908483158) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 6051225691885624573972) (lf 7315497005) (lf 7315497005))) (node (node (lf 85232590831888008332066826) (lf 10201653332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974287171734) (lf 9150566931048665137180) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1008921229187940496) (lf 1103496267847827476) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114800375) (lf 8191291199919214952470) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966841503) (lf 1035933474257109003) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 9371846811632964010042) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825364451407) (lf 1103496269726875696) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 8781587015776552484896) (lf 3383707) (lf 3383707)))) (node (node (node (lf 24740957888517) (lf 3408193) (lf 1044936280431722544) (lf 24740957888517)) (node (lf 102816082665643) (lf 774704908015599644) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436416071) (lf 9371927884122838220872) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 7453232280287582666764) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 126454038577238) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132676) (lf 1117012562409193562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 8560027921910960783380) (lf 17114718383) (lf 17114718383))) (node (node (lf 1286173) (lf 837755301926486044) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 8043645201829859950636) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510272597) (lf 134702523695130) (lf 6510272597) (lf 6510272597)) (node (lf 1007707) (lf 828755800259641370) (lf 1007707) (lf 1007707))) (node (node (lf 88521223381137) (lf 112159514984524) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197695665) (lf 9371927876426256826426) (lf 141300197695665) (lf 141300197695665)) (node (lf 1144037465621479582) (lf 1103509464806129726) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293455) (lf 7010555471708161441828) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 8560289139485441769508) (lf 1335429)) (node (lf 3422904355) (lf 119855827861590) (lf 3422904355) (lf 3422904355)) (node (lf 15235342531) (lf 1035933474257272896) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005126304) (lf 6272559594774731063308) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 139275) (lf 3391821) (lf 936857586492899398) (lf 139275)) (node (lf 97318390292645) (lf 1144008873553674284) (lf 97318390292645) (lf 97318390292645)) (node (lf 127556839325892) (lf 1008918473428697164) (lf 127556839325892) (lf 127556839325892)) (node (lf 8121032777) (lf 909828289194442764) (lf 8121032777) (lf 8121032777))) (node (node (lf 702645114753925252) (lf 3187075) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1532083) (lf 9371720694350722990108) (lf 1532083) (lf 1532083)) (node (lf 16040730831) (lf 1103463281961631756) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 7010456384819777716246) (lf 974931) (lf 974931))) (node (node (lf 103914386137229) (lf 1116987273641295883) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956091) (lf 1008900880974135340) (lf 69823350956091) (lf 69823350956091)) (node (lf 12765696388194831515674) (lf 1103496268921569316) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544365527102) (lf 7674755346455666966554) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 303109) (lf 3195179) (lf 936849888703545382) (lf 303109)) (node (lf 827429) (lf 1008926172627337306) (lf 827429) (lf 827429)) (node (lf 112713432342661) (lf 9150620994035402981440) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134568224772871192612) (lf 8781325796003048243212) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1433739) (lf 3227993) (lf 8560199085085080240196) (lf 1433739)) (node (lf 8707655931444491223180) (lf 981890282084319296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8043708269824413548682) (lf 1144034160575987796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15235375275) (lf 8191264172823892541452) (lf 15235375275) (lf 15235375275))) (node (node (lf 88520954929301) (lf 126452897726475) (lf 88520954929301) (lf 88520954929301)) (node (lf 16577405095) (lf 85767679016988) (lf 16577405095) (lf 16577405095)) (node (lf 114912858317001) (lf 1103464382010146836) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 8191147084731138834454) (lf 1859795) (lf 1859795))) (node (node (lf 4228112407) (lf 918839882200645643) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 8043645209526441345082) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853197) (lf 1103512761730449446) (lf 14832853197) (lf 14832853197)) (node (lf 17249018049) (lf 7305676353091263610912) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 598033) (lf 3359035) (lf 891813892698193962) (lf 598033)) (node (lf 319525) (lf 1144037459110920203) (lf 319525) (lf 319525)) (node (lf 127007486189767) (lf 1117002666804412488) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 6272613637970259607564) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 663569) (lf 3490145) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 112160387399756) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 1117015860944044118) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 6051252713483388846100) (lf 1957999) (lf 1957999))) (node (node (lf 120407194837147) (lf 10201686102) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 1144000075715608604) (lf 16711622809) (lf 16711622809)) (node (lf 6107619411) (lf 1103512760522489876) (lf 6107619411) (lf 6107619411)) (node (lf 2089207) (lf 7010483408616565243930) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293661) (lf 1144019866924613643) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421881) (lf 9150503897146556252218) (lf 106115691421881) (lf 106115691421881)) (node (lf 105784551419033653416149022) (lf 134703329247300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 7305658340891777351716) (lf 3260681) (lf 3260681)))) (node (node (node (lf 81000833945388945089052676) (lf 3522881) (lf 8560145030894435418160) (lf 81000833945388945089052676)) (node (lf 12550774955) (lf 85772108202012) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 9371954905720602493000) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 8781397853597086302220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (node (lf 401453) (lf 119856968794202) (lf 401453) (lf 401453)) (node (lf 8707854107422429315212) (lf 9372063002007264231514) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 7674611227969055965204) (lf 7449976937) (lf 7449976937))) (node (node (lf 18143888187405) (lf 85767678558219) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 9371810775139363586092) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967255) (lf 1103473178908606496) (lf 8120967255) (lf 8120967255)) (node (lf 2105589) (lf 7674611231267590848538) (lf 2105589) (lf 2105589))) (node (node (lf 123705863938193) (lf 9060401236) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545760) (lf 1035930175722520634) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843297) (lf 1103512763743715396) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 7674638258362913259556) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 999900283352629284) (lf 548869)) (node (lf 123708011454609) (lf 123151745449995) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 900825484228100160) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 1103496271471706186) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112710479126669) (lf 3162439) (lf 8560181059691454447664) (lf 112710479126669)) (node (lf 1417261) (lf 1116978479696379932) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 9372062992111659581512) (lf 7047094345) (lf 7047094345)) (node (lf 7047274597) (lf 7674611223571009454092) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161207443) (lf 3506545) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 1117015863091724384) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376005711) (lf 9371981940512506298464) (lf 6376005711) (lf 6376005711)) (node (lf 7449747505) (lf 1044936278552674324) (lf 7449747505) (lf 7449747505))) (node (node (lf 88521223397525) (lf 1116978477548142603) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 8486403088396713525292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967241) (lf 1103486373048336416) (lf 8120967241) (lf 8120967241)) (node (lf 2007261) (lf 7674638252865355120666) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597575) (lf 3211553) (lf 7010555472807673069606) (lf 1597575)) (node (lf 11476983971) (lf 9060515926) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128323) (lf 105559827857472) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024035) (lf 7305577262904345001996) (lf 6913024035) (lf 6913024035))) (node (node (lf 385035) (lf 3178833) (lf 1044946176573243466) (lf 385035)) (node (lf 95119232770189) (lf 102264782635066) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 9150621000632472748108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644907238) (lf 7305766414088694906892) (lf 16644907238) (lf 16644907238))) (node (node (lf 85772108734596) (lf 3441021) (lf 85772108734596) (lf 85772108734596)) (node (lf 20669939748) (lf 8043645193033766928412) (lf 20669939748) (lf 20669939748)) (node (lf 16040714439) (lf 1103475376589717516) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 6493992586751244533782) (lf 811091) (lf 811091))) (node (node (lf 8117414157133615939724) (lf 102260219002891) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96114251527134608856825886) (lf 981879283478380588) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 121510733439131) (lf 1103478676869480486) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204310388927) (lf 8781650062872800903194) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 7674728331454972461094) (lf 4630683653)) (node (lf 94569074278532) (lf 1117012563684425818) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163408068740) (lf 8043699260418551283784) (lf 112163408068740) (lf 112163408068740)) (node (lf 57731273252903) (lf 6493947545257412608012) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433759) (lf 3440987) (lf 8560226107782356140102) (lf 1433759)) (node (lf 3288719403) (lf 918844285347528776) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 126450683117652) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857051963562) (lf 8560289126291302236172) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 87971199107220) (lf 94568200896523) (lf 87971199107220) (lf 87971199107220)) (node (lf 12819161239) (lf 981870486714236956) (lf 12819161239) (lf 12819161239)) (node (lf 123709085556881) (lf 1103475377126588436) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 999900282413105174) (lf 2023543) (lf 2023543))) (node (node (lf 12819112095) (lf 981890277923356683) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 900822185693216826) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 1103509463463952426) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 909828290536620064) (lf 3227907) (lf 3227907)))) (node (node (node (lf 352267) (lf 3522875) (lf 7674755355251759988778) (lf 352267)) (node (lf 860209) (lf 139647037456484) (lf 860209) (lf 860209)) (node (lf 1035941177349128326) (lf 1035937872303800392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 6125057699778824273932) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 3424613) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 10201366612) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 1117019159478976598) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 7305631310497920057364) (lf 8523735087) (lf 8523735087))) (node (node (lf 120409073901723) (lf 10201686116) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 837764094328520748) (lf 34638576050203) (lf 34638576050203)) (node (lf 1531270608053633044) (lf 1103486372377247766) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303956185273) (lf 7305649328194964455450) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10625756967207516209168) (lf 1008916274136809483) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691323553) (lf 1116994970223018042) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 114361558327376) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260685) (lf 8781397866791225835556) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3162395) (lf 7305793448880598712356) (lf 286739)) (node (lf 8265006124671624773776) (lf 9328951380) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6644359235) (lf 900825485301841984) (lf 6644359235) (lf 6644359235)) (node (lf 123710025113761) (lf 1103509466953613406) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835717) (lf 3293511) (lf 891817192172601406) (lf 112711552835717)) (node (lf 26941055082509) (lf 900814493675225132) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 1008918473160179788) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032807) (lf 828759097855049740) (lf 8121032807) (lf 8121032807))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 139648178307172) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731147) (lf 1144050653250650212) (lf 7449731147) (lf 7449731147)) (node (lf 1657385143260479568) (lf 8191246162823429537812) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 103914386186389) (lf 918828887084204043) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559213) (lf 94563772039212) (lf 12953559213) (lf 12953559213)) (node (lf 1549304248956272712) (lf 1103478676735262756) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1810621) (lf 936849887898239002) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1335443) (lf 3162407) (lf 7674638259462424887334) (lf 1335443)) (node (lf 15235113123) (lf 126453166162006) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 8486484164185122619456) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 8559955859918876213260) (lf 1859779) (lf 1859779))) (node (node (lf 9961593105864873607178) (lf 3342673) (lf 1071971072872398928) (lf 9961593105864873607178)) (node (lf 130304007577765) (lf 1035930179077980218) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 123151745466452) (lf 13893214411) (lf 13893214411)) (node (lf 16040960227) (lf 7305793435686459179020) (lf 16040960227) (lf 16040960227))) (node (node (lf 152837887811602) (lf 3359103) (lf 152837887811602) (lf 152837887811602)) (node (lf 12819308723) (lf 7527172387765978988572) (lf 12819308723) (lf 12819308723)) (node (lf 5436465229) (lf 1103490769752735756) (lf 5436465229) (lf 5436465229)) (node (lf 2023669) (lf 828753600967917590) (lf 2023669) (lf 2023669))) (node (node (lf 2214846491) (lf 1008908580172857402) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 9371954890327439704108) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 1103486373450989606) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708849987774) (lf 8560027928508030550048) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 11074183301) (lf 3522861) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 1324114368627269666) (lf 123152013983755) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12027664488512367419458) (lf 9150503904843137646664) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 108203214782563847118798918) (lf 7453178237092054122508) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3162463) (lf 8781695136252470034526) (lf 1187857)) (node (lf 3154468903) (lf 1008916277895102536) (lf 3154468903) (lf 3154468903)) (node (lf 12249124497688531386380) (lf 1144040757645852756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 892973) (lf 7305586274501646270484) (lf 892973) (lf 892973))) (node (node (lf 1269787) (lf 105563317919808) (lf 1269787) (lf 1269787)) (node (lf 1107989974287270054) (lf 1116978477548617756) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 941365585509941392) (lf 1103486372243030036) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 7674737329858134196246) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966579355) (lf 105562176782400) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 900822186766958650) (lf 1581121) (lf 1581121)) (node (lf 53332690001951) (lf 1103489672657010736) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1400971) (lf 3309887) (lf 909828291610361904) (lf 1400971)) (node (lf 10994466657705893576714) (lf 1144040757645852683) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 4899528773) (lf 981894676641169480) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 6272640659568023879692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 3359079) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 119856968712278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 8486511200076538052698) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 6125057704176870785044) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618172539944263818) (lf 139648178307083) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11585104751532957843482) (lf 9371783753541599313964) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7986667591) (lf 1103503964563554326) (lf 7986667591) (lf 7986667591)) (node (lf 1121531563521933496) (lf 7305658335394219212826) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 106113677910169) (lf 981896874993221643) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171361) (lf 1116994970223034426) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202699612319) (lf 127555697860712) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211535) (lf 7453250307880231714852) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3326235) (lf 8781541981979301953572) (lf 1106053)) (node (lf 2885984291) (lf 136348770959444) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 981890277923520576) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564942032) (lf 5903624713299868942348) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046280383705464964) (lf 3244363) (lf 891820490707484740) (lf 7527046280383705464964)) (node (lf 11068532859376786292748) (lf 94568201355308) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1044949476249747652) (lf 1144026463994560588) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 860261) (lf 8191147079233580695564) (lf 860261) (lf 860261))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 483379) (lf 8043555121041219354652) (lf 483379) (lf 483379)) (node (lf 14027448523) (lf 134701583917098) (lf 14027448523) (lf 14027448523)) (node (lf 1657384043480219696) (lf 8781587009179482718228) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 103914654638229) (lf 1008900880973791243) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 1035922479140995116) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002698) (lf 1103489671851704356) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529118) (lf 7674701303260138422298) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3309863) (lf 882806693175001126) (lf 1089541)) (node (lf 368677) (lf 139647037456470) (lf 368677) (lf 368677)) (node (lf 97926681115941660810297348) (lf 1035933474257403968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134568226422340206660) (lf 7305586270103599759372) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1433745) (lf 3490133) (lf 7674737355146901635140) (lf 1433745)) (node (lf 130303739076749) (lf 918839887301017664) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 119853479051348) (lf 13893198019) (lf 13893198019)) (node (lf 16040878283) (lf 8560181039900245147660) (lf 16040878283) (lf 16040878283))) (node (node (lf 10671562903) (lf 3473791) (lf 10671562903) (lf 10671562903)) (node (lf 12819308695) (lf 900805694092541980) (lf 12819308695) (lf 12819308695)) (node (lf 6510223433) (lf 1103509461450686476) (lf 6510223433) (lf 6510223433)) (node (lf 2023651) (lf 828759098526138390) (lf 2023651) (lf 2023651))) (node (node (lf 2080595991) (lf 1116994970222805003) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 9150620983040286703660) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253801626) (lf 1103496269055787046) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249067233) (lf 7674593220167616217120) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1237127) (lf 3473717) (lf 7453277332776530870314) (lf 1237127)) (node (lf 15503581351) (lf 1117015860944044043) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504854511682) (lf 1008916274136907848) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608643239) (lf 8781343810401557757964) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5435957261) (lf 3318163) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1144024266716463176) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301387) (lf 1117012562409111638) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941709) (lf 6125012668180596998164) (lf 1941709) (lf 1941709))) (node (node (lf 85232590957989897410068490) (lf 10201235467) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989973884518550) (lf 1008892085149630492) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1728595) (lf 1103503964429336596) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 6051252716781923729434) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 1116998269764829248) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 918836584202731578) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825364418639) (lf 1103503966308384816) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 8560289137286418513952) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42333143932933) (lf 3440961) (lf 1071957878195994672) (lf 42333143932933)) (node (lf 11745468587) (lf 837755302798901276) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 1008916274405441608) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 7674593209172499939340) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812111379) (lf 3162479) (lf 1812111379) (lf 1812111379)) (node (lf 401455) (lf 136349643374678) (lf 401455) (lf 401455)) (node (lf 8117504253868195217548) (lf 1144034160576069722) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452495) (lf 6494001592850987663380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143888236565) (lf 864776894657298443) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 864785693166534700) (lf 105015911276715) (lf 105015911276715)) (node (lf 5839167561) (lf 909811795379175450) (lf 5839167561) (lf 5839167561)) (node (lf 1007675) (lf 7010528444612839030810) (lf 1007675) (lf 1007675))) (node (node (lf 106113677893785) (lf 1035940071326973963) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197630113) (lf 1008908577824047162) (lf 141300197630113) (lf 141300197630113)) (node (lf 9371954918371161129118) (lf 1103490773510832196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326223) (lf 7231916400593078714404) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 8781695104366632828964) (lf 1597573)) (node (lf 11208532131) (lf 119852807929867) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1116998268757901376) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564843680) (lf 6493920523659648335884) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 253969) (lf 3440973) (lf 999907981276201030) (lf 253969)) (node (lf 103915728511147) (lf 864793393237590074) (lf 103915728511147) (lf 103915728511147)) (node (lf 127557309112518) (lf 9150593979034708475980) (lf 127557309112518) (lf 127557309112518)) (node (lf 991337) (lf 936849886958714892) (lf 991337) (lf 991337))) (node (node (lf 702645114753925252) (lf 3219847) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466531) (lf 7379535384781250838556) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 666609718919331852) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7305604289999667413014) (lf 974899) (lf 974899))) (node (node (lf 121506572181645) (lf 1144008871808172043) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823350956079) (lf 94564711579692) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584825607806998102042) (lf 1103503965503078436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358887647) (lf 8191264180520473935898) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 565253) (lf 3244331) (lf 999900283486847014) (lf 565253)) (node (lf 6778363941) (lf 119853479051275) (lf 6778363941) (lf 6778363941)) (node (lf 112163609419970) (lf 9371981922920320254016) (lf 112163609419970) (lf 112163609419970)) (node (lf 13134568226422339960868) (lf 5903651734897633214476) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 1695883) (lf 3277145) (lf 8560226106682844512324) (lf 1695883)) (node (lf 8707709976289488486540) (lf 1008911879848591424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 123152013983828) (lf 1679437) (lf 1679437)) (node (lf 130857723248842) (lf 8560199054298754662412) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 101715094462613) (lf 85772108619804) (lf 101715094462613) (lf 101715094462613)) (node (lf 16577405079) (lf 1008892084881096732) (lf 16577405079) (lf 16577405079)) (node (lf 123709085573325) (lf 693635714730115092) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 8560081966206000955414) (lf 1859763) (lf 1859763))) (node (node (lf 6375596055) (lf 105562176651328) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 864793389747929146) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1103478677137915946) (lf 14832853149) (lf 14832853149)) (node (lf 17248821441) (lf 828759099197227040) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 145140366835716) (lf 3391803) (lf 909828291207708714) (lf 145140366835716)) (node (lf 401447) (lf 126450683117579) (lf 401447) (lf 401447)) (node (lf 927851487757353094) (lf 1144024264971288648) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805324288199) (lf 828750301761896460) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 1117004867975446604) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871749) (lf 1144037459110920278) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735143) (lf 6125039689778361270292) (lf 8523735143) (lf 8523735143))) (node (node (lf 102814874558611) (lf 119856969080922) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184537) (lf 9150620974244193681436) (lf 136902151184537) (lf 136902151184537)) (node (lf 14698569923) (lf 1103472078725873686) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 7305631313796454940698) (lf 2023655) (lf 2023655))) (node (node (lf 10625612834976808796176) (lf 109960223178824) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691421873) (lf 102260353433658) (lf 106115691421873) (lf 106115691421873)) (node (lf 105785658228184424664121374) (lf 107764488560708) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326217) (lf 7453232293481722200100) (lf 3326217) (lf 3326217)))) (node (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 7305793455477668479024) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 85772108218396) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436416069) (lf 1035937872303915080) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 828755799320117260) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3408241) (lf 12013707411) (lf 12013707411)) (node (lf 4362477613) (lf 1035947771264024666) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 1035951066443448416) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 828759098391920660) (lf 7449976913) (lf 7449976913))) (node (node (lf 1279039888305635348) (lf 85771235803164) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844221098) (lf 7527172396562072010796) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120885321) (lf 1103478676466827296) (lf 8120885321) (lf 8120885321)) (node (lf 2105581) (lf 8191120065332397817882) (lf 2105581) (lf 2105581))) (node (node (lf 123708011454621) (lf 5772050443) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 1116994970223149114) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6510338129) (lf 1103496271203270726) (lf 6510338129) (lf 6510338129)) (node (lf 3277077) (lf 8191147092427720228900) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155659) (lf 3277079) (lf 1044936279626416164) (lf 155659)) (node (lf 7084274890716363292816) (lf 123154631229524) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5033730115) (lf 900825484362317888) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1103509465611436106) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552868493) (lf 3211591) (lf 8781541988576371720240) (lf 112711552868493)) (node (lf 26941055131685) (lf 1144000077460652060) (lf 26941055131685) (lf 26941055131685)) (node (lf 663625) (lf 112156897607756) (lf 663625) (lf 663625)) (node (lf 8121032807) (lf 8191120057635816423436) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013756563) (lf 3539313) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 1144037460855996512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449747535) (lf 9372063005305799114848) (lf 7449747535) (lf 7449747535)) (node (lf 7315726417) (lf 7305793440084505690132) (lf 7315726417) (lf 7315726417))) (node (node (lf 88521223397517) (lf 1144000075715018763) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559227) (lf 918828888695078956) (lf 12953559227) (lf 12953559227)) (node (lf 12691900407449786155080) (lf 1103503965234642976) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2007229) (lf 8191147086930162090010) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1204363) (lf 3244321) (lf 7231916401692590342182) (lf 1204363)) (node (lf 12013854883) (lf 6711590923) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1035933474257289280) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 7453151215494289850380) (lf 1892579) (lf 1892579))) (node (node (lf 385055) (lf 3211601) (lf 1071967774337515594) (lf 385055)) (node (lf 130303739125901) (lf 981886983549435962) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175202411205714526218) (lf 9371981929517390020684) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15638249672) (lf 7453340366678639755276) (lf 15638249672) (lf 15638249672))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 20669939732) (lf 864776897073512476) (lf 20669939732) (lf 20669939732)) (node (lf 16040845519) (lf 1103478675124649996) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 7674584207470803320854) (lf 811059) (lf 811059))) (node (node (lf 8117414155484147122316) (lf 102263910203450) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732696719620923834398) (lf 9150566939844758159404) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 121510733373595) (lf 792724802137096230) (lf 121510733373595) (lf 121510733373595)) (node (lf 140203773386943) (lf 6125057710773940551712) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10000375941) (lf 3440941) (lf 7674737338654227218470) (lf 10000375941)) (node (lf 11544076420) (lf 1144034161180262490) (lf 11544076420) (lf 11544076420)) (node (lf 112163609419908) (lf 8265060189303468556360) (lf 112163609419908) (lf 112163609419908)) (node (lf 56631493189671) (lf 828747003226963980) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695903) (lf 3473755) (lf 8560289158177139441734) (lf 1695903)) (node (lf 3288719399) (lf 109961364013128) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 136347495727188) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 8781650055176219508748) (lf 1941613) (lf 1941613))) (node (node (lf 101165338640532) (lf 102264783036474) (lf 101165338640532) (lf 101165338640532)) (node (lf 16577454247) (lf 1008892084881113116) (lf 16577454247) (lf 16577454247)) (node (lf 123709085524113) (lf 1103478675661520916) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 1071957876451164182) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966595743) (lf 981890281211904064) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 900822185827434554) (lf 17114325167) (lf 17114325167)) (node (lf 53332690034775) (lf 134702523875376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260675) (lf 999900283084193824) (lf 3260675) (lf 3260675)))) (node (node (node (lf 614411) (lf 3162431) (lf 855785096081817648) (lf 614411)) (node (lf 1333122667527847972) (lf 139646433263627) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1646665) (lf 1117002666804428872) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 6272631652368769122316) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 3457381) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 126454038577236) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 1144040757645852758) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291535) (lf 7674566191972782178324) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 120409073868947) (lf 126454038847590) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 8043618180232095678508) (lf 32439015923739) (lf 32439015923739)) (node (lf 5839151175) (lf 1103489670912180246) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315284712) (lf 7453223280784909303834) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521357631641) (lf 112155823800331) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744817) (lf 1008908577555529786) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202833862863) (lf 134705074077790) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293453) (lf 6494019616045590200356) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548883) (lf 3195163) (lf 7674728330355460833316) (lf 548883)) (node (lf 8265006124671624741008) (lf 126450682986507) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13356277955) (lf 8265060184905422045248) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490593) (lf 1103512766159634536) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 112711552966797) (lf 3342663) (lf 909831590682116158) (lf 112711552966797)) (node (lf 59926403915789) (lf 94568201224236) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 112156897624140) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 7305703363693911605260) (lf 7047274569) (lf 7047274569))) (node (node (lf 5704425491) (lf 3375481) (lf 5704425491) (lf 5704425491)) (node (lf 105564995960976) (lf 1117019161626607718) (lf 105564995960976) (lf 105564995960976)) (node (lf 6375989319) (lf 9372063008604333998182) (lf 6375989319) (lf 6375989319)) (node (lf 1657385143260479536) (lf 7674755343157132083220) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 103914386186381) (lf 94563637493771) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 981879282807242796) (lf 12953559197) (lf 12953559197)) (node (lf 1549304248956256328) (lf 792723702625468452) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 1153055660864929980) (lf 999900282681540634) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 1597587) (lf 3211559) (lf 8560081975002093977638) (lf 1597587)) (node (lf 8338730055520019054755) (lf 136348502523990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128261) (lf 9150566950839874437184) (lf 46734412128261) (lf 46734412128261)) (node (lf 1859747) (lf 8781316788803793485836) (lf 1859747) (lf 1859747))) (node (node (lf 1187979) (lf 3375445) (lf 1044957171689521246) (lf 1187979)) (node (lf 103915728511117) (lf 1116994972370796602) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410282221763) (lf 6711590996) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040960203) (lf 7453376395475658784780) (lf 16040960203) (lf 16040960203))) (node (node (lf 152837887868951) (lf 3383707) (lf 152837887868951) (lf 152837887868951)) (node (lf 12416606375) (lf 900805693018800156) (lf 12416606375) (lf 12416606375)) (node (lf 5436448841) (lf 909804098797781004) (lf 5436448841) (lf 5436448841)) (node (lf 2007267) (lf 7305658333195195957270) (lf 2007267) (lf 2007267))) (node (node (lf 2214846487) (lf 102263641899066) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 1035922479141126188) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410684874907) (lf 1103489671985922086) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061708313116862) (lf 6494001599448057430048) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 8560289140584953397286) (lf 13221666949)) (node (lf 11745419427) (lf 1035951068658057312) (lf 11745419427) (lf 11745419427)) (node (lf 12027736546106405347394) (lf 9371864833728054919240) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 108203214782563847118798886) (lf 7674539165976971395084) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 139277) (lf 3211615) (lf 139277) (lf 139277)) (node (lf 4228243499) (lf 109961364144200) (lf 4228243499) (lf 4228243499)) (node (lf 12249124496039062568972) (lf 1144050653250650196) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 7674521155976508391444) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738724379) (lf 105563317338123) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974287270038) (lf 8265123215508996046876) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008921229322190992) (lf 1103490770289606676) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800663) (lf 8191246163922941165590) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819095703) (lf 105559827677195) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 8486403096093294919738) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701855) (lf 1103490772168654896) (lf 69825498701855) (lf 69825498701855)) (node (lf 3449251) (lf 7674737335355692335136) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1663115) (lf 3350935) (lf 936849889374634032) (lf 1663115)) (node (lf 10994520702001000833034) (lf 1144050653854679160) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436416071) (lf 8486484168583169130568) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 828753600296828940) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 936845490254913676) (lf 3408231) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1450033) (lf 123155503644758) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 9150593986731289870426) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 6493992585651732906004) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618171440365453450) (lf 774704900767711243) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104749883086422042) (lf 864785692092792876) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5839052823) (lf 1103509462121775126) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410180968632) (lf 7453232287984164061210) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 123705863954585) (lf 1008918473160097803) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557105825) (lf 981886980059775034) (lf 106115557105825) (lf 106115557105825)) (node (lf 1144037465621479630) (lf 134706147819630) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244303) (lf 8560054952304818077732) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 8560226089090658467876) (lf 1138821)) (node (lf 2886000675) (lf 139647037456468) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1008911876090396736) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 6051198665889813790732) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7527046286980976582794) (lf 3342667) (lf 936856486981271620) (lf 7527046286980976582794)) (node (lf 11068532857727317475340) (lf 1035922482496585772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114362699792580) (lf 981896875664425036) (lf 114362699792580) (lf 114362699792580)) (node (lf 8121032805) (lf 8560081960708442816524) (lf 8121032805) (lf 8121032805))) (node (node (lf 86321931657363) (lf 3473785) (lf 86321931657363) (lf 86321931657363)) (node (lf 417827) (lf 774704904525938716) (lf 417827) (lf 417827)) (node (lf 14027448519) (lf 16443179131) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 5903651740395191353366) (lf 1007735) (lf 1007735))) (node (node (lf 103914654638221) (lf 94564711235595) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244527) (lf 1116987273641623596) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696389844703002650) (lf 1103490771363348516) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529086) (lf 7674728324857902694426) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 106501) (lf 3408169) (lf 891813892429758502) (lf 106501)) (node (lf 6778363941) (lf 139646433148939) (lf 6778363941) (lf 6778363941)) (node (lf 97926681115943860034904068) (lf 1116998268758032448) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134568226422340206628) (lf 7453160222693544607756) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1695889) (lf 3539285) (lf 8191246189211708604484) (lf 1695889)) (node (lf 6936768500368374268044) (lf 105563317502016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 1035947767908483156) (lf 14698537163) (lf 14698537163)) (node (lf 16040878251) (lf 8781541968785162420236) (lf 16040878251) (lf 16040878251))) (node (node (lf 10671546515) (lf 3506559) (lf 10671546515) (lf 10671546515)) (node (lf 16577454265) (lf 8486403079600620503068) (lf 16577454265) (lf 16577454265)) (node (lf 5436416017) (lf 1103512759985618956) (lf 5436416017) (lf 5436416017)) (node (lf 2023635) (lf 7231916392896497319958) (lf 2023635) (lf 2023635))) (node (node (lf 4228112411) (lf 1144016568389681163) (lf 4228112411) (lf 4228112411)) (node (lf 17114341567) (lf 9372062976718496792620) (lf 17114341567) (lf 17114341567)) (node (lf 990912328639266970) (lf 1103503965637296166) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249067201) (lf 8560036935707285307424) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1368199) (lf 3506485) (lf 7674638261661448142890) (lf 1368199)) (node (lf 1035923583015338118) (lf 1117015862219309152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113812943986883) (lf 109957874352200) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726957799) (lf 6051252709085342334988) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 270353) (lf 3342687) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 112160387268684) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323595) (lf 123152013983830) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941677) (lf 7305604288900155785236) (lf 1941677) (lf 1941677))) (node (node (lf 87421711769747) (lf 10201686100) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 9150593952646429409308) (lf 12953526425) (lf 12953526425)) (node (lf 5839167571) (lf 1103509461987557396) (lf 5839167571) (lf 5839167571)) (node (lf 2040055) (lf 6125039693076896153626) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 1116998268757737483) (lf 35736342749213) (lf 35736342749213)) (node (lf 1441187619047604256) (lf 8265060181606887161914) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825364418591) (lf 1103509463866605616) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 6494001601647080685604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42334217805837) (lf 3473729) (lf 7305766433879904206896) (lf 42334217805837)) (node (lf 102815948431523) (lf 864776900563173404) (lf 102815948431523) (lf 102815948431523)) (node (lf 598087) (lf 8486511190180933402696) (lf 598087) (lf 598087)) (node (lf 9076843046387410583718) (lf 8191102043237306908684) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (node (lf 4362477615) (lf 139648178307158) (lf 4362477615) (lf 4362477615)) (node (lf 8707800064226900869260) (lf 9150621008329054142554) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 828753600833699860) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236557) (lf 918820090991050763) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 8486367059599694495788) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120885333) (lf 1103509462390210586) (lf 8120885333) (lf 8120885333)) (node (lf 1007725) (lf 7305676349792728727578) (lf 1007725) (lf 1007725))) (node (node (lf 123705863938201) (lf 1117004865827602443) (lf 123705863938201) (lf 123705863938201)) (node (lf 7121298999747529801888) (lf 8486511182484352008250) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1144037465621381278) (lf 1103496271069052996) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178773) (lf 7305703376888051138596) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 828755801064947750) (lf 1138823)) (node (lf 11476967587) (lf 123154362794070) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1144019866924777536) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214430625952) (lf 828743704692031500) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 385041) (lf 3457357) (lf 1044943977549987910) (lf 385041)) (node (lf 97318390292621) (lf 900822190256619578) (lf 97318390292621) (lf 97318390292621)) (node (lf 127557309112516) (lf 1035940071327170636) (lf 127557309112516) (lf 127557309112516)) (node (lf 860233) (lf 999900281742016524) (lf 860233) (lf 860233))) (node (node (lf 85772108734610) (lf 3375485) (lf 85772108734610) (lf 85772108734610)) (node (lf 1466515) (lf 8043618171436002656284) (lf 1466515) (lf 1466515)) (node (lf 14966972619) (lf 1103469879031496716) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 7010483406417541988374) (lf 1007715) (lf 1007715))) (node (node (lf 6936696433977169445004) (lf 864793392096739386) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823350956063) (lf 1035922479141011500) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350227) (lf 1103509463061299236) (lf 122610379350227) (lf 122610379350227)) (node (lf 141304358887615) (lf 8191291202118238208026) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1044936279760633894) (lf 1409392645)) (node (lf 94569074278532) (lf 119856096378970) (lf 94569074278532) (lf 94569074278532)) (node (lf 918844288368394372) (lf 9372062987713613070400) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 6051225687487578062860) (lf 1892455) (lf 1892455))) (node (node (lf 1302663) (lf 3342681) (lf 8560289157077627813956) (lf 1302663)) (node (lf 8707709974640019669132) (lf 105563317633088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 1035951066443415636) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857723248810) (lf 8781559983183671934988) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 101715631349911) (lf 85772107743243) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819259559) (lf 85768618541084) (lf 12819259559) (lf 12819259559)) (node (lf 123709085573321) (lf 720657312494387220) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 8781442895090918227990) (lf 1728691) (lf 1728691))) (node (node (lf 6375858207) (lf 105558753935371) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 8486367067296275890234) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 909820591472197674) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758855778496) (lf 7305703374689027883040) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1138699) (lf 3440955) (lf 936849888971980842) (lf 1138699)) (node (lf 860199) (lf 136348502524004) (lf 860199) (lf 860199)) (node (lf 8486430125394151096454) (lf 981894675970048072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 7305631306099873546252) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436088337) (lf 3539297) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 1144026465739718732) (lf 16040468655) (lf 16040468655)) (node (lf 112713566560397) (lf 126450683117654) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 6272613642368306118676) (lf 7449927759) (lf 7449927759))) (node (node (lf 120407060603027) (lf 123155503964256) (lf 120407060603027) (lf 120407060603027)) (node (lf 136352328261784) (lf 9372062967922403770396) (lf 136352328261784) (lf 136352328261784)) (node (lf 14698569875) (lf 1103473178237517846) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7674566195271317061658) (lf 2039929) (lf 2039929))) (node (node (lf 10625756950164884652048) (lf 981894675969933323) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691421857) (lf 981886979388637242) (lf 106115691421857) (lf 106115691421857)) (node (lf 105785658228184424395685918) (lf 134703463465030) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178765) (lf 7674593222366639472676) (lf 3178765) (lf 3178765)))) (node (node (node (lf 95117487743109) (lf 3195205) (lf 7674728336952530599984) (lf 95117487743109)) (node (lf 12550791339) (lf 1008892088639291420) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 1117002666804543560) (lf 7047028805) (lf 7047028805)) (node (lf 7047274597) (lf 7010528436916257636364) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161191059) (lf 3441009) (lf 14161191059) (lf 14161191059)) (node (lf 532529) (lf 1117012564556841050) (lf 532529) (lf 532529)) (node (lf 1695823) (lf 1117015860944076896) (lf 1695823) (lf 1695823)) (node (lf 7449976881) (lf 7674638249566820237332) (lf 7449976881) (lf 7449976881))) (node (node (lf 1279039888305635340) (lf 981870486713761803) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844221082) (lf 900814489111822380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510256201) (lf 792721503602212896) (lf 6510256201) (lf 6510256201)) (node (lf 2105565) (lf 8781415875692177211418) (lf 2105565) (lf 2105565))) (node (node (lf 106113677861009) (lf 9328836692) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933327044768) (lf 1144016568390025274) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6510338081) (lf 1103503967784779846) (lf 6510338081) (lf 6510338081)) (node (lf 3326229) (lf 8560081973902582349860) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p41730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf62940c13f06a949fe02b84910cc2118a93ec4bd0a9949ee90581e2a4f303b43f75277897a153a449c8871113247444947ef80da0b6406547eb815a1fac3f7891b121a1f54444927580ba0014226527381ca49c602b82db019549be23e8538a4db477c0f1526b836e018c8f25269816e499e064830aa4cb149c2fc5263806e01f2930c0b7061d497e3ec883ca4bb1404204925b88e6113a3fac7f50159496607c8122a4af02cc062830aa4ab0d8c87852538fb222a2435c0ad0fe223dc43583a2a4a302b43f888f710d60ea2927c7eb015949361b283a8a49718045105249807a120c02e5247879a0c3a922c8f710d546be05691af03c5490e062830ea4830a14183523f81ee06d4032836502a2488c91ec8051021210646a8840a477015409c81cf069948e602a81d1027122064868880a46f087c15e488f90de223a91ac04924670a94918c21f047d1fb63f680aca45f0fc41af522d81ca0c1a915c33307f948a60a0835ea44f033c03c805d244b1f643f1522381ee04a2135c36504d548862ad85c70b2d487e2e38d00a43b072c90dc2dd0795481e0629206a4330194135521781f606a290ac2f907b1484e07483f123fd48461cd83d0a41f24c442ec92310b9483606b81af03ba04a4905c805104d482647b883ea40f02cc18751f981ca47e2902c0e9061d480e456886f0fd1117602c8517081e1172900c04d024147fe16d830ea3a701a407282ab23a547f6101861ea3f7244c43a51f985560c2a8fbc76123eb1de44888923124147ce3a38760a3e324c4461c923118547be248854ca3db0bfc1e84913922a244a3f9c7f3015922c649188b0a30b0c54193485ba30a216a8f5c1fd07f91e663a785cb0f3147a618a8324a3cf1a04876492d925e24b48c947f98ff224743eb51e581ee47028f1c51b0195477629385f490670c548ee46e78fe220cc05686e7049946d6136883b815a46d441d4839923620e28f0c2170c960932418c90d1061477e41387d9921a1f628e0c0ad238204c28eec32522fa0daa8edc92f10b5476619291910ec11f8648e87e0a1e31cac3bc90f11211475e3e98798a3ab436447048358e5620d447051d3809202428e8c91d10751f3644780ad0f9a1fd28e7c7ef01594736056844f0fde472e4868888a39310242b88454a38f01bc8e2c5150195470e8e080aca37f46fc0564805921a20128e0c805121a1fba8dfc7f1228a04a2400c91b1001469605691a50fa946f647b8812a37708ec66b51ab910a208a416d1ab105946e60da8128a36f246c416480f923a203a442c91b110946d648e87eca3670f941e551b19046077a8d7d1a5104505b6035816c900f201c47b8832a35b20048d5c91b0fa946a641291a7923a1fe241ac92f12111f263e48834848f20d405687c90fe50906120801b048d05c6035810102e1469648d87eaa347015c173821d04ad240638787d18fa224028d0c059081e11828cfc01d006208fa8cec7970fa724b43e9891f923e1de28cdc06b02e143763a390dca333148c30a5197818e0f2a8bed17d10b5089e11382290e81459e1c785c322cd465604284fca3271d1c8bf5171a2e2216a8c8c91110a3248c42847cf92261f3c43a83d0a31f0bbc1e8518d83a60f2c8c5c0c90bed46063bc8605230224828c4c7570e861eec1ac876aa30f44cc01951858fa621c28c1c2ff21f5460649188d8a2ff1dc43cc517d925e213a89ac32710a71de489a8852a2f715ec5ce490b92161caa459c91511652306460892f102d45e63a987aaa2ef232446e8862a2eb24bc4605173918245c6497890ea2df07f430f516d903645ae48a8852a2d3170c04281fb0349459e0fc8085034945961c7878ea2c70b8c14151618daa23ee2dd84b309e5154e3b887950e1a24b449788fa8a93152405b8552a2bf1ecc3b4515d803200bc21f515b8a464482880c4172201456633f869119491dbe3dc876ea2af0e241c15155816602dc2f85153a25e1db28a8c52303a217c2433c91b10cd453e3db914d871a1e3a8a5c05908b9452600280030a0611bc2b7844d228f04ac445914591ee201a8a1c45f2283194c32e8740a27f1d6c2f7513d817a030c019513b8d9244e631e91378ef2239489ac915124944ce11082230e8144c602c851d08b944be3a985eea25b050408d512b80b21d9c3aa8464a253149c065512781fe1582892c5bf09f1448e28c9121838e17c288fc7550ed944760178122919b246c466511b827603e408e51198b7e13f2108c0b1017e0832105c2110166082a88bc6d90f1d44563a187530ed5444e30691118a321542887c30f221b0314106510b81d20c32884c0e9220f0fc418751058a72221448d88a4a2070b7c37c510180de147425d46138c2618443c750ff8c16181c3c750fd80de104487e45f38a2e0164246840f08bd17be2f980c70bdd43f62698515097543ee3bc83d11242248c43950f98b860e443c750f78b861e3a87ac59521e71de446090f1925e247a877c225050543b63b086371222238e49188e2a1d70a4c874c7791092240c49350e781161e043bf877d0a8a07ec27e804f035143963b985d30b3a14343ca50e381fe04240d150e18a7e151c06550df8e8e1dc433b867b0cfa1b6c86ec7610f2e436e48790d9925e24b286bc10902d5435636682fd0e29434e3b985c70ab61652868c6cb0995433e17e86cd0525) (q (ReplayFast.packedGroup 6 0xf3c435537781a61314021807ca6eb17040d45373807a11b42279371a50a01729b7c477090241f29b6cebf0c963aba9b5c1c9020205a29b4c6d909f518762d590d68c2f18743bf8616a6cf01e498781dea6cb06ec094536381f607040c28168a6c3035402184c700f94d7e0b4816d021216c29aec04702414d6e0e2820ea6b303b418552b18c5e4ac29abc5910be14d5628c85f68cd300bc07e80ff08ca198e33186690e81490e921820688370cc419e8419883610643a047f180ca0b3c1b287f0a6a70b741f0934a87eb06649a983ef87ea0fbc3c75353832e184c18783110192023c2a753518a2e117a963c2b1258d4d3e2ac8594a69b070c09c534b81da0c3a9a4c48f08bd4d1e28288dca68b01540e780caa527013494988f8a6870fac3c75341806e11f4263933f80ba4cf6912807aa6771b5436153398de21ea28d8c80123614cde1e5838b26454cd616f8306a6670b7c185529980aa4a62998c0ed0a994cbe1f2932d85ba4812995c2d1239d4ca6074854ca64f183410653258a0e23720a8c365059e203441c8151001a09c20a8c365036e05421a9c2af06a54c8e18d8382a6430f8416e830ea63f0ebc065531d85ba074c948512983a644a298dc6f92633189c36153178c0614e298ac40508994c4e36b82bea623077c03d930f8fc22092986c41508854c062939300a617148c232512985d644a2984c52308c54c1e0e79142a60b103c981c52322954c063d392dea5ff20340a952fd805a048292dc7d90ff6201492d805ca5f70c541b452f9898e01ea97bceaf0c8a3af297ac03104854bce28b914aa5e3180c0ef52ef891e452a976c65908c91f1e09591450f8d4bae28b854a86a7038c1a952e9900a46e2973c2b505661e3a275c0e7033a13ac04952e5881e452a905c5ff0ad6077c905812aa5c715c409852e191ba46c296fc2eb0df14b762b18114a5b705cc091523d825648f40a952d9881e119296bc023047d4b5631f8464a5a70d840a852d1a2660912967c525259b103c22f52cb880a113a964c51708c94b1e2768094a58b1b5c15c42bb8a4a032a15bc2bb0f160ada961c6c911e54b06175879f07954afe20792bd891e110a95dc6d50f1d4ae689b863aa5470f349065293805a048a941c801237149be07384e9012949ae2078442a4c71b5c15e525b822a15d4095524f8ef2489e43d83d2882b10542098740a3af012415a84f1012947260dc88dca22b1ecc88a47d38fa61e528a9c8a11249450e07c813886a715440d0854c86970d2c39c8352a23b007488e512b8ee2475a373c2d50dcd443e02c9142a1bb1424941426b80ca09aa868c0db24dd24be169926a9257142c8e4492980c2489a493c77121b9248e3a1912a92431d0c8a9491d81d2443a48dc1af2545245602c9292921b06bc095490b8a06496a481c06124c520ce3ba883291f3013411f459d8ee616722ccc7730b3116563b9859482a3018c0a8407d80c201f2136c06504d9054e031815282ab018c0aa407980c201e2253c067094d129603384a480f7018403d48f78a624342138c06504e112a603384a88f2b1dc43ca43698eea0da22cdc7730b35165e3b9859686df1dd41b7436d8eea0db21b5c77506d51e5e3b887968f371dc43cd426f80ca09ba47ac915121523c648a88f091cb245447248f39246248244dc9231135211649188449033248c40c47c5921a1f1245dc90d11751fee48687fa91bb246c92747c192361f02448c91b11e921f648d889090f721f443d486590fa219242cc87d10b1213643e884c904321f441048db91ba236a464c8dd119122d646e88b491432374450481f91ba207a476c90311e5227e481889e91cf240c473472b925e1caa46bc92f11d921be43788d6917f21bc45f48ad90de22b2441c86f1105235646a88f891a723dc46948bd91ee22f2414c8f710511f0e48e87c290ff247443f477992561de2492c9290ef1248649087789213249c3bc47cb924a1de2395c9090e55004e3e580128f8f1f1c00947c58f8a004a3e1c7c300251f063e08012a56f0d940db82cf074546e607b91b8a56706b4959527f8a2e49fa910c77324411e663b88798a2c701b48b1515f8e86457a3b7c7430edd447e3a1911ea22703ac88944bb80de12ea04cc06901310256034809484af015c12b428380da0a0a877c06d21dd1d9e3a1876688bf016422f409380d2024a048c0690121025e03480968273015409c47698e861da23b6c7430ed91dae3a1876aa1af01ac86b416b80d605aa0b4c06b02d105be035816e88c30164230446380b2118a898c41722614ad63da878ea567018c07a817502a14ac63168032a55f2154424c903109106862768612833f06843c6819ea55b1b642795223836e488a891c60d2245204e0318812a557011c08d52a98326011c092446580b21192953c1c70bf1204e0aa881304e148260e385f69027482440952a581d61532436c8d510d90ffe3bf878d07f10fde1ff878107ed225e4378896901b246c40652a381e604a2950c2bf253f0394187529d805e111294dc06b039a4a4294cc1c301954a5e0188444a52b0874121483b816602dc2fc47f1907609c2056c7f101594a4e076851701954a46076928f8a32032a946c0cb004e04e2945c2df061d1ff647b87fca5130f3c0ee528780ca4702942c8850fa94a0e03387cd24b9241e483887d10f6) (ReplayFast.packedGroup 6 0x4f641c88092a88b17dca21c0b30a9d5106076854ea693103c9a4543f8c96114aa1ec0670a162372a1dc265207d50e616981bf239d50de06c80db1ff550d60239430a86717f42ef543181ca0a7c04a542f83960de40b4542d8e9a1e5aa15c0e928530714065542787e20c22a12c0e92847071c06554218a4a118aa0fc2d90615507628b854ca8370b6414d9419843e0a0aa0bc6c9133124b6496890ea82b15642cb5413a7fe032c0358382a823130c25f8e22a81f0bf487d540d8e1e502e3e88916a6e34dc422651f1a3e2165aa04c0eb01c638a2a03c037280b130c03d54038b261292a00c87b11954b7602292dca7ff01b417180caa7fb1b5435f53fba1fa389a9fcc5630b111fe624085630ff201729fbc0f301ee384a3fcc7f902294fd6276854ea7e718240cc820ca7e3041c8cd53ef8f861f5a9f5c289042e48629f3c05104854f760288032a76308541459218a7571ed43d4539b8c521d743a05391858a0854143826ca3871444320844e94db14749ee4a69835e470c0974a5d872a09a41be4a5187960ddc99b431181ca0252184c311016a0c22520d16b10e928ae1d5831b06f9283e2e1808f0351274e4e9840093eb1b74345870e93a74c7430f49998c4618da4c1c6230e5504963dd878e823f049400c811e927724ec40f80611332260c03193aa927724ec5368771273526664cc89d30d8e24ec5368771124926664cc93911481274e52e8a2b14d21b2449d8a6d13a629442e087b90e861dc43c7890910924ec24e9ca5d00ce018c49d8a6d133229049e191750ee226ce364891e933329743648a2b14d216f44cc8743141e1e3c3dd89d3127629b43b8806300ca27d44d993d387364eb63bc886506d927d65158a690b7a26643a18a0f0f1e297436487bb13a624ec536877100c2019448489f510924eb24fac161145629a42de89990e86283c3c787b914a227d4031806100ca4fac9ccc27b1c852666031806507220e2c4cc89b3062a0dbc43088490d9a4ec24fac5bd145629a43a1893b14da018c0328a0f0f1e1eec4fa89d3034e06a40b081d513660e6c1b6885d10e60bfc1ea4a0fa7321b1c03380610daa283c52e49f58b7a28ac534893b14da018c03287b90f7629444e993ef1332023c4fa86cb272a22648ed93e702c24f4a9f7ca2b14d21eec4e9893b14da1dc49f6c06100ca1b3417e90e905294fae2de818b27cf24ec031806700ca4f9c25986d50b6e16d47bc873b0d7a0b949f4c5270df14f9e49d8a6d0ee2019c03089f527cb1b2c298915309994f8e073854ea7c31eec9efc35d0ed54f7620b845e888f20840c0443d887a007422353db92121f4438a53d981ce02529ebc8b51249283e4fa8a0f27ab10b426753d393664f461cd836ca79f018403293a0a79b1b2c9ca4a2b941e15dc515485f90be45ac8c253cb84f6455a9e4c1fd07f54ed62dd93b4a78b16f49e253c7903e24929e2c1610b654f0e2e48598a7831ca41b753bf85c60f2a9d3c5310d9613329c8c8c9274d345638c8634927724ec3da8a51145615cc507493ba722294468a8a410b7224ea9dec6cb124934563b98d1511924e6e9cd8924a76f0e243c753b383f607ac06553b180c201941c7839113a64eb64cc93a185fa0a5268ad39114a24eb49d38a411277178c9d989f51a2a16d42d887310e6e1cec3d687a903960bac9c88a511276017c033806100ca1bc406593a10d623a0c07393890c354e861ca86cb27222944361878f06e226cc3ba93a09a2b4ecc4fa86cb141e4e4452885e3276e1eb43d483950db61abc35c8d1514d21d0c3c793b127414eee0888180a763018c0328775276235c29d0c06300ce01844928779103e228443284cd274214ac4c1861b03aa05fa68ac6cb1a2a23f434e870d277314ac30a4d15872a018c032885d11e60db468a8d7113660dcc3c753b78ea628ac2bb8a68a7674e4452885e327664ed625985b0a76712cc9c88a510bc624ec02f85b50e6e1eb40e587a905d61cc436a86f10f1e032c1b9854526be07ec30d53b186e626ca9d3c06300ce4e9a9d6c06300ce16e49d38a40a75706040888a0ea7234e6c9c853a9a3b6205a9cfc27b0d7d4e6e3648a5ca7234e6c9cf93ab13a64eb44d993a900c201949c88389103a26644248235052d4eb63ba806300ca4eb29d5c06300ca4eac4d993af8eea4eb648f831523b60dba9d5d39b273e0e1c9d4c78f0e86283c2c08a68a74f4e3450753a584f60df29d0c06300ca0e2c1b689b2a73f4e7c9d28982a73f4e7c4e99393103a208444f93a114821dcc3bc539f8eb6018c033939f13660ec43d685c5274e29042dd85a30b4227d46ba915327294e9e03180670ee643cc2cc53a580c6019c2de85c3141e29044fa938d272a4e8e44f88c6a73f1dd43ad806300ce01949cf836d072a1eb4484891f0b8a227c8ba859914824e869ca85bb13e94e7e4328778a73b0c541b7539b8d8e4e649ca86d513e94e56033806127294e6652e88a3109a1b1c03080650dae26649cbc237052d4e5629884cca727018c030938ea723018c030838b13064e3e0ed817ea71b15642cd538b80ce143446e538980d2038c0655387803208fa9c2c5c322ce0e3c065806903494e0e2dd85b6a703012c049537f809a090a993c0eb264d4a3e0e380eb251d451e2b8914712554df60bd8078a6f70b241e783a2a6f3189c35e486b8592))) (q (ReplayFast.packedGroup 6 0x412612d90108c1754e478690490c1a182c06180c100b2015488b814912b215f44b4876b0eaa1d4c37c896712d61b74850555d818602c4aae5117890254e478690490c0e182c23380c3018202c402c854d2ac637d4aaf936f26960fac88b830aaabf016402b952984ba410a861c57d0aea2842824c60b08ce030c0588059213a37fc2408487216e430cab086192ace557a305c0c100b21ef482484772ad2182ca94556980b254642439080a09311dc02c805704ba41243059552a1b747cc3a386e321b61e52496c92d23e5559e0a08021002a065408d55658ea61d9aab1c4672a7d5586012801509cb139421f555f8f1e5576273854caab70304058830aaab3058418d837eaa231d6ca88555784b6400aa9cd539129a294c2c18a02aaab1c74193555380b2015caa8c487208d553e243848b21893c3623b80591e1a55362438f0a9e1b016423b8f0d00aa552c306814512b215d44a9554b88ce541aaa4c7c90499551e3ae867aaa8b222c8e59145239e001c09555398bf654e2aa1c021002a170c09155418c4618d233cc851065519d633c87350ce954e64a69538aa7f009400a84429ebb54fc7ae81791cbd54fe0bd81751c9554f63a38794aa7712cc35e55398b0a15e451755378db2023c27e51938736464aa9ac409094947960da91e4aa6721441925531847647a2a8dc23d0da218f28afc75322bd29461c5951a941300f402e843310fe1f5a3b4c75706b21da24a6d189129a14ac05f80b100b2015c00a802314a2083c866849d141208ec33e82432a623e9c301895e94a31d5c06080bf00ae01541ad876b02920d2c1a887b304220f2c1ba8a509413292c5048573144954c611d80b101820c3c2958059092e108412e8d8f227554ae439952785fe0f62791c56f1e454dce2029372aa4b08ec4e64fdb9fb6098481449dd93ba278c2ba8a1e93bb15cc2bf89dc929b54941ad894c9ea7505c799d48f06492536a9580b11e663d4ca9387b30ece19f4060894d219a1a84187896312ce0bfc364871511fa238ca0b825b00ae369c4795527818602fc2fb50cd92be25442bc89589ea7030c05f90cc9e670154a938f532a563ccaa97c87f08613cce02a80571e66030412e934b1e7554ae1ac9524aa4f549ca92952b06ba54b64af857312a554ae02c95270ade430c02b80592092030412e9529a696420aa93d52506b62562a92d52521521d5c02c909d00aa3d142b780c10ed61eec4e0934b05fe41c2a92c0c3017e54943d985f6aa4b030c05f876b219b1d4c2fb50c9849a201c09850c7804200540905051a18e413c824864120a1431e86690c70c864322866c6450c964332a91d09d0c9642c2a90c6dd0f29547e1e8951d90f624e2507c391141d546e2de81610345546606080b1061d545e1c383fcaa2b47a44a355138b7a1e3aa88c05700aa0f0418d8354aa1f097c7ef550d84ba096c7f8550b84ba41aaa84c0150046090aa83c0c301621542a82c05700aa0edc1a554718f0e51c293ac7db111611cc93a537b83624deaa81c73b0e7e08baa80c31b07120dfaa7fc5bd035153f6202846b089953ee28084bf094a10c44408894a9f344f422f54f78a4a117aa7ac6270d8953ce3309448a9e31bb43138670a9df137ca76c411097553ae3ad87aaa9d316ac8cd54e78122025487bc38b21ed05562c98154a9cb06d407b8130a9c7107c3a054e1816202bc208804f0065537e09d8138a9bb16b488054db859a0932a6cc04f0889535e0dd8130a9ab08142a2861aa9a70e440d2937529a303ec8cd4a2b870e28aaa67ca8102222b92a66c93d0222254a946c0552519532e02b82570052032aa64c91111c618d2a63c8c102fd53161c3878ea9871d643d4514d8f7a4532964c49b2592127aa60c7570d4e1d9a194c727065152fe2e0861aa8fb1d6c1db947ca3d71e2c3be91eaa97b07149ff54bb91fa1c52a5cc4b309f523a645088e8a96f242444f84d0a96b1dfc3be84ad09f123de8a988f6a9670e4436c808f05794a7600c929ca9631b4411b82f9053102660258098a63301bc0369318a95f0fe4177870ea95b40d4236903691ff239447f54ab8eaa1da63dd8768a9531f2c8b58324a94f171430254a5872a1eaa878c62321e1528e037806b0b7a16d2a50c2cd11b9527e2a0861ea92b01bc034802b002e1b54a4a549d821a1592a4dc069004e005c0358121034d52662e184f8a90f16e4a43549790a24612a4ac4fb09f21504221549380d201b4a3482b6a92318dca47c8e710a952061c7806900d65202a46cedb02ee385a223c4470ef1522e42991e8a913244442891e8a90f01bc03585e30b6952168fa94838d3a1d82a40c5c103fa06924abc6950c6d25064a0811112ad22de42c88b6a8ff01a4013801700d604840cf547d8f6e1eb2a3dc6510e813f2e0ed8fcaa8f301a40358f571daa05ec720547792121f443865475871a51ce034801700da00a4a38c243057d24064808908a8df24244738634a8db0af4a35c0bb015e0c3aa34c0170052090aa33c9090fa21c424f9c6cb0d9227caa32c77511e5518e18a9134a8c317242cb5225806e01749128902a8bf07d41fd545d80d201ac2e081f70349516e0bd81751c9d516605d80af0615515e47188f30e3e18daa2ac2e1044a095aa29d24928a346b4094544f85b65122a26c04b0129512e115822d0e81512610e8256a88f) (q (ReplayFast.packedGroup 6 0x1df4363806300ce018403286d7131e282c11e82971096207c45084cd0a56186c0ea81fd02fe25e2ab8d5630d8e019c03080650dae2654526823d052e212c45084cf085a2812ab7c5e3132555b63a287590ea624ec4cd956b8d0e1d82ab4c9130ec1559eab38a4caac7558c36a89f0aacf178c51e5563aace1b5cab155678d8e0194030823d052e211c8b5884d064a1c8c3bc55638daa2632ab0c31b0699255e11d8956aabb14ac30f490591422412aadc3b729d5554e34282370da22662aa7c02d0032090a3f5c7eb0002002c9b8554d8e7a19daaa5c73f06a154fe3ea805caa5346b402e4451880a1142a83c0e7012d53a629381d30f4e17d2a6dc21729b553263da87aca623013409152e38ea21d2c3a78d0e8d371a4c344869b1a1137d62398df4a5af315c0888b34a54711dcaa7525b8d3e1a7463f5241999610b465251b18cfe1a4c3488c82a25b31fc3438c7ca19b23fc38750b7821253a2824c29b2461411e3158032a087101c25f84a49fb71964a7b4fcf821216bc8cd4e359fb6097471a4fcd836a46c48dc4fc98a3e16b42fa4fbf8daa18b425886bc9f7708d411d8b1698673ecc60b857718653ece2b9857b18393eae13d82b89ecb07d41c787b707f53d3e39a872f0e76089c7a6c2db04ad3d2e02580909e9308248a682069e831b3c31a4f2f8e92188ca64876094073cbc501857b13f53cbe2c08577143d3c864af857312b13c762e181a89e03061c0494eb1807e4c42756c5ad02d53a3e2b08740804b11dc0124e5f8e6e1cfc1aa47e789a61532108c1bd25c50096108805500b21f9c7a08025021a119ca9c81472a0e18347b2909c8fcf558c01287e700b24dbc02c8057090254a26facdf508fa120c8624df5a16a122485c4d2d85523d2a3f3c3f12a31108e0cb878e8567120c6fa40258422016402b82b31f863ecc6968fbf004a556c15587e6804b016402b8fb30072397c067802508461f8c03c82851e961f9e12d8faa8847016402a8f2101e6119c40293651f9254fc9a98fcd08fa3f3a012c0591cbe015479080f300ae3ecc01c80c1017e02c401081731eba05a41b084231f9206ec16993651012096c4368fab07460f341838285053600947dd4423804202fc0b48361018202c402c83e1285e3eec920802580ae01647d98217059a033c0308467004a005490c883d10821f143f38903097a108c2208fcc9a5b0acc02c805704ba3eca2efc6c90ef10ace15985df00b2410a2efc4870bbe0acc108805900aa3d3407992a32a31177e159821100b2015c0b9817b090e411c75885df23a641222efc05900ae3c0482343db8b7613e2159c4670186030405f80b100b2015415981af035a06c40d98f411e3a3d247a78d2d0bbe0f6c1b983cb0bc61542696c2b3035e015402c81b31e9e35a4108810d08ce552c87f86071a5a051489681a912790ace23380c301620acc2a84e3584b63fda159c2111d5a209c71a82b301ae00e402c805700aa3a3c7978f6d81e6496a747c2b3021a119c06180b100aa09740a2893d0a9a03040588059141e13a4185936e9c6b084408680551c6a4dd46968145127938d610880d7007220943f08467018602c471a8e8f24fa01ea7a5c01525ad3a3e3c687870f16016406080571d3239c412e90cd1d1d38d606080bf0162016402b802102e605ec7ae8e7102d209741c383891c693ab62fd821101ae030405f80b100b200840ef81e302e605ec1e682b31eba05a4696838906e63a941e78e35860e3a3a696c05904220acc0bd810d08ce34b4aae84811d5934b602a80591c6a34b487f8f6d1d650ace0b98059021a02c402a8015012613a427682b3090237d47a590ff216e3db60a28f658ad62562159c0b102e600540488175017e016402b802105660e240b48f6504b63db29a1c17b2685550e03282170f854d0e068807aa62305ec988512d818602c4276854ca19b27749a550c7851a01f2861c5db10de202a783d51913bb0fcc9a1460b8dba19322efc0bf0042466c272c38b02d510fe42c832a87d7202c43785de8423119c012801507d6182c10884e500b211dc240909484230fac2338025002a08442df85c1087e008400a812300b211dc2408f068423182c1f58467018602c402a854b0b86430c86689dd028a0d7410850c387d6119c30580c30162550c2a549dd88ce277486189fa8c170fac30585c52ac2431c896954d08ce016402a89dd090e3d342b589faaa9b1714896846713ba15a44fd512d8042005430b85c12259410eaa984871e03097484043eb88ee119c02c805707d61204a9f904287d70fac233805904ba54fc9b74ecd8ec2464419343eb87d611dc863860b0182016402a8f011d9a15ac4ac814507e24d2a863c05908ee55321f5c60b218e559cab083eb2a31559e3c387810f16171423380c3018202c42a8861907de4d2a863c60b218e558423380c30162016402a855108ee3d046ef84810ad642544ac955d0c260522ab0c0592a7311dc243909aa18f182c86383f32a314ca6240848b2171431e2e28467018602c402c9329218e54fc0a086190aa211dc6fe847d1be94ca62e2846726521864a8c84772a71557e2b88a1eaa73119ca8380592a9e1aac1ae90cca6531e3c06180c1017e02c40a083f1041e185499486d90619182e23b860aa22f0cac786d48f0c79182e78680590046182caa9848726fe) (ReplayFast.packedGroup 6 0x10fe21f8778ac2b15dc2c08cd6ac2703b418356118b66583e398878eac1b0e1c18d83ab06fd582e0248092967715ec59d560983b6493a9c7c5150c290f56410887b03b60e248ab837d029a0e549c783d500e20bbc15e56078e521592b02c23b13311a0634087608e43215c42c88b50ef21c842b2560387821d6c3d65537aa6e1592b00ccfd0ae6337a913d22712714c8e0b59322aafb55f43d655ff8aee2d1aafec31b2bf70efc1be55f986fa072c0b555f7a26e18daafac5150aa157ce3aa867aabe3076c58155ef8e9e17448955173a2e6166aaf6c5cb19a104961c68124abd71eccab749b9804a26e2af4c2e32bcf072c1e5539d829a4e72af2c02f003a0482af1c02d2335150e2a180caabc31d0c3dc878eabbf15ec65755dd86be36420f3c1e70195576e086814d034d57660ac81a4abaf1edc3d4517da2fa4beaa31c77528c545c61cd91f322e24bea8c8d185232247caaeac7590cf5574e34395212b27564c49955d1869e573e0e4810102d557360758550aae70ec4ab955cb8d221c3aac5c7712b15555647987cb122245acaaa8760ab93076c0c155c78c4619fc364946eab8b044419553d7a7ae1592a90c74d2a41570e963870f2b83096432755bf8eaa19c2aded16b065556ee0888a8698a315ec2c28c50ab73174466c55b7822229daadaca4107b156ce1ec91fb0ec156c68b588c4ab5f007412155ad8e5a1e3aad5c1c107f956a618282c0aae71edcab941258e860492ad3c0c5041d56969ce917d23d11936225864cab470e6c5fe55a18cf619cc350914aab3f0304019559d8a8218524c1c7511305566e3508672ab33014427e55978a86565621d84fcab27244c8f94d4d9aaa35343c98d5aab231b74a16558f8382032aac6c2310655562e479891123e556260888a7eab0f0e6c419558185fe4f6aabdc5810ae628baabcc2d9061d55d60ed817c980f15cc60355738d721ebaab8c4910cf61a92ab7c7530f5955b607d812298cf15fc2c0857318cd559e2bf8573159155962bd8ae0aac70704106555ba41e1e5a6c3c5fd0c06361aa9bc729064d111e08884469ea719fc7a954d38b82534aa7dc05108894d9e0689366a41706cc90547f1836e1fc27e6c0d71f993cbe3408f2e9d63034475854718f0651c2305c74d0c1549d606d9274a9bf101ca7d544581ae077aa19c519288949362829432a28f06f48a350dd859e4932334c5250cd1431e06d90dc92af1b244ab4df58a5637d27d5c6d71f55010602090c6a65311dc994415583720552a5cc5bb29714fd607393f4a87f1444a1f52f981aa4be2a0ec0ed28394fce0e393f2a8570b74a15537d807e4df29a0c0d5268109ae167826aa92b143425451e185a24782494c037125124863b789209aeb16f46ba504980a24122821c50120853f260e68fc8a88f07347565343807e4d0aa0bc5c32a6d4f3e16f9108a72b16fca4a53278386537a963c67f282d45e60739446a2df071c993515381ce4b1a481c0cf120542de3db955a9e9f073485b46558caa3d3a877c7b32ac918760e6861c89d7011c27550658f6645e26dfc2e121dd35d60b085b49ae305842d9873f070534be03180652739228e293859985ca032a266c25b04ba3fe20bfd5630d8e019c03080650dae13343b9817f132628f4500823d085a0a5c45184ce82ff05fc2668d710eea1dc436b85992ac612f43c5877d00ce018403285ad1aea36fc69793cf012e419407180e506f20ff2451c84d114535d6ab186c702c235d483293952ae11336363915302fe1664ab187890efa1b1c0338061272a1334ab8852b22de4f3e363877d0f12558c0bf859900c2019c26793952ae2133429591fd0dae12f408f861f040a025caba94cf085a25522ccd5630d8e019c030956d0dae16643bc8909109a227c9e784cf2b0e55ca2ccc6c72ac655b42cc86d72af255c403380610ee21dccab784cf2ace299c2168a18aacf178cac09566aadf228c44f884d2af64f3cab75579a72a228c410884d27264f3c4b745998dae55b4ab186c700ce01842cc93cf2ae655e4484889f099e561e216898eaaf31b1c3b987751ae2264c0b095788b331714ab186c700c6019c030884310962134424917511421de4ac18599272a133c3b895711ae235d451e9581885a28026bac5e302c226da6b8c06300ce01946ba86b31ae155b62e295630d8e018c03386d72b0e210c425884922ea22842cc9395138a55c42f189db113b1dc4484417f82fe2272832c8a3113e2134ac0489daac61e243be86c700ce0184832889d2772133244ec6d70efa1b1c0338065113a228c44f8913109a561c484957b279e55b43d486af0d6236faac3c06100ca262cabfd397139d419636b9563097a1df4363806100ca55c42989395113a228c44f8913109a55ec832957f0f5156163b8877314914196358806700c2019435786f120ca4f8c741557faada0a5414b82fd047a273a0bfd5630d8e05fcab893951146227c426957eaaf724243b8957aab031b5cac055838eea2422ac0c6c712121dd4abc557f8f161df436389090ee21dd436b95792af60ec43d787ad0d6255f639c837caaf70184032899d272e299aabcc06100ca26c49cb8988aaef0bbc1fe417faac61e243be86150c3203ac0fe820302fe12f408f86d7012e55d4088893eaaeb019c03080651c361acc71355738dae265a0bfd5630f12)))) (q (q (ReplayFast.packedGroup 6 0x1c46e578f81e604aa20ec41d097548ee91d8350ae5b597466a85cb19dd4b8e971972caf1b0b9c12b578b830e062c0a557898a46117abc3c39b07a55e160ad85b2af071d74bbc8740aecb00e402e5699846a5692a86d7652a1a3f62b4bd6992d2d5e061a8977f820a1d02bbec0b501660f2abb8d77121515de618e9778ae97015c060974aa4df012c937577b83a20522bb2c2612ec95de618f8032aeef40a42b88f2aaeeb0ba412b520f873645fc907836caee7073c1e55771a15a1e4c8484a4794b2291c2e38a34942f285c2b98a34ae735ce4560576fa0e6097481f576d8b8a564abb5c08f29315da639f834caab70e6caad836c95f3160c5e3436987360da2576caed15f2174457756c3aace5b0a580cb012ecf171c57b5765aa1a408abb1c04f02415d860e8834aaebf1d5cbab575d8b825782badc0fd01fe1d02bacc0b7018e083ababc31f0699079e0f981e6aeab099412f9022a6d3170c9b457538b7a16c2ba8c35b06995226a4491f2ae9f0d947c2574d87365642ba5c055017e0f2c1a557498d961de2ba3c0830349534e9d980cb0106534aba2d6db0e255d0e2af85b28cf319e447e57418d964f6ab2cc76123e65962b9fc2ff1201564eac9953ca63f09ec51543ad875a4c7ab9ec6d70b824532b9dc39101060c1415e5739956e15dc55c573785be1eaab9ac52309395cc6b988ae8ae67160c5704cab9956160c2bb8c5e995732ac2be8c52ae632b4c2ba8af49e1b3c34192572f82c216dab96c74d19c95cae11e8bb4ae53185430f85e727655c9e11b8b88a97f1714a5f5725878253aab63d6c7123d5c8e44488a6ae431d543dc971f8d421d9a8f8c74f0ba2156c8f88794ae3b1ee4a4f53df8f724f7ab8dc74f23395c664988796ae2f0e2c1e2815906fd5a0e216842b1889591e2ac9646ac871564b21504787865a0c1be453d8a8a14f40654a5d94ba0f42799cf330c6d18a63149046ae2b0d5c1fd571382c20dfab88c57b0b022e32b87c75d2c915c360b0960cae1721144394c33a40614e2611cc3318455c262bb8aee916f22dc2b25707ad8e213ab82d67701955246a4890eeae0702b446985daae0323ac471887b11fa0f44b68870eadff1d3c2ad85d123e245fab7ec7b32ade5b942f856fb81163c72b7cc8e5258d5bde35090eeadeb05340d156f3a91e255ab78c2ff0d2a1c3a576c5c90b962bb2b77c57318c5546e1ad876a852f08f4a8d8297109a23aa483c9070e295bb617e90d52db60f42b75c8ff0e295ba61729064adcf290419356e58f664194293956ea5fb006c97e56e38a3e17c22a1c53b0a850aee02c82ba8d071a0c4cc5491864a19f4a4856e182c25a82b6fc53127b55b7620c8464ab6356c4193535d83464d740d256c3ad862b1ab62d6c5159959b61c5966cadb71f4443b56d98cfa43bab6bc6db0b8a55cab6ac7590f555b4e075820f018e153ab68c6db072a4192b67c8732429319e36686870dba319ab12d6250ef15b3617d870ead97469c44356c985fa2402a33c2fd28cd5b1e8ba8596ad8b15d457756c38af22b82b60c5cb2a412e3e17e8b8ead7f0d6c3b656bd86660df2b51d6a30b6d5aee17e870ead7300b40188560ad6f1714af556b58e6e16dab59c6dd0e1d5ac605b85f6ad5f245c476864ead5317143d650f3a1e65052a30c55928c131e6391832498cf0becb38429385f60a4a4a8c02512a1007e035801f2d3d314663c8c6718a25aa2b56d69506f9588663c8c672d322ba263cd6ad2c4231e2b56ccad198215f462a56ab81d6465263ccc790aea336ab54ccb30af2316ab53c13906955a9628f85212ae55a8e28f85f6ad430e2cb46837f038a068ab4fc37f070201b4b4a569d80d601b41c0569b8a4e4482b4cc57b0b0a2b22b4bcacd0afa2bbab4ac321064600cab49c06b00d2069ab48c20f03495a3e1d883faad1b068c0d380e3041d5a2e27d968981ce1542b43c2fd07a15a163b990faad070b943d556818efa1eaab3fc37d2cfb1adc3a0567b822a46a40ef56798f6e0ec43d6567783f20ff2b3ad51f0f2d59261d5831b2c9159ce11a8324ace350348f9558d821a5632b37c525229559b60b09616acd70534b0bc31b07820dfaabec31b07820df2305c8f310e60f62225c44b0c1555ce3d99616aa670e1cab987b72af943b687689110e4e54ca799c71d1e6559a646496678d9e249240dc81b104245ac3bc8723064d5996a478998abdb1724af65663a2d60ca2b30c62b0e81597e2ad8ce4acbb17442e48cdaacb7097481d56598e921d2c67355b383b656ca242c48508fe11d485a56578e7a0df2b2ac04f0881594e8988674aca30c6c1de837cac9f1d0c18d964d8eae1d02b25c57917195926ab0835506ae04e2b23c55b17191f3e3e78760ac8b0c6c1c2561985de5862b21c55b1965590636888f2a32b170c8ca48d591aa2232b1cc8592c7158fe0288442ac7b075430b563b8ba2335ab1cc71d064958de13482beac6b10b49eb563381c60242b18c72d0e5e19c2b17ce250ae238aaabec3b12af958b62e58794a3cf188c3a491e6a31f0e548c755dfabbe32f2b15d48f065558a618d96278eba0d42b12c87b2429588e2b98c68ac4315dc2c18c60ac3f16bc3a0561d818a081ab08c38b02c25842b0dca41065558660ea83d8ac2f1d4c3d448e9899e23a431d46818e921a026b8c5bd071635c2a71c41d29c5) (q (ReplayFast.packedGroup 6 0x5ab2c35c21d26fd59ee07981af2cf561a62dc85c102d5619e02493d8b0cb08ec5b4586385420c22b0fd61f0705618633f86dd0e9a154abe9c06d05ca5f4ac2fc17b02ea3902c2ec56314f55da639b9768b0b70fc494558598362037c3fa58578a2e118ac2ac7b707761eb2772c61501d6186276bced71c493b5676a8e189daf3b940bb8ed69dab3b540bb8edcb0a71a74c294a4f949e1c52c29c6950d163422987c6cd27b50796068817b26864c3c0f2585180760172c27c2570676089ac26c02d0235612e01b8078b0935d6c08d5847a2664dfac22c0f702a5610e1c781a4b083512c141583f8a3e16b4a76583d83960de49af583b8a3e53b2c1cc59102d560dea259162b06b1d7c35551af859246ba78dc1b11e3560ce246845cb0631024284844eb05f00dc02e582d8d9a1b245c1582b839a05a2c14c06500c6390a93dc1af24f604a23f4c8830fd1609e1c886d72eb960963dc861ea5e3037c9785823ad1a070c0d1579782025e5ac10c51d082e1192a8fd59105fe547a55ccab903b629f2c0fcac3160e076c543581d85be4984881531788de4c5ac0dc5130dd14e3e2599382a1db17849c785b09e6743b438c8f32a1db43b43b0581980a24a5c122581780a20912c0ac45b0ce1604e28f84baa95f2a4c2c08a8e919f176c0a9880f119d266636e899923aa238c1ca88fd295d60460f683b507ed603e4768934b01b12e42d851d5ab224754963580b8cda126ac04c35703ea0fdac03c0512f254f8e26c93e2b00b1ee43b358038b263daac00c6c70d795ffe1c5837f0e6643de36a90f6a38b070403580eb23895ff610482070b7e0fbabfdc1c102d1108e0cc8422a36707148d957f9831605aabfbc66126915f0e01c80f502ea035c0a997c300b95fd6197833b2db95fce0de856b2f1d53f628794fcafe3140c2b794fcafdf01b417080caafdb1424204844cafd7123498257e981ea06b40a9533f8902131499f57e7850608b435e57e38bfe06cca2247f98202511a1f4c0390ff10f7e1f483df0f1d5b86202846b2d53158c218557b81ce145426c8093003a12ea9d2d3a510e554b6a9689589e430e54b544a6f84763d4a52cc39707a1246e06b891b007254a250dc627273d284628191be93f7009402a8a1b13f6051c5088969142f29bc4a64a1180aa051c2bd895893f7280c0128a1713f6172c2b9894d142127ee51789fb06b63c8247bc6cb11ed286e50d8a17942e009250dc0251436172c4a697429437008400a81210246009406180bf0bee5b844fd8a1b2af6160452c835b0b7a015c02a8149030a552c2d9557baaf6009250dc025143655ee4a6957aadc31d5cae1ca032e8628baaafd51d2f0d551e2de96e0aa670584a05c38b06fd4e9642e836aa027053c9104f51aa6616c21b5c31506d53ca606b81dd23be0172523c46d2179286e0128a470b96172450d4a6f92d6172c4ac4a5994de172c5174a53a26e3d02527d40b0ec1292e02b80550e7a1cd41a849e38dba3d424e4c571121926b602c805700aa257e3ae97bb0e7a0d5233ac38927490096bf1802513c619d402c8055002a008c4a686a11496090c34a823b1e52557c80946758cea030c06086f9149e292c311823b12ae23ac42c91e92a2226b233ac9c9004a278c4af8a530cea293c3458a4b129a1714ab98a59004a278c33a8a4f0e9a1b744789591072a015c02a8359069523c631186c9126224cc49a88e311e21f44ae1467580b2015c350867492bf2724aa38a4f12be42dc52c495f8e92520c48790d900ae0154ac8839506960d5c4af57e5a73e09ecb2b57e18d3a0bec3669670aa8f016402b86272a8d4e7e36b939e9393015c02c89c90cea00944f186a12fc527264e480b101820c3c52797e12fc7280c52957e185fe016402a894d0b8a55cc52c86dd210e557c79f5743940628442b98a52ae5f19b4bba559d8b7e567293ac50324e943760db90dcad1f1edcb475369811e4da2b8ec5bf2e393eae2de972e81a70e247d5404181a60102a5cc6d529715076248941ca7e7038c9f9537d81a24df2ab7c7b32add546e2de974297e71dc45f9532781f24c9a435c7570f72546a27bc1b110d50fd607383f489eb13dc3c484f4afbf158c21a57dd835e5e3a9b8c47d007a0172486d27508e64514486800f00064dc28f2c06323c956d6ada9184afb70c1418180caaadf1d4c3d482eb2add5f663ac86f70f555f5e0889184afab17a430d57d381d6478a8b6d16d23095f461fc97cf85be50921ddc3bb0772032a8f5c7b507721eac16f91eaad1f0e1cb4756e7adce5e1aad4c0832b515f3635f8dbf0cf55f2ebcd830aad2301ac0349690af9301a403784faaf8f01ac03785b6af8b1cdc39c810a803f0e2c035806d017202ec99b801eab3f02ecacf57c3901e1f5a971c74725c55f063358740af7f0e3c0fe9374af7b074c1e557bb8eba19dabdcd3bf038a072c0d255a7816a569abdbc1c123355ed6019815d2d3d5ece19e8740af630c54bcf57af839a067a5f9c7730eea2fcabd6c26925f55eae035806d07055ea63c081a8af4f0e6cb4357a58232014aaf1d5e305055a4605780b92d215e4e0379792af4717d47e497a183a60dfabcfc39b06d55e769aa85b4ae87057cba1579b85b20b7c35f579985b20a0abcbc1c902714be602192f8af2b072c8cd5387805a4e1abc9c41100653f4e2fe8fd2af23) (ReplayFast.packedGroup 6 0x6bc2b7812e928301944a05905832663fac81ce0f1c02192c6dc59018ade043a912c0cf244957763a195dcb1ff011c09158b9809662e2c7ec8a731f7222425358c5809e048ac5cc4113171313e3c98c4ea52f006c94b4d6d821e25f63a1897d318a15dc11d8cfe92fb1d0c2b9857b12f9353e2b785691ad92c066b48d4f1602043ac7cc52508c963dec7b86430c8a380ac7bcdbb0c8236c2c7ac57718c563cea2a944f057d63c6025926ab1db4704aa298e9801e1132c73d8e1200e096c81f58e184be098c7ec5157a2ae072c1be58cd83de1862bb7d7552edd605e12f8fa69fc763847f156bf94f615d453e4bd38ee21dd45e9569186b60d2a974d2e90fc5581e26d85a1307534fe2218031302d34f608896072269288e1cd989093ff27fc2bb8581144527fe4ff857b140d0c1e34e830692e7044489a47698b824ad2183d8cd060e02f4015876908c9252e3bf87812d21250616791be8ed319f43b487550cfa5afcc7498e731de02e4057820f002e009c090806900d6067c4a0897331da0c544a5497380d201ac0cf87751a7a347469f817712e563be3639318b1db02e4057820f00d201ac00b80270242067c4a09134b1d71584b2758e9860e19f4c6d80bd00561e0449158e7860e02f401598cd22965c8423258e5870e5eaac71c6d7263143e636c90f8adcf45dc2cd54f580561192a46c06f00da53d27fcc7390e7a19c27aac6cd281d39a618a96e6860f02ec05798cd31c60c1c3e6c30f29250c1ec7180af01760c1c131826500de01a402f801700da00a4035823f31ca3fc47fc8f631fee39a47f3825706720ccc284840908f2033c31f8f251fe6113c0da82cf0f993b4ea468ed29caf395c7aa81791db5639605d80af002e00a4183823f31c14c6e98d86c0b1c719f43b458e184be09941318fd6b1bf156c2cb58dd8eea076c30558db86365eaa7aec06d00d60c6c8ab4e5982f2396276bcf5d1dad553639c954c94af17dc2dc85b6942b28cc52b8573142963660bb81deb1af01b403598ceb1ab01b403583890701633e1c38380b19b1a54531587f8eb2189cc3f58c9861e0adab30c7592cc16306017855d270660ac2d858b187120a7c16e83830396032ac54c69730f95c161c89704ad3f0e24b4f82772d595a7e01981672d3d629e3438900b0b7515432a86beab97373495f8dceaae31b24ae541f383e63822482c52125bd07ce2398e00821f629cc6685630e86043c670823b0e86630c670410f821e2414c60858103e554a631f86a49a2f16b48904d118d9e3cca656c0db01b2374a096c0f30259043e48298c1021e04fc68b81f7314e54a42b198a9047644ea4bec23b198d043e48298c103ee08040f798a731623444a9485630b060444087811331522cc44be8cad0476346489d5529b18224140fb98b1314e32bcc6498be9a2363040868146995b1cbc39687431a22359c09691450fb6017406d80cf01b237dc6568dcd0a7e616c93995709a23123c2498d111ad237f409680db2a5134466888d6b025a202c8a2888f0fb65fb402e8e05019e34c426f93809a23036c281927500ba45143ea812d110a34445a38452add71b2417f96eaa5eb014497a8442a37708ec11a8ba8920b633c2b198a7120a2e6cc544905b19e158cc538743120a16046708b9b8476630a482c787021a1e140d480713182052c1ab98cf0ac6629c3bd8b9b31aa46ec30f852b04762412c6ac7870f0a06a48dd87850ef61d0cc6b861e97371e1c3c281a900e21dec3a18b9b0c3e6354c6bd49f09d21aac6fc58d58f0a1dec30f852b318624166478c2531660bfc38a890509a12e6e3a18cd719b63ccc36886cf1736283c64658d385560902c68c7270649633ec5398cdb19232bc3a198bf1965632e3a186aab19308ec65758c7910a22e2c62c23b197963063a198c115e9630e364863d11d6216463c913aae0b5f6cb8258c195e208ecc5398bf8d923cca942d2852fd947d68fa8680b1131b44c4458bd83fa186241ac8350c6962ee2fd854eb173137c22258b789d24e02695c48d092237e2656cd35092634aa5a3c6c90c4651ba50fc0e9058107cec53872f0e5a1dec3a18783143e2d1c6568cdb19ae07cc2b186c92b163cbc66e8cd90dd61eac3d486bf30e252f2c5ac0db26e162ce36486cb191d62c63a18cb302222d32c57cb5702223302c56c67f199562ae36794b6b15304445a458a78e861a7434a8ce0b14b03940d458a38f0a1dec2a397c78402187ab70c0452dc137fe3c28731017a5f1c2f84b47968e04446564b018ade15ac6ff4aed95da2c0458358a18eba0d52c4fc6d7313b189c35f589b84765222c4cd47d2f9e42dabe8c3b12dca57ac83283870f6e5f42b3fc37b0c3a59fabe8d7d12d1d625e31398958dd61afac49c0fb288d62463ba90fab11f12849bc588d869a0d440e797810271622e1d883f8a94b0f4436d94a4b11308f47995885b10a2b8ac43c741067e19eac42d6c52e125bdc582588384ee455ac40c6db28ed61fe3758670a02311dc808587d84763ccac3dc6eb216d61e63b987cab0ef1b6c85b57cf8a4e5f3ac3ac6eb2ae55baeb75863cb0e712cc6ba58718a4e147c9bc57a1839a5e8280cc7590dd619ca7f1cfe304ba096c7ff4fe39fc609848175015a03240542839010a033140c288901883c318040f0586f81b20b14056586d806200a4011801b0716))) (q (ReplayFast.packedGroup 6 0x1b9c71480db049650fc9fd8e1500b638640d582d3015a20a4c538e1103a238ac30081e332bf02cc06283cd079e0c3c70e58a780b638643738e2901b650fc0d582d3239e20c4126800d237d50fe3738e2901b6016c70c8063014a384c0e481cb039a38447108e2b0ad64322a1ec8ad0a714fee3738e2901b6016c70c81ab038607040e28e111c264fdc710806305a646fa497d8fd0a71092e497805b04963862497c63f125e389402d8e19018e4fec7119349328d4fee3738e2903564dc43ea880111ba018c0038e1302520724708492fa7f61b9c714892f1c22070c70a81d11c56180430b846f0ad231829fdc6e71c52140c4978e110392384c03181ab00b638640e18e1501be073c71082d3015a234c8e791cb03a238ac06380c508ce15a49268453287e1e4431f86f91c5d24be3738e290a06016c70c856f27f638540e081c51c26388406d892ea7f715bc3738e2908de140c02d8e190356347406f8603320e202c402888f115a22fc2268453287e14e42c6800b0d96473c16398a6a44715bc7084fdb8a1e3f6c71246e780b638643738e211c3e4d4cca04fdb8a26142c7178fdb1c4d1b9e9fd8e2d00b638640d580c505a61b9c70881c903a2070c7098e2b1c2a018c06b995f1c3a660ca1e8823244550f60d5943d11ba389c289850f1c5e38942488fdb882e3f6acc1c3cd2695657e02d9944a44717fc0f146e783561b9c911812f1c2607342b58e2a8dcf016c70c82d30356031c0628809228a21b43e4825b04ba385c70e8e1f26b24d2c884829b079a385470d83a701ae019410b94db0f221b9c31f91031c5d506e14d9358a7f7016c989c25f1c31441e35c8e1a8cbf189c35c8672826f198412b40bf9016223c229405b8356031402d944928aa385c9898e1b04c264fc717806505a238747088e1f33060ccc9a5941b1c523854caf80db03824fdc8df405ba20e38b431f865b0cc2197c7178e250a22016c70881c31c2a035c9b98e23017e02e468d8253327e0d0c09b93dd1c2d016e8838e2d0cb638bc3308e250a22016c71581d3038e4feacc1ce1f04c238741f883e127f7506c70a405b9c4a15c4717863f035604bc405888f2fea115402d800b001e46fc16b997ca20f02cc06282651c3e387419c83331c224fec8838e14a627385c13182611c5a4c4c70e57f58ae2114aa0dd3fb1c5a035c71080c71a36506c70b82611c3a387c9898e2f3306389433097f4a62702cc062865b26660c3ca2a838d2625660e0d582d70a22660c2b88e2b039a384c9fb8063237d660eaa28a6900ca514e0058e1b08aa18fca2a541ba7f638b406b80c5043a53cca248e250c7e196c717851126e64f9c71153fb81ae38840d580bf0172346ca0d8e2f32d6098c70b8e1f043a513ccc4833b065e18fc3328e250e8211e4cc38e2b039a384c9fb91b928a6202c8a28e23111e1f6c9ee805d0abe0014485844f1c5214249fd596b84ca3872a0dd41b32d55e461308e16a837035ccc18e13039a38ac289941b1c4206ac05f80b91a36098c70b8e1f043a661ca27833b065e3894333874102124f74711924928a65e443ea5989818a19b4a24598781ae06ac05980c508f215c428787eb05920b3c70e8e1b330b0a6c1855983a836661471285113305661607b941b3306141c2868e291c4e105c0d580c728a6388c246914ab30703dc03181ab237d506e16882d70596386c7108e1d2836098c70b541b877e506acc0c059060e032c16e996ab2ff19b4c7c597db2563882cbcc2c905ae65e2cbdc2c505a265e670e8e2f01da146c93859778a3e38aacbad44f327e385acb9c0e9253165c6280996f880e129acb6c007025165ae3818e1ca19306ec00491cf238220c4006824c8013001c00490c8b2d30b0c16d8e19042e093440394e4b2cf0f3c46e88230fe621b419c937b256e38441b08e13237e64540789950b2cb06bccb25963b2c63842bbfc1032efd659670881b132c70d1471059618e0238b2cafc5010a06389cc108e24b2bb0cd470f4a5783a61e9c35c8a570bf1656e4459145025d656631f86f8b2af385409a80cd02960ce41ab83351c32388416981b111ba096c0328e171c36655614d8308b2a70d84ca8c17302d1653e0d882c911b9653603282cf239d04d609a994b827e387a93cc2c7059a387493c8e1a826b13fc68d814b06720cf41988e19026a097c7148e2d0a06141c7128e2f0cb25b7209ac135329303b470e814b0672651612e8e18826b04d402a8d1b02960ce419e83311c326514712841925e61244ca3c25f1c59651627f85090a22389c717806f0196650e16f994184ba3872c9fc25b327b387c19c8e18a7bb10549ee5247a48e078ac9dd357208564e63828e1cb26f0f8470f593587e2387ac99c7051c5d64c63828e28b25f1c2c70e592d8672387ac95c3331c3d64a63818e2cb24f0e2c78e5925a8aa386ac91c85f06d50dc61b8839122c551ee155926e8caf195ca3d5921891e3f6ac8fc391010606a2c8ed68732372904b394fb98c023ee2c8cc6d10d9e2e2aad1d5a3186d645e60c839b17c5645606b81dca2af0e248ab5913983a044459554afa95e2a62addd5bb15d5644627e80530b86047ac87ca8f022229cabc2c5bd2f0964362e184f2b217642c78784c51c51642e26384bf1c4d3faec858fe705923faac85c2c5059e3fcac84c5252e5e19b40188464b20f) (q (ReplayFast.packedGroup 6 0x3894010802700b6144428785031c5e38ac71482e9252263a20aad92b02a93fe63d3883a82ab21a40a697c502aa036c06c8e291c3a0b6c9a5831f069e0fc406b8e1482ab0554716865b0356389471784718a2211c2332c1ab1c4a11c64348e1100c606d407880ab0ade47020aace21029a06ac71288690042009c02d867d1ff20ba423884ff0a060554065447190d206ac0a6867d1ff20ba433786650c7e38440da80631c4a02ac078802f00320084013805b1a361fcc3fa80ad10da223c8a282111c56149c065815508e2113c2048e2721ba1e44cba85f8a1bb43748834ff9af8a3fe4338873b0215492628b8e28917f19b445f41ab90d2384405580f1035613fc291851d0a2e38ac7138e29037a019c06d856b238106ae017914b26ca45143ed81ab1c324b5470e80d9249238a406c937104ca388cbfb8e2ca49312442468e2d2492388a96ac02d00b64b5416d935283574d948a287db04ba06ac70e80a125a906ae12f8e2d0922123c0d58e28a6cb21a4708802f00b6346c9b28e212cfa02a40d781b51c2a384c083810908ca5e043318e29281238bc24899811c595e0696a8e1d005e346c2328663326559f64348e1101e204a29b2c8691c2203c49b252d590d2384405580f1005e59f416f82db05ba0b647178e191c42386c0dd806525aa473c06d8e2922961244716864329b61f244049364900f201ca6d567d90d2384405580f1005e0084013805b1a36032c48a80cd01d238a470a81af025246fc8a2806300021f6c709805d020e04242338489221e38b29a9d9251c5e19b412b52d590624b54a6d51b385d2650c70c4a57a6a6387a40ad95d1c4119be010802700b6033406d80cb0a3638a2333c6670cde1d020aace2901da65aa055ca571c5e46cc7128155015603c4013805b1a360c7cbc0863f0cb61bac37688151c5a04142af8e110bf238ac10891471016389c44786b92fea386c238967d1c515e060aa82c324f700b412b4a5785ae295c71051b382aa65f40aa802f05ae65fc7174a57b25605524e4d1471c21205633297c082ab38641668e1b05a638844e4837923660b54717805b02aa38ac3d38a570abe17e20aace19059a386c16a8e2f0d72389c1698e2113920de47098361058e387401391b3004250ac70a80ab01e200bc2c98155102220543ec8897095200142048e252cde119c99649c99c320b1c70e805b004e0b0c8d982d31c420084a158e15019649e471482cd1c360b5471780ab013e00bc0168d1b22c60c149df831f0f4e1e943758e2b020a63e470889c91c4946ce0108e1924f238a41668e1b058e38741698e2105aa38bc04f82c301e2016c68d85271c5665eccc491b307960c7c70a83cd07c21adc3009781069249ec708598985aa38bc2908e270a4a389420485271c560b3470d82d31c4202ac078836106f2384c2c98155102a225c254597b85aa1bc4717527985aa38bc02d851b24f159f6cbd82cd1c311e963d2967cb30f06fc19a8e20b30706f40dc81b31c22384c70a810100b6652c09c596d8a0a65b2cbac55f2f0565b606d91cf32c71f649b8541180621194c1098f908c2389ca088e2eb1fb06f40df9962a823148c71584ff32c2123c71194110bfa101cc7e90d0a57b1b6c1098031003618fc315875d04a619cc70c82d5049a46dc3ea995f1c52036c9b892bd1c45657e24892f2b27f1a94c298e2cb24b141c288850d1c523894713806f122963a670e82e904ca38b432d94492f21629e0dd80db314e63a43ea87d9110a20040948007001e5ecc71799091c4a140c485994d0c7e6492c74c0db1a364dc4711841500ba119c23984891c4a38b43308460b14f06ec06d8001000a000c01d81291c2e202c402944f111e18fc4858e250cda38bcbd9c50705ae473ab8cce1b00ca1f5446e8e1f2a8738840dd8e11036e384c08081b11c2a016c09f8138a8371f5444287d708ce4d4c24884931c42389471182d3080a506c70d82172a8603c4b8c82df1c5e1444325844eae33506c70d93531c421f6c41487d51072016c9a5935922120f341428e15243209ac0d883611c2665440ee541b85b2506aaa2c31f020a5ecaa1fc659304149161ab8e1ea3c70b7c8f15213880a1444235863f089e223c3ee803d265a38549098e19248a6502909c03d080a1444235863f089e223c3ee92131c3a4fee06c805ca42711ac01e932d24263852996c0d700b9491636d8e1f2212509c16c989e9a3b34740df81b31c423854c9b932c9a3b11cc06d851105a2019405687f5228a223c68e92450c963864cba8e110ae24936c748210a48b019416885111a3a036c3f987c90fea223c23997f51c2265d48f08e189a3b036c3fa888f11ba1f54239863f1216001402e4869b27e553c70b47f185a209b21d3c63f074e386416d830f0d4a0d6470f43a78c7e140c06d805b0c9638bc29382df22064c043c88e21074e1fbc0658e1b00d6085c3f88e12874f0b4c02a8e11037654641e683a710d24914402996d015922fe3818e2e8dcf5514226424b8f92536a02dc05b0dce121c71441aba6e2388a02dc6e71c52016c2828e2b03a638840e88e11038e38540e693f701b6180ccaf927a80b71b9c71480db00b638640d58d1d04964fec70a943f314e38840e781cb03a638449fb8e2b0c0215ac8e0812b05aa202c45688bf10de14e42c6924d0d9623cc3a39718b14f) (ReplayFast.packedGroup 6 0xaee16f82ba8687201c18380ab00b6346c1a1825f04c619ac70c8e171c3e49c410e833b06720ccc27f832f08e24f747118483189e4dcc7124c4f9c46388471785230a3a145c22d8e2b0f6213d4c858c4e9393089c12b4343860e016c16f80cb068619ae12f82631c32513c70b434380b60c1c1258e290a42389c2928e2524ba223c3ee85271c56122406d825f1c3219ac02e80ab1a36000c01e803b1c46385c10e93dd06862722965c3e51c294ade70e8e17250f0b64cc2527b86160a143f85223b2ee389a8f1d22302d1470e28181af08de15bc8e1800b31d9470e23781af0ade1b9a234c50308d24b2a7edd1cb0ad21132534ce2f0a42389c2938e2b00ce036c27f821d044a385c70d82c531fa1fcc4209390826f29a42928e2f32c2504409b4a69a386016ca65494180b6148c4a082db2386532a4a0c5231c3a11940189775326506ae70f8fdb1c3a0b6c167806532ca035c02b805b067243247088e29035629a44a093f700d64a6c48a962e835703b416d805b09fe649493881ab1c5d3f6e167806532ca035c02b80ab00b609941308e1f1c5a385ccb3821d09fe478c943805d1fb6388c028927aa50f13fc02b80ab006a00f4711927baf265fdc71385091c49478e1e787d523c6219c911c36126f53f6e233846d1fb6389471586612611478e055805b0faa1f6c4338829256e6454ca88e12a38703b48d9ce29228f387c864c33906660cec1978e11314e38827a6c511059603647a68e1b00ca651423b83331c420ce4708856f037663b27a6d45532893c1e076862701921454185937905421b12508ce1b03626532098ca1102610d1e0d883469a5b0ba432d94ca9a2f103cc904a119c5a146c68d80ed05be345c508854d0cde387c076934b13ba1b641854a118cb6386423384931c4600f470f93cf1c2a035c508932c9a2f0b7c0768e2d0a36016c68d91032996386470f93cf2696385418586d7229e19bc23384931c46035c01e805d1423506c434c25b1c2d19be2a685bf0aa111c618380d91c3a036c714805b0cde24547128e110ade0c1c06c8e1d01b638a402d866f08e238ac948880780ae4c4a238ce11060e036470e80db1c52016c33789151c4a11e4050809d32b611c4bfa80570c8a38623d1d9351c2919be06c8e1d05b64c4a238c05b019a036c714830701b238748f18e2f122a032c712851508e2102471346658dae0b02238c47923850d1e1e781e2849703b48f141558496055470e80591c4a142471380571c32387c06080b109fe346c12d8e17061634b41568f0721fe13542a7424b8356016c09882df252106ae0558029002e00ac03783071c4e38b42848e250cb21244a7c415580ae6512098ce1d04ba63a470c40ab80b6346c0138021005e06ac71281551c26041c08480ab09fe144428785090a0638bc7158e271c5216b425d86b50e821e8c7e491b30a7902ae1258e2f08e238641a38e2b0042009c0558e152f9e6502055c131049638bc50883471c56199440388691c2202ac07881af2381092e1a38e2b0262199440381551c2606ac71288691c2200841258e1d253638a4337890d1c2919be09883471c56092c70e880710d238442388e190cca02ac0d58e250c963d32125c471328904c640384711c3206ac71288691c2202ac098866f1c5e192c8648e2105ba6502098c80708e238640d58e2510d23844078809d01b2387416f82d9026238bc70d88090c96092a337c80710d2384405580f105d60b947108e1b03764a1a123c24729b511c64348e11035638942b7866f05b6387406c88691c220b9c71081bb05c2386c03280ab08e119be403866f035638944348e1101e211cc93d863f08a6222c8a294d732f9201e0d58e2510d2488a3f5c51f1a2d19be1a38e2b0cca06ac71288691c2200840138e29251e38540d7856f068e38ac0aa8e13035638944348e11015603c48e087eb00ce11b47138e230b5a43f2332c021004e016c06680db0196146471443478cde386440382e710d238440de81ab1c4a15c40aa8e130212041c05580f11a3619948e0806500ce386c71386bb068e1d02332c02d0cc9201e3378e19005a201c06c8e1d05b61996332863f04ad201e71088070356389407888691c2206f42b881551c26041c05591c1142238bc1a7875b0f2628da403c1ab1c4a03c44348e110422202c44788050cde38640de85710156201c8e0994d28a5201e0aa8e130212346c06c8e1d05b6613c31f86648cdf097470e81ab1c4a19bc717864b100e21a470881bd0ae202ac078866500124702403c1ab1c4a21a470880f105b2386c40382109e9b43247108e1f07c24812337c25d1c3a21a470881bd035638942b880ab01e20b7c33791c1142301940338e1b0d72389a238c0f1238105560aa84711c5e21a470881b500c606ac71280ab01e20084013805b05be19bc7a680cb01da28447144f4d88e238bc4348e11036a018c0d58e25015613fc29085270a361fd47138e2b1c52223c204857108de11320aace1d02aa6512238cf4d1c3a03642384f4d9e9a06ac71281551c32192c4348e1105b2386c2b79968a1bb49747134471835611c47124f4d8356389428881551c32192c4348e11036a018c05580f1237e19960d58e2510d238440788021004e016c06680db019638a428c85151c56451c7134155805a055433280d91e9a3872332c6650356))))) (q (q (q (ReplayFast.packedGroup 6 0x91e19d80631c26019470d8007026a38440dd81310156016c12394091c2a0f3c094920d101205cc43691e2848f0994716824728a90cee09a8e11037604c406680b511ba473c41191cb100a0d0c8a3833b1c3a388c13282611c5a385ca7994491c4a18fc2344343826a38440dd8131019a02ac02d8e29281203b470a8e1d23720f3c27b8e1332a6645219dc131016202bc0558d1b228e387470f832f06765e4410e93dc801b04d47088e21037604c406680b704b6097c12e8e171c5a38740768e29055223748e791bf0faa20c4001800d26e201741268e2308e618fc9a48e24855304c40768e29026a38440668065000e386c0949049228a388c3ed9370826b64f4ca0881502620aa471280ab00b604e409a80b7016a64b470c83430c7e192c7179959327e0e9e1ad9114868704c4066825b1c2e03a470a81b126e6388c824892b1c350aa6055805b027204c41548e2928126522154c0ab00b604e409880b71a360d0c71782a91c3a03a40a590c9067a0cc470c96dd0cb2651a1a1c343055238721a1c4870156016c09c8131019a02dc05880af1a3603a40a5833d0662655cb6e84190faa4af4019803500b90aa629580ab00b604e409882ef329603ba0d5c467226104de28a8454826304dcca2813702620ba471781ab32610a8630687ea835704c41748e2f026e64a40d5927f1c49094610e93e6835706ac09882e91c5e04dc7a68e1e835704c41748e2f026e09441308e171c3e4f9c9098e228263015c09b80d900b606ac71491c71c4e019c1508e250a12102413282610262385c70f8e2f28920ccc19c82cb0c7e388470881bb239e472c23b844e854306ac714805700b6145c065802b060e38b4330849126a106ae09b82ef035664bc71641ab826e06ac123c65b326506ae09b82ef00b664e412b8a69299504de70e83431c5a06ac1508e29048e386416d8661026d091e1508e291c3a06ac02c805b09ce091c28385011c5e389c16f806f0195091e32a82a91c360b3403282a11c52036c70e83a7048d195670f8e1d2642550a273c2a91c36085c1668e1f054238a406d8e1d0356032427f85230a4a38ac71784e7330e06f470844e780ca1fcc420927a8553096c95b42a19c3a016c1a18e2d0356145c1548e19054201643f78e1b042e04c471783a706120a14a6d882f23a21fc2154c2db0cc2532a150c3431c5a06ac28b8491026238bc02d80590fde386c337941d097a0e9c3d184d709ce389c711850d080e129c434889483570e9c1a18e2d1c4a06ac15081311c5e0aa432a854d0cde19ac25e85110f46135c2738e271c4611b42538893089d19ae20484051c4e115471146558926388c20284931c4600f42338511089e223c3ee866a88e31b648a642a9900e0d0c71682a1035638942388e2708aa388c2368e25068638b40d582a108e2389c22a8e23080a04c47178511074e113c8e58a5705520c3c7108e1505b2035c508445589261f9a154ce2506860a840988e2f0a2238b40d583a700b6346c12d8a570612385c70f8e21055a0aa43098551041e124c09f8e231c2215bc20281bb32b61152238ce2506860a840988e2f0a220e9c2048477089e221c8e8830f06120b641428e1b042e1fc2150c1ab1c4a0e9c02d8e290542389c32a8e1b00da1fbc9388e19189e01547088471218e0b4c4ee4471835e06ec23846559c4a0e9c71482a11c4e497444687c90caa536c70c465584d20a840d583431c5a016c32a8d2d0d89201e8ff8e1885433894714850301b606ac02d806f24e238644038c4f1c360c3c9458e1f05ba38bc71095430541313e02d95190fdd201e0d5805b00de49c470c8e25074e201c71791070a06036c70f83e11c42550c495d94d10d320c4a6d48078a06036c12d8e171c3e0fc41f08e151c4206c49438e1b0543653441891e08357389406481ab061e499c27f83a706860a8470c99351c2a035c4348e29125638bc2938521100e38ac71391cb00ce50e44eed9371c4124ae16a825b1c2e387c14d83e11c36550c68e90c7244521a6c9a8e1501ae13fc06480c3017a02ac02d92910a2a49e47158e270366019c8e791cb125638449228138900f04c429090dd1c510a86933878d0f120d0c71698f30cb6451c7838e288357032418580c9100e0c3c15082ad1c36385c12d8e191c3e44241f08e1503563882403c0c9061e1e8e68d89dd1c3d11c69658e20874f0d0c71683a7251638bc2388e190c96389431f86a7068638b41d3928b1c5e12442478e230c7e6084714850701b6389cc858407094e658c44a43a788e2386431f83431c5a0e9c999830b1c5e032416182dd05b2192c71293491c4600f435383431c5a119c2488e2901b6141cb8c866ba65a1e8a1d3c4711c3218fc1a18e2d00b60c0c3358e29100e0e9c712805910d2386c03282cd189e38ac29194f50195313e2478e23330665b2434c3431c5a123c02c80ab00b60a6c3f7805308ae504489e43a7868611c470c83030cd638a41428e2d0a060e9c6278e1b053621a2627ce2b01b601941668217326e38840df91b4900f0d0c31f86a71c5919ae31f8e2d00b604c4717864b1c4a145c48a84910056117a238c63f05b611c4714934b231264fa238c63f068638b4a2a8e1b00b619ac71782db299611c47128d1d074e38aa335c2db26660c3c1c686d731e50d0e1a1863f0cd511c616d81372491) (q (ReplayFast.packedGroup 6 0x1d54ad042978da20a5a9cbc6d1272d007e00b801eac232b24b98549f8b7e527aab3d5672d89565e2de9610a9ab1ef4a6a40818102565a639cc5f18e6172c63550c3a1865e3a22ed13108ba13e22ccc6bd0d8614942cc570981c64e02780c0e31e0134b62d68d2ca30f01348c356f581a26362b63c1ed07ed5b0e28584bf0c02410cb9190d0ad570a24c2547e78a2a1f9ab3ec05500d6072487043e783964ffa1eec3dd07ce1e3aaa5c7372a9542d623b8481090e42d2b25c2ef0a561c52b22c2ff0c1558be36e947696ff1edc5bf562b893e4b6424e54ab8d4252aa909c38f24253eb63658facac3b19f4c02558386b25f42ab2c6dd11e25482a8ec74f07364844a8e917e93bb21ac09c49d38f7a17041c789d313b9550e2df92b4aa77053cb63540da81a1d82a87c10d2de953e636e8926a9eb1704c5e54f38dfe0f42a6bc6d9276d531636687caa94f146c335545f878e53aaa29c6a1223d0a4e3668292a1d33b942a6861482fb04440be407780ee43a414c4fe185f63f82a21c6eb26f21b1436b8dbea8731b0c35e942985ca1be245fc6dd117d2b26564857d2e652b2656385771591508eb6196c515c546d603291b4a83b013c221541181d2083a9b8c87324214d9636e9591301e193a117c281045d4ade2e0861ea27708ecb158956972b0d3c1a882e713912e3680f836520652dfe95b87ac86534dc489d8b7f0ae62e748c4867d06120ca25bfd13b26e24d9433e8b7f0d422e4c5ca86c90c462e345cc941d0db641941ca94110e2a180c4ab88eb11ce21ecac183d716ca0ec45b7541d8c461b24a0dc70f282323f44718956971b1d3436e88f12c5a2e3289dd711227550261d892b72cf14dee2989740865308ec19482411b1d44eea048b96865308ec36489090f9644ec473916b0ac60ca44ab5371a6e24dec2c094098ae62e82a01c23b26654fde3db838731154f2636d8705294e1ec29bdc57305fe46245b8537185fe2dbc8c49711172d4d962bf964aa6a71c543e888548fd3010c21887e900f54cce484877911ce216499953478da208f4a2b5333b1a218da990c1d10bed1e661cd8798a627644425d490d8a06243296ac1af03bd3c3618a8f0ca59703a4bfe52bd8eb2179c37a87a8a56f1edc1fd83f92f9e1eaa957c16902de07342d852878a1a65ba93fc04f2bca110a93dc419229549e600d984ca4cf02d4b0e524995060444573524581c6025a91ec04b2619488e3de94c4a4270d5ca2f520d8a1e17fc2b4844d318e16228ffc8870fae1134050805ca3c7145425d51e1890246cebf191df265946a697891a925b946c607a83e8a28f142ca01512d818e510a883c1a5008e068a879c04d0092069a86ec7cb0e3e18d2864c0fb02d5414e07d81c102d5413e0719049808e024a34dd72d1a0d0cee34d833aa03b1794bc24fef8daa54ea238c72d08e1389611d8e2506553ebe317882e9f4f3e9c130825b1f5d3e9e7d4825d1f4d3f961bc8f4e9fc31a5436686dd219a554a7dbc6d704f60e2415f4fad8a621c327a6c6cb2b153d067a0905304b640727a0c25f04c63f92783cf0704c6605c7a086012a1d3d0612f8fe09e0f3c1c7d6901b0c02405a783cf0704b63edc300904e9e0f096c8264e97ac1a28ac1d5810128aa0d52717c7570ed938b62168f409c571dfc27e4e298e9638846684e278722068a712d48f0c71388e02681469c431b24c544e1f8db20adc160878d0d7213e270ec6cb28ed1396272837c9c3700bc00e811a9c332eac2988b889c2f01bc28f942289cf139c74b8e6b050e3a2270ac77d0f160fe2709c5412231384636586c9192d334e66985cb19d92c161c383fa95eb313c5828ae90ae62bd2696c1cd2dc534760e6919a9a370c6c9f84c4f94d25c245714a698b02559252bc7370e7e0d3a508d7750d7d27763de838f27912506bcb834e92571b642a648bf8d9219fc311870d11fe18d244ac291255e0c92434c0f7247921060e985f690631b5c13d86c2905f12cc99d481581625aac075980709f120260738090900f1dcc87947eb8db25daa3e4c73d0e6a0d323d1d7972c8919be28281bf11b919ae17594288cab03ecbfc44f7871e0ff2273c4e720b20a2c7ff44e7851a0a247f744558efe5ea21a1c0df268d0cee8d8912c85531be429086c2826b01a41c58134848f039414f941e82ab15c4788413581165ed2098c4ad01571b549bc405b89be5132006c00d00b6386416382d3059a096c70e8e211c36385c70f83e132a9016e0068131015e016cc958e21059265e48d98e1c801b003409a8e25026202dc0558e1902aa141c2808e2f1c4e105c12f92ed1c5905560988e2901da6502055c1310156385c1a181351c4a14142838e2b1c5e19b44a040ab826202d409a8e2529e638b410e8257015622fc70e41358a0614442878e291c5e055471540ab826202d402d80ed324a38a471785030cda3892006c0ab1c3264ac00640ab826a384409880cd04ba096c70e8e1701da03a47148e15035e091c46e87d50156000c8df4247826a384409880e91c2a06bc15440ab82620334243805c801b388409880b10156003470c833b00ca019c70d8e27044a091c71198071c2e11541a1ce2901da0d0a22ac0ab00ca386c11280671c4e04c405898071c2e451c1a1c2611c39091e19d8007000204d470881bb026203341238e1d01da38a423e945100b9) (ReplayFast.packedGroup 6 0x25763e7952d0f9e25444fd895912c6267c02c805700aa5c844b3895d2a320bfca8f977712d6096ca889515291e4b1a50bc75713f525763e78959133e016402a951905fe25748418f3a92bb1f3c4cf895113f65c844b3951f12d60bfc4b186c90bc65a144ae4025942e009251ac38b2ab128be281844c944b164425d4a038b22054a4fdc7cf06be00824d7c75730091f3e01180150042090c3e7835b018202c402b830f135b1a947f147cf804226b41ad899f135e297c34e82ff0f9e1d2c51249af933e0bfc4d6899f04760f4443988e310a263444ab49ad933e0bfc02b805900aa0e54c508023002a00844d68243018202c4187867d06360c4c1ad899f13f626bc11d83251fee3c9442c856f123228bc8f98a34935f26bc1cd8a6493b30e4404786d9058127463da96d4938346b4a7246378d9208ec31197010c6d030e06180c100b201543c886dd0df227024a9c6cf0c46294a010c9d112a600844e68a0293ab06cc0ef49d18042160401289cd0aee25624e6c05513a100864e68055145e25a40a4802103ee5d0a4e8c14903ee00824e6c05700aa552c525964f222a5d2a4dec9bd2001270679f856f210d26f632590089373188cb57499f939a26e44e8862313822764a92895711d621648f49511133d26e64dc89bd13aa2704b7b89d893f7016402b89e38c4e1bacaea49c193f61e444dc80c30182016402a89c1137a2754b90999513a21be42b4856b13c526f64e08577137966564e089b92e422744345874f2aca273231ac6230cfe18d24fdc79113f55d1e0fc9746b2eb1cfccbd995b85020e0aa04c31b27950dee3a0837b308137d61c383b12d3a5022523cdf5148e4312c76c6bd0d860b94c2056d1a8aa55829ebd6d107a11c8639083270e461ca49eb4ed38986240a71fce3f1da5398e731817902ee3b9a731c00d02ea398abe0c6c92b1f053c9d74e5780d6563a71fce5702f605d471f525b8d2a496a7eacfd50c06432a097c56f32ea04ba373c1bd0ae2656cbe0400bb1da002c3734e4d80c2019c72659938e8266462d4851f083902fe05f812ab31f33fc6708573198d66360a796feb3171444229598987120df2cc3c6951941480e28084c30a72480c03e58ab885a62aa83bc56f20ed62463659890b30b10148e650838ade15ac84151cd8a224732cbbd9770be1660e2b1804508695f7e02284052fbd66063da97d8b2ff1d04cbdc55f32f565f62e08e26b2f715740194e138db2384acbcc1af025165de2fc87b50f55501601f8179280965d628880beb2e3003c21a596da6960324aba596b8c3e071c30a5969b14e50e2cb3c7b529921864a538614968f1dcc5a3596589de4e02cb1c8310a424e7acb0c0490485657610080eeb2b31dc43ba8c02b2af1b3c9d74f5b842e0b341364f1f8f3a17da78dc6d70c5e09e435f4f179e2e06d40d781bb1eb53c5e78b81ad036e3c7a78bcf1b1e2d65561c4827b24c51396088843e870b13941c248a380da228a8e4c0632391654e2b594e4b2a302cc0638550ac7758ec680594b8b92171c63459498762651e1c3837cb28b0d541ab92389fa317fc2fe8fd0b2871eacbe787acad2f019416291ceaaeb03b42a84ad3ad2e2b4a740c06500c23a02449d53511265fb29e3d3c72ae9489e9139590b2831ce439e86729e9713e47a584f297132e2465086d317612e2636886cf171159965e88c83047654c43429664b27f0e441c48b230eea2d64c9ec6c9325d64e611d86951e1964de29094ecb26b1b2c48f53b98eb6178ca6444cb8b8a4ee42655933896602aac98c6f30d7d4e960a693a4b25f1a54a0150f18d9243c2c96c6c928c964ae134836cb25307340b65177a2ee4f0ac92d79b269564862988714b22b1284c88c6eb26f155ae3a4956aa3f70e6c8fd53a5a74a0f4ac7ec5210975095612a8354b1d301a415b58d985d60f2a8ccc78d0f02145c8cc51fb87a647ec8f958c18d961b246515497a92e21cac45c6c90d962f62010c0150042622ac5ece291d9962de364940282fb053c088817cb14f1bbc9bc5707829e5c1ac4dc6cb12e55c1eb839184b0df61bc41352bf80a24afac45c123028d61be40294e4b0c34574c624ee59dca081c30c584d81c6081ac25cae902222a12c14c39b0ee2247c89591db0e3a5e7ac0bc2ff187d60463488f32b01f1b747d657fd83b65e1a5cac73d172945b67b8825d1ed105f68b6817cafdf0444bf757f98d922b6abfbc6bb0e81561e16982cf203d43b61189586a1d343b487457f582ea5e1abf7c1db1cd15fa62619224a55f4abc2db57d1820e05babe2d72d19f55bd60d696f4ad771b34b5d54438c4e510aa53c0eb294d3a5e18f8e96a7d70b1c9f557c3835a5f0a8f0c03d23c15f0628797f4a387037c8e157b5835e04bab16c74f2c5912be25798c0acef0e3cb3b57a98d92618234bc69731355e8e032986ea1db16e487655a9871e56a2a1dc25d287554d62849534af2312fccb854f58f7a53d2238c5bf08e138be1ad8e2ea66b03b499a527380d249ca80cc62720315e06067982e9bff02e46ff53e38a2a4f8aa7ec56929f95dae0ba97e8ae83015cbf7573386ae6042971c79125c5007e015801ea9ab16fca6a559d8f72567295ec7b52579413e0c9904ea0a70614829573180c260a20b8c1c902e15c6607398b6ae23147cbd156c587165ed2a33c6cd28cd23a636788e8ab43))) (q (ReplayFast.packedGroup 6 0x2cdcc9a85571305310e7e68b3491ab2354620cc4d188215dc62148d586e2311c46a8fdd8eb21bacb40991091ab1b2c4b3833b190a235462ccc5b18b22e163a491f691ab10b45c246e991aa1ba25c2c9672b8e44e411e8b849aef2d1c5e74c858f3e315a623c269188e42fc62386d73222259c7a882691fb9311e36b99110d460cec4b38c85188a31345e18c4118922cb462585590d920e443a48623188e35dc92a8df2988f4ad42c08c46990b1b5cc888967190a3d466368c5318de5a0cae34c858dae644464286cb0d460cec21e90831ea13216c9f83911909420e36b991112ce420c86fcc5b18b21d244b391f6a1071b5c2168df9163a1e3c3ce86bd0c4244dc7164f518d961a8c19d896718ae31fc59a83911ea21dec3968e071bf21eac25f98809ea34ad42c08c7486e309a41ca83711ea21d0c3a998370dae644484190bf988a2f0cbe08c48a1071b2c85f8c6d2106314a85fc6cb1f9a40ac841c42d12ce247cae391db25f62f3a7e6c6cb2b1e2f327a8c37105c60e5413489671f9a42fc141822b21be3d4484150dfacc21e0cc884f5185c60a0c317822b06761a8c86f86bd0f063d4286fc7a70f4a35dc70385931c1942fe1ca8fcd12ce1b5cc888fdd210731b46298c6f085a571a7eec6cb1fba40aeac78bc49fbb1b2c4b38559022258d43cf4fcd92ce31145e18c49029e1b249d64f6581ce15321b8c2e306e21e0c36b8f518eb6610258ed0bf2176164c7cc479f98c615dc63f437185c610f41b882832fce08ac3d386eb0f4a1d0c7a84371872a09a44b382790f3e1d0c3d9878f06e22c7459692fb23b664d23cfc43d0f3e1cbc35e87a70dd63d4619d86a31c0e35dc7068df90b2631b4b418c528f3f09e41ca82691ea21ed43cf937912ce3d946228c4d178631046258c490ab20c543a490f09ecb259c365891f23b64bec5e28bcb0b022f427a8c78f06e264fc642cb2f0aee2cc262fc27b2cae20c262ec6bb0705259e3b8896718ba1dc44b38c5f190a21ac56a4c5f8ee2259c62f4f3baf3648b26b8cd7106f24e3a6b8c6d5096620bc36086272601317663d962318b931a69da98730e7635c262fcc690aee31725e4c5270bed259e4b38bc918be1d4c3d9876b06b6508a6bfc7b30ea61d9cc3a86a69aeb23f4b5d4d718b7612cc417983d0b69317e4b38bc918a12f4e00a997b301a00ca5e4c5b90f6a178c4ef8737276a43a23d7c6b10f5d2e066ba95970d6635c2599ca170e812b4e10993ee942f005495849df802a178ca43996713bd27863758a1a93bf178c9d549cd8b764aea4b3c9cd142e259c1e0906492cf1dcc63889e10e2e1d8448c887b0ee62b4c60489df0eea1ddc3b882ff07a2259c1ec49e18ee65b6462f8c70939b1dcc50b89e118e20f044e649e18ee61bac63786db0d0e2f224e6c7730dd631bc3458bd30ee61bcc36d89e118d62b4c6048a171ea202cc0e381cd139a09ec79d8b81061a5c5c17e8d7f03b62cca4e6c773142e0e041c589cd1666076c6fa4f5193c25bf279dc31b142d2f4e3b986eb0db62f4caf58bc918e127863ad87b5142e3cec4f085e726713cee1e186f30f5537d690a96db2d7527863b989e118e21dcc4358aca93c31ed43b989e118bf1a4463649e1802a1dcc5698c0913c2285c38b8761123221ec5e486db0f521eac0e9839501960f4417782fd17021b5c13d9955273e1b04043862d30252f2638b877315a630243bb82ff28192b4e00a8a170e2e1ddc3b987b7070e0ec4c6b8bc915a6178c2f485e71e7631c43ad87ab0db61bac3798c6f01961a1ca0682052aed2b4e3b98ad31e7631c4635857b18bd2b4e5e48a170bd637d41ac8ad29beb00541d898d71bea4fdcb478739284a09fcca44ad386ae2b4a79dc015142e0ec4c6b958297a757ac3b98c710d0e31ba5e4ca170f6e580a5e3d6790e6e16e47a84a9f8bc651f2532c6eb2985297e1db8f6494a7178c3da861894972f1c2bb8bc4942f1dd454f877517a6285c1d38bd0942f1dd45e2877513f715dc5e349cd8eea1dcc5c083891791266600a8d71278a09dccbd496b8c4e1bac35f877d298525a6bdb81a892cf06c4a068a4f05ae141c06f925092c71a9c877495d8ee643d24acc37902d9253600a86d732aa09ec41886c10e7a455c125494781d255e24a1c0ed24e124f6bbf81388043189c36b86c51b7e57ca00ac01523120082060c67f133102c63de820307f50166348988880af12fc2ca40558c023a7a011c6d70d7d0056ae180210f7a17ec06080b100ae015400a8023129a25641ab896300b20c2c11f8943127a0bec11a81fd09ee3c947d3839507563f34419894680b300844ac835700b2015c02a95090dae4534399872d0e5e0d541ca83e1076e3f8c352896921be25aa4acc0210f7a25644ae838d12ce267e36b878e92cf27344a689638b8224f24aec0c10162015c00a8023061608fca86495980ae0154399872d06a125364a6802106ae258c7108968929b008402b8055139a2534118950506960eac4b4894712d6254634e9488929b05cc02b98e70cfa273401080552a0a0d2c1d58969128e25aca6691908f9f3bd412d8eee818713347ee826120550096792825b1e5500864fd87cf12ba0e540128a1700426012012c94d2d6e0092010c7cf004225444fd895d072a25644b1899f0cfa1d94350951912ce1b2417f8623018625ac3d586db2835) (q (ReplayFast.packedGroup 6 0x1e143a044f58876023427a55d1878e032aae1c3bd077e032aacbc34d06a20ef49a2558f881e59baac1c5f7039a16daabcc2b932c20af2abbc5cb173948f6279923d09f15566028849895ef2bdc2bd8b06aa5b145c93d4eb19d620a62a92c1d30195471695e91f528fa17a455991c50195546695e91f527095456a3e8527216d544629382df0195542618d83ab2ba2583252fc35714bd4eb621c84f280ef1b4c03b53858f6a4eb45599384960b0eac58255058b72187c30c85e5156553c62bb8ae4948347a45209210a1eb1ed487a54d38d9661e2a66c35713a5531e2f48ab2a9831ed42e08b85275a2aca2f0c5e1096e16c2a5ed79706a9094e12997ba8def1bdc37a80caa7130edc9c454a7876a032aa47c3892fc9521e07d811ca89708c4b1b5443875a3f72597c5c3165d22de2ac88b72309315ec7a8c56a85716fc30f542589721af2630cc730b921744630541b8722504e04785c303494ffe2e4912aa7ef1ef40fe84f693a707f4a4089d329e94fbe37686ef01954f7637694f10a3a4de25becb7d26f14f1615e913332c14ece1d883870eb651f485b967f14554eb62f498cca757531c2cd53898eb60d5c5bf5385af8e032a87ad0f50f51443605a910ca6bf02dc063820698931b2c3648c48a67305647e6496992d2069a98ec7ad2d361eaa958d19b30854a869ec861ea5370e2c18d83c12e2e5c4cb7e52918a7a2e12947d64b282d4956118810d2359494611e8f0ca3eb0f1ccc051c78ea643d4ab94835896620d28d6ca0f2c32276219fc391067d2f1e95082b8883f5e5cc114021883e00823cfcbc70eb65834a3e8e970bd205aa010cc5100421e7c8d69610a38b081430f51ad84060d5cb474bc78bc62f1a5c2c5c11709461e3a591f6802b0054cba48a3802a228a72bc0151cad44de00a997ea2530054cbd50f5802a659a878c015230d43a600a99428b3300542cc50e1802a529a1f3c01507cd274e00a89d296ff00545bf4e17802a385a314c0150c5104d600a8134a1bf00548e350c1802a4f7285fc015300d092e00a824a8cd7005433550bb802a62c285cc0152e0942ce00a969ea1070054bc15063802a6262815c01530a9406600a97d29fbb0054b564fcd802a5f6a1ddc01507753e6600a97ce9ea30054b6241e7802a079a6bbc0152f250eb600a83ac8a7b005429e4d15802a5de2655c01529a5150e00a8542990b0054b4a4c77802a52f23f7c0150fdd31c600a942498df00549ff4c65802a504a62dc0152855316600a9388989b00549d94c4b802a4e12623c015251d310e00a91289787005498e4b37802a4a6a598c0152521032e00a80ca956700548704033802a00ca46ac6d117851e7e46a8b31166e2cc43cf886b15652cc62658c43166131160ed952698871e7c60586c921de1a9c62083950dd64192620c96723052f3e1c48bce981721ac5674b818bc62e02603c42d15892f4650b939e979f09ecabe479f89961e7a5e1c23d09c92e1600a87b52e512df6898867a8043008446a4b37980e302a598d6ef18e92c769af85b480432c740108b310bc60e9cab34b319afe2c72597c015011e283ca0b9369238a069a596c3d104d20bbca594b1d98a200844efc5b90eb6277a092c6d90249292e0fb982493f7189cbe64983818a02cc185973292c71b54c4a48d58996315a010c41f004120d636a9910883f107c265c6c912ce64ba20fc3a7159d0dc61ca8f548043008462b8e2118b50cfe36c808f057d00860108cab18e100863cf86c924b61564010879f067e1b544b3875b0ef221941b8841f1906189cc8886eb0d7e1284134895d0b8a1ec41ca92fa883f259c48488e72aaa47dc2b18d1486e318fcb32896723e90d9e038819e867f292c5e8402180420d9c4b187530e8661d43138f4f039a4fc43a04021867e1cc439b873b0e7e0d9c3d98371083e61d437599112886008420c85232b41107e4b1836786ce1aacc3f90192202510a1b3c9670676235419d86cb06ce437a1b8c737083a664499c4367990a10b44b395c7190615dc632433f86ce1e241b8841f0c4e6444880833e883f258c1b8c3670f0a1dfc3c483710eb2189c37599110f564404c43437192ce0cec46a833b06ce1b2c86f86a3067610f44b3879f085a3e6420f842d13f6053c4c18370883f571c6374371966e17042a48c770a6242f21b3c36722020dc43d996a50976107ca60833f8e861d4c3a086eb2be60cfc832437198820d9c88083710d5661fa1b8c36712ce3d4419d86cb12ce31642ac86cb0942259c642842d11ee260c63b87b5124a257445084ca86cf0dc4374896306cd155e378957286cf0dc437489670aae0cec1b38c4d16fa312c3668b8486cf1ba421e896706ce3d42374c6270dd61b121b3c6cb12ce0cec3518c8518b21e444b38559085a418c58e8f992176128c4fd836506ce42cc3d386c52182188431682d1106a5e2485c86490dd260c24fdc9fb17a1155e4b386d732221b0419d855711ab31346248c4b0e921b248fb455792ce3d4436586a3067610f44b3855718b210b48318b1d1f321e9c85983651aed155e19d896718fe2e1463e437184d20dc47ee88d50e861ecc3a990652bd6512c37986b10d6e1714141878f0e820e441898557188a2f0c62497c11659155e4b38f510d96310c2ab902b0ab210b44c189672a762f3a4c1c9672b8d155e4b38b31165e) (ReplayFast.packedGroup 6 0x2df2ce4c2ff339163e6c1098f8a81b1b34a0658f9b1f21b02ce8c6951761673e5fc8be50ae62fb2378c6f30de2032ace6c68b1a05672e34a8cc68623012418857d98d96326a1dcc7b707725f62ce4c2fb16f1671e36586c91821671634a8bfc8b4316848a759c39566187a3cec4b30b764e3c2da873b0f3a3fba4a9c42d12a5575e3b9877516cd2d5e5ab8b410ae62d32a06c2fb281916862d095d6b32715048f14a658eb21b5c3138a6533266442cd6c6c93359670605a8550ad931b34b644aa78ee61dd455359bf8a7a4492cdec55912b95be6b7c87caae6b5cd4b1545b385d616ca392d5a31a1918ee4928909116a239c31d87250c46159466559bb99ca332c2b98d02b37307143d647b18506458c06280c90de665dc3d859a58d7e1b0431684ba958b2b445624e8f882a3a3a56ccad906fd6466c8c99a48b67579cbde85b2a84b621c0368a17284a00cacdbc74b0e92337acdac6230c9d66ce2939438af9b5f3427959b18d921b345b455ffabfe66be2bb858117cd66b63668ba88f5f1ebc1be59ab8daa550acd4c6cd0d922dd2cd3c6cf0ef1669665186d3176533ee3b8877319f5668e80e80cab343189c9fe8dbf0ce566560769994989b1efc62681a4b33f12b4294599d811a00caccdc6cd0d922ec2603cac7180e2b3acccc4930c3d44f6317913cb32f58dc58e5995af360c328ccd19908c566066bb9124b2ff1b343648a94acf34d54b3c55f5abea13ea89eca17227a01b4c43597b961e1b74588572d816a02dc37c513d942e1adc35680bb22791f4e3b887d299a7334cb964cbb8ee21dcc65d5975882e115ca1c596b8d96323acb3c6d52676626435e594f8a821b5488c59498d961b2465059458f721daabfcc6cb2ff1650e3b9877517e163d63b9877517dd487e90f8cf4942b27fc50a519d8dba467289ec62d310e44f437c58d989624ceac6ac51f0d815a8eb5185b2af8b1dd45ff4cf98d9a1b2c3648b8699a7334c67c85c719cd5cb66698d048d375cb434d97c50b8e33a2c40d88131994b3e96792a2b1036204221454d8a321532c66c48b31996346a769438b19b120424390bc9cb34fbc4fd4ac5958a14c45664e3f9c7e096c72c4ad9af2e0d2a568c5350a5e2b62546cacf15aa2b447f08a8c8883014422058b1a06e11cc81d58a185521afa25ac4b50d795f2e07497cab1330b941415895b10e440c154862d2279621e35f86c100de285ac24c04f30910a2e7ec8e6f0516407aaa8c4772aa1620620792a2b0bf02d4062820898e7452c85a4c6198c231ccca58c7aa6df00e401b800c948f035c0f14485890a291a806c48108ee4dbc130900cb0ab338467985d11a19613e98494212ae56136075854eb07b65acc265823b0463062647cc8f0aee321ac11c577184960361e093b88c5318a484157f5af625fd48c258078d9e562abf3c6cd23ed4f261ca93c8afcb1d8486ec9111226238c86e546d80da01a4a36563d8b8a58f2529c5b914a55f6e3928564afa71dd48fb57c780da01a415f4bdd88425f1a5e2ccc90aee338a2becbc50afa2f72be7c0db00b95c4eb898c56af9b608424b57c784624a3abe0cadb29a62beabdfc2ff24215eee026923096e30bec5b857b7941e5ebe4ec8947067d5e4eadb8ab6af1309747de5783a82e35dc3f5528fa51e2762af8c0df2cf5528e54095f1157d4cfe067933e8bcb16e42f24999a9462662ba3c38d2e8d501606a9404aacb1d34ab256ab819e5aaa004c0a500114c5e06f931683c3037c0f0490d81ae24324acc1cb12b118d63648634949717045254c5f8712317ab4ec413224d12be2dd84ae9903008464056818f6a5a02726c0631c9954ee3ba953a902b021440a50bb80d242ea478c69511e14cfe021933e919f06e44674f6d80723db2ab2c6952ac900260518008a9170374ca7434383660d0a98bc503262d07860d981e0a1671dd4a454fddb1aa42ca59ed69d1fb92cee59e858116755dfe55185771549529662681a295af10ac2148ad698cb246443d89170fa20bf4a5296ba878b187c57a43c3878a0f0c632577983fa1704bdf80fb30855dde3f7837cae971df43c082b886230aac18857438ab61744a9d51fd8f7a47f2b99c7bd0406527ab94c203029558ee0a580f9029157b6af6963aae2f0574019561583a2073c3d655df893a127c22c84449eaf05947ab85b50e7e5e827abc1650b6d3b56bd785f09cb33b54c2f8e591ead56e6b0a95de99a7334c2e495b88bcb07c42f25443870e510ab47d68f05714e0e3a3879682c744a40b19382ae2715f42c18caeae0b18a43394d1baf2e346c1aa56fdb1f24c2c3d456ada8aa5ab2b7bc08709f15bbe3ad834d328a51f2b6dcfcd040a0e341fe56d9820a0d3ab6ac049009a06a20f3c1e703514e169c285e721e95b16a248354a2cb17043de9164ad6f44a42d8466b8cd60d52b58c0ff2ec55abe3c4877d0c3d5ab612b82db05715a7e05a80c90a9d5a6e3af8c508bcb179430d4a11a8aa2842affcbdd0af62f8259ed5ff16795a560e598d8ad1f582c15e568585b6613ab41c0b7018e0832870d0e102895a063ad83c90bd21eb2a78d4f115e159fe573857715e559e6b1b8f4aaccb2c0c2c08ae4acc316e43c74a5794ae2722b1dd63b19d5595ebf386c0ac971e3495754ff871e53fab1bc0b32d6158d602581a8ac47051419a814aac330bbcabc55d58b62)))) (q (q (ReplayFast.packedGroup 6 0xc0aa7ac4210c713ad673c864b1d695296368823d21d50f0e36a838904f63edc046808718d201a46428b3d2bf60f0c37884ad0d813c361188f0ca7930a0459e44af8c4e1b542dd8901279212cc25798a7015620bc13c803302c64fbc2a196f6a90b23cca2b823d2bad51de13980caa793023421d94b898bf1b6c50d4901896620c462f873b12014ee63b892c296cb62245b24d719fde4ed436d976c9a371b6c13493fc991f09ec1ea4c65925a3884647492d9c4256e471093b90d3a1b2c7d693c91a361d2c3b091f70ee61dd46b887b50eb624b4c7a908318ca2e92496ce21301a24b268dc69d1a354f2634e958b16922d6c3a591f70ee61dd45a8980d164108be190822e9a37346c0888caea7730c0c7109822a767244448c885110ba21ecbfa48d9a8ee23649e452b18ee25f12841c31b1e1935c6ac58d7119911b7e3da90828c9f1b7c32750bb8f6a1d6c9c280b521075a043ad86f10f5253ac2f395d0a0c710b42b24fad90e621d4ab488f29e1b19d48c780d28c67044419586332a6d368631390828e335f9438c871728dd301e9c084968897188c2254acf95b62b942138ace95af2b5c6034d718222346eaaa87170e463b324b1c75912c5322e3da97d4845f18bc11741638032058a597c391165d17963de85e498d318b4c6c40c18d9203025ebc5c129492f4e05796da83cf5a4c0f348158b8620520b1c0b902c52eb61db96ee96ff4eccb064b398eea571a58dd9ff17a524066b88c688d531b24c9c4303860661ec354479faa2a5204b408caa8d530c0c85b890105be545434e879f071e1d7c35486d71636418c0f48c5900da0afa58dc7b7076e484ca3f99ef15e91aa61818901216e0b7c1db869d0f3e51f43ad838f0616516492b80e516fe1aa458d92b122a92c6e3db83b724261d6c1c7831b2c1a5af468d46a986060edc34e879f071e240485b82df0616039407681f90f6e484ca3e875f0b7a53fc0d2815f0d4a5794bb197350d51240618190b70dd60c0c34e879f076e1edcb3b90b709ee07a43af86a533ba1bc23cfce21060642dc36d879f071a2c6c98f8b3917ae1c5c48082ef29262eb25ebc76123ee245c3ba87d117ea3eb45ec4b3993e61b2c9c48ada963751f42e29515216e0edc3db968127722c6c59c98f523ee1c6c3a58e2917d254ec5a44b3993e667ba58dcf5d14565b6c451479f8f3e33e4c54479f86061e7c85b8bd719f21b6c58d87171672242485987d1237608d47d68b8696371d7c58d86eb0d492c6e67c97d316352f5e1c398db175b4e24b324b3996d22a8617d89008f3f0c0c3cf8aa096372da411a8da129092a8667c83b727722744c7a99e88f3f0c0c1d8879f13a31bac4e8492d97c617862bb8be886071a7471083030bc234042c08cc88bc30c0c58d98c10bc22ffc3ba8315199225cc2bb913516b6043cb9e45e186063c3458643038bc20c0c4969807191616045eb492d860642ea2f0cb1b16721b5c0698fb72b5201a40448b8b075a658c39e8a1702ba4f2a181cbad060653d4c03869715410c0e59c91f312262c6c36b973d2b521cc4a7a892d06065f04a4085c10bc2668aa7ad4cd16712eb658d8b3929025cf4399872f17592f5e34b8bd6a67320c4cb184baa1771d1c3b891f72fb21b2c2c08c8696732ce498f8b1a96731dc4c5b91f312222144ac586cb16722f64beb8c869e1b1ef41018b0499171a5c5ea4bad8dae56a40698fb732c642ec5c54b0586ae2c125ccd7a10bed2e2e13d8c5f319e523c2909338925b4fdc1ca892d0b8a53d25b6c6d704f64e7c8ab93ef31412c6ed029a090d3a2c6cc448b8a96371a7458d988917592c6e58d991904761a743de98890d3a2e642168f0d16da0eac9098a9a9637646458d8c8b0aee325258dc23b0d3a62245cc8b1b085a445e0889116b40f1c74d0388fcb41368145e25a0790a259cad02c69d34092eb65d685811731648617d9920b40b33e4ac55641a99e643cb208910b407367c12d8db8b4030bac1fe59ff80d601bc2da4af9871e544a2bec57d0aee2be2b5bc38b2af935de6bb96b6b3fb455445157a581125e92a5ec31b297a0dfacf1d9e32d5967ee1c599f98636057408b813321c6042a901c0d5240558d608c9634945b1d2c3a48a2caec317dc4209760ada31d6c1c483c12da255f2cf4d1f70e961d245a599e9196167de98099910d79465e0649196972b1cec5ca577994565834a2a9778b3eb048c0a55779ab9e0d2ababd75724720d2a958c1fd0b825de495859f3849e6282cf8c75d06360eacb0695610e82196c2d786bcb3df1ef41db90b72a2a5a04b6d86f0b3db0edc3ad8b7e87ff5f2c1ff59eb89261852cf4c1112aa9679e3659920963b12cc7f785bb106250e429380c7163967963c682c0aad31c5cab44f4b89663fbca1c972d0a363d2acf1d455049e2f1acf0c083011250969f7942484fb09f4a2156bda8aa5af2cefc7bd2cc1430e0de90c296c71b343658b62890b121424c8020b3bb02e405780bb017a532c7f159d38a8613f24b1c62712c6674a8bdc6cd333666b4364917ab3b71b245d747cd942e02bc3e659d9815e02ec3e6580b8cb6602acebc5430939674e31399d30e8113362668f6eb19301b403480af01766322ceac53d337e3164a1559d392d66644374535187925742639cc7300414ca6b4f934a8d531aa4010932926a263340104b7d8c4e) (q (ReplayFast.packedGroup 6 0x136c1fe8247166213e4632984b1a8235446a9800d34b6130cb9344db823e1e0c074901918b213e4632984b1a8209846a343ff83fe2c120c4d60d063606242d185a50b4e0ffc3ae86272ba90ffe3c2931f03125c345bf85b9070e1dfc4e683ab0f1228ac140831b2312684426d8357160a1f241ff44db8d4a614c120811f18ca612c7798d590c76696a0c4c77f07560e1cb0684db03120ff498f87890f0a459493490f7288246240ae92132b560c6cb108e970eba189c3a0841d26f25c3c32d9648ae1f0eac1c3877f2c1a56acb878f418cda127274bd60d0efe0eac1c3818907fa49a48c48a8d8d4a58aa4d6d97b1e81136e1c383ab2c1a4c7c3bf95ab0f0a1e24515827f063663945bf977902d6435c1ab8019005e368474b8735135a0c2c93480ed2872119425d84db216a125c54649ad870e0eacb06931f0efe56ac0b587850636639486b8019005e3684515828134224e1c8c489acab57495cad55a5b846a2ec29d4d3a927755b3636696ccac731de4b1c91f6a2fb45f48c2555faabe1e62319c8b110a218cc4795a5986ae0e1cb5e5a5784620c0ab5ec31b2d7a52f2d2ac395316d318e4b3993d18c54ce6ab49338ae4708ecb915a078da21a54b664d75a68e35d2a06c6cd281a681cb665a5384760a4c423c84722d62394b39872712ad694617f9a50a023121c8085a5185f62dd2d27c4771fed6936c1d90fd0c29692e43d885910ca5fd2d24c38904f64c8ad23c75706bd69169b7805c96af172ca8e4b3b96762d5a57bcaf7162142fe3a09133020e42fad21c0670a12473aa94c7e3239654a42344e2b8efa38aad20c23b046a2dd2c39c235172557b6034806f09f1487e90f95ed19c55be636496f8963b16ec36a8b1d1e95346e5508d1b21d5619e9e5873d10615c8e17f8a40a24b24e43cc4fab83aa5e1a5c0c7b517013d5e1c585bd0daa12cc7d598731eae1cc439d90ff224934f62168d3ca2f368f4b919042856b01248bc9867056a43fad1fc29b04814416263910508d1508632c9420b3e75154cf98a10b47b140425f90d0b4770ddc9f85a3990fa410aa50c0652941493640088850ae2143c9265a37807a0174c5a80d71f6968d6b5c9132a43f57b490f4f2385f60bfc5454025804a38d4130825d1e4568ce20c96fc804b38d42b78024b463125c30a85232db92ae655c8aeeb45f57ac83285e90de168b613a82be96e30bfc5b8526181924982d05c1a93416069ad15d411018a4812d14d4e30975689ebac95ccb44b0b748324ed79cc611cc76b59458eae6512d11c5130a224272984d30928421ea2d10c51b0df15d5e3ad83b72eae51f2d0fc5bd2d45589e39b9626b43b40dc287903cb4371a744934b3382162ccad0cd3bf24360af2d0bc9d315e966366868725331a2ff22fac51f0be9685610b82cd2369251e15f89470581516e086991e9cc7398c7af8e6328b63b62d09d78d2eea4192d08d4552f1a0df2d07c525180d68362dd8124b4170704a084117822e08329b2c74d26c968263a19a08adb35b643a055d1aba2505ad04c7b321f1629688e92c8ad671dc448487d1314a2e84672868b2d656296c5299bab40b16a42f852af8b7612cc95759ff829a312a550c6cd154167e628e8598b3df1dc43b98cf4b3d308745084941863625041bf56b385f65aca4e4c9c904ad2d6ecf48b5a93935ae44e459e982223322cd9c7c92f356256bcd9894b3471b5c25c96631635496e184925b0d563ffacbac6851a1d6506665811116b95de6bbc875d2a1164e63b899199a0e33a42b98cceaa771714a9d58ad871a67b28d1d23b234651241a780c5027157d6afa8548ae5705ec14c4a578eae1d0c52b834aac5f450c20f4e19829e0daa31dc6c90c765cac33f8e19047a58bc5db463b8d9257dc31d98ad085a4562c46d2e322fd58a6a8a85f128f9589e39d873f311916ceb1496270696552c2d99940b1d31b24c5258d9871e07d4ad458b7863619d2b17c7712c5d62963a886dd3149629e898845d09f562962e587d29c3308dc70c586d995210b466755618eb65582c06d3b51fde20bc9c79637039a228abf2c5eb0195458636a93b50966598a404c4b322c252e4cb3801b101158f62569656830715042df86d509e6653c250807112ba58f40c157d58daa12cc8b0853b28721cec9c793b5039a4d52be9d3ef27f9442e186910b31490ab636c82ad18c95f1613c8b1aaf8301b403482bc84ef09dcc3657a18d921c52bb6c08d0876384ab9dd54f26215cd624984faadf7627c36186ed083946763b8919caac30f04ab056f780da63a2b77c6d5096210e4c8655fb8716170cafd541d88865074b7d56db90a22174a8755998b86022cacc55d1811e0e442e18a0f2ba20692acac5c301165652b49d3ef0261449636a91250d7a4cec04288a2accb05741c15663b3661af25e4c4b1006513f604783910daa170cbd7833f13b2283c0d2827504f24d2c07d830f2932538427e479d8f3a2f22b07c15d310d2f261c58fab0e762f223cec6d50b860e2c3ce960f1f5557eead499f92b5d1e760b0879c963716f4a8d8b1aabef1f2cb3195f6abaf1164cba54c38bd61bd4a6155d181f65d8aae3d56921e12e2e5c59954ab5f3efc9fe8281006556a608c96fa9f5712cc7d54bc98b8612cc7f798731eae2f22ab4c0312b5d5556b9d83acaa1f4614a87836aa7934f247a854ff8482) (ReplayFast.packedGroup 6 0x64aca594bb5a30a213c8ed831507220cfc4ec826905de0dbcada814d03aa504a2afc15f0abe4e3a5c0c7572ea12d76b798324966f1b5c1c882c1258a0224be2410ba6be499c72b929902152cc663788a332ed2c3e2e187eb166e16c22f1c75b0e810e1e083964c8163178c5ae8ccb01620e1c6008d0933761b24ca0881b0e42108421592411906384c0388181029a5022535c395029a5402058c5e316ba2ed466599410162235468440b1816230ec2f18b5d0ee21dcc3918d0f19ee0c9c428887314d607540ed8a531a0529ae0589215187529460b094088bc7178c6654999a9d25c4436045e38bc6340c2b98ce48bc7334c1c38c010bc60e541c58a511a1e0c6c1bf814d133233dc3b9891f22ea597c598859694a30e1c600838b14d61ed4672831b0eb6411c6658b0f0aea53046414999872a0e1c51a8c008bc702c461d85c1070e30041c58d4d19ee05845c08f55176a350465286cb249e07545289107021a266489a871d0b8a178c8958d0e97030e1c60087711702343a6a6c773016230ec6a08ca51a121b3c8c14d41816230ec7aa8bb519a6493c87d877903aa0bbc42c8a0f2b1a27625bfc7750d9664d4927877923b607545bf4cfb872a1eb43d585c50db646041e78710943f1dfc3be83910106287cc8f4b2d99f604348c2884f10a2476c4398b2d25f533ee2e1808f0722283c0d381d52749334e3648d0897930e44962436b8736023c5e4887310a221748c295db06d52f26bc3921103aa0bbca0989d9029a43b25bfc8592a1d2cc62e88ce4960b1b642a195952f052bdec29946e95bf22d4bed43878eea64f468440b19a1202c460082938d9208ec85940b181620d5c58740b1945651541c383ab052602c4cdd4ad981ae4b82534d31927dd26e63dc86150b7e185c0ea91890eae1d9ca10843d216a259c624964512ce64f460649ada59e63324a0c65b05d2512239bc5690e6d20ee56f8531160d1cde23594fd111622f42c646818b5a604a2d2c5192a49136e3a489b90d010fce032932a8697209440780f702a60cf62c885ee83ff666c3e94189994a54846544165acc616c2029c1ff0d3a0e1c0298189263e0eac8c486a504820c0c36a81651b3e401c95d922306ae1edcb5e869d0e6e1cd43a291610ec217bc488901b11c6334c963921e82cb07fc98f824106061b548c480530d4a0e1c5158281063668440c483ab07e6488c0b2834b06ae29a48dd4165870e06240ff931f04820c0c8c480530d4a0fcc95d87b70daa28ac140831b31ca58341d5810109b61cdc39a833d22c25e5cbbc816531b22f2226dd60d03920404029838714560a0418d9a112c910fce0ff869d070e28ac140831b00a66844d0141ff80a64c7c8c481ff30a61a9412082051b3d07fe0c4918903fe0fcc9118af487e70eac029838714560a0418d9a1103fe0a4cd2c875b263e462435882410d4a26b2149c3ab070e0c6c56c41ff945609fc18d98e5263e0eac1ab898307e60594149980907ee5de40ff84b701950a4e1c3831b31ca4e241d5835701624c7c515827f07e6059402998210d720a04d0887c923120c2cbe5926901da136cb8695fb31a20a4a26dca2b04fe4c7c18d98e507e60eac1c3828100a668441ab87c905de4e240589189031209a4bbc8f4b1712136c118993921d62edcb598baa89b71a94c7343f386ae0eac2d2416587560e1c51582810636014cd0883570f925da4c72938903124c7cb3194390b6249a4c04977880a728ac13f831b263e58341d5838723121d74313805302ca0d5ca8480b124260574c04877b061603b43a085611d1e1064149c49718a105960c48a2b04fe0c6cc72931f2c1a0eac1c3918902ca0a4c1f987830ef64de4ad582410dda4fbc181883b07fa59dc26d483b848e0ffe07684f887e74c7c3ae82930d3a0594029987b03120eac1c3824106061b5405592bb244617bca5e89410cb60fcc576901b04c2422a149d18930f6014c67d8a2b04d24c7cccd8779109a08141498a9882cb014cc3d8189145609fc134831b31ca4c7cb0683ab070e462435983ff06162bdc3c795ab07fa032c82982412d260c0c0b293f710752bdeb06831b0c4e1d743bd87410212538c0298560907733ec5c494af040a18ee17d90ea87ff28acc3d86b300a6189c3ae818905020c6c98f960d07560e1c05980b707fe1dec3a094e3083a435c09a81f9224e3c721ffca2b0d7258341d5838723121e3c120863b10760ffa31dc0b7070e0574b3b81f9048e03b40d495e502425d8c98943ff816e02cc0b590c9005e12eca6a81650d3a059457b877123e659046a641658482612c31d40538c4e1d74515827f0636639498f960d23125c340b28053096612dc2d780cb0e8209043bd8c6507fe612c08f863b9a82081611d9a5a80a728ac13f931f0756014c1ab82050b4b1df470a83ff061508168c48053070e0eac1ab80b10eba0c6c31398e50b4a58340b381652c921cc49bc99f127de19b40ff83f70496127462840538eba58340b381650b4a592418d98e514560a04894970d0c3a1cc40c4827f263e0eac1c3918900a61ef457a40538c4e047c3c792bb0d62090431d9245040a5d041048053087a67acc0a4205840a2bd231dc3fd06160f1607683c48b4b58340b2875d0636189cb868189145609fcc72931f07560e1c8c485b10e821e0c3bd824126f261c49f783ff023e))) (q (q (ReplayFast.packedGroup 6 0x3ec467b903b0c06039481180a71ab210843319a370fba22b43829a3d208240e420b91311a074c2c32c849e925f411c81a8d03015e02dc05380b5125e3ec463890231ab233dc81d9781244a1f54144887d203e1c1482086b92f2240e2823cd03015e02dc05380b5125e3ec46389023203735649128285051a0a247ec901f00a248c26abc5012071340e25e80a719ee40ec2619039098e40d420880af016e02d44978fb118e253eca86492f806e029c6ac8cf72076180c99687d70fb61f743f08829115a5bd47b58d57206a340c25e84c3125d340e6ac8cf720760334059934300f614e477b85011a05355e01b8d59265a1f7445687d70fc233dc81d8603014e02cc26392f9347a4d0c6ab4fdb9aa23bda70ec1770b22384e8648f6a9a1f3dac497d83f2071198e0718fb101ca408c67b903b206e140c6ac80cd007a4dcc02e863f0faa1f6443e870520824c0481981b1329a5e44687901e8bc71c2c81140a799ee40ec81e85fd014d0bc6385903e814f33dc81d903d1ab2029c81b85e31cde24bc7d880e9204600dc33190391c3a0bc4901466381d2408c3318cf7207614146ac80cd1c2614e445387e11a82240a709c0e9204633dc81d8d59097a131c35c9035203e3f6c709883c9fb710447a5d39129f63f62756d3271e5924be0308cf72076141406681b3125e38548e74d0f8d7240e2497c1b30cc61b6c67b903b0a0a356406680b71b56385445488d10a7212f426184c9098e40e481a94ed0d721644ac385dd2e36176a331ccf7207614146ac80cd0cc640e420484c3125d198e8208663204603a46878663204603a47d881b319ee40ec2828d59019a02dc37086e5220a40d470a88a911a214e42ee84bd0b2253b270acd591c271f64bc04d0f9f62018467b8e132075198e67b87052075178e0539037207a178c3314d098e0a4102331d03919ee40ec81e88d30cc640d2469da3d114e2224bc84663a07210240718fb1036603948118cf7207614146ac80cd0cc6407c7ed96968cc7012c07292332a19178e0718fb1036603948118cf72076141406685e30fb25a5c38286628bc7038c7d881b301ca408c67b903b0a0a0334684870520821ae480f969711a6472c2f148d381c63ec46ac80052659178e6ac8cf7207603948118705208214140668539097a1ad40718fb1036602dc6d4890b0c7e1ae4b96901f0f225e8c46985dd0b2210742f14d0981c63ec467b903b1ab2033474b80e51a1d029e81e8d091d5a40e40538e6f01ca385481140a7a07a029c6844d0fa0460b2c16286639a1e4102053cead2072385481180e91d5a40e40538cf7207614146ac80cd1b523ec47a587d50fb61f744668829115a14e425e91010b22177437298212082198c2d797e3200f05dc7b54f4b9ab25e02756ccf7207614146ac8e8f1152229c3ec88891d5a408c0728ef3af0239ba756c2cb05de5dbc8208cf72076345cbc890349d1f356467b903b019a14e426184bf1cde40d4072902305963a3a684ccf7207640f46848e6f01ca038c8118ead0e0a1c2c70a9041207e40e468b9a3d20693ab67d88cf7207635640668e97915222943ec83430002017270accf720761c143859041287e40fa684ccf7207640f42828d59019a01846848f2d037a23743fa88a510de14e425e84c3207244042c8856b0bb534260308cf7207640f428280cd016e02d40578e151f6265cc8118e97239219bc7b58d0920653a3e38590411a2e40fa684c101006e408c6ac8cf720760334a1d97810fae1f8468487051d1d3a5e6ac8cf72076033445285390e0a50ec747c4c72082345c81a4e1d806e408c0308cf7207614146ac80cd016a130c9018539050a0a24452950d203e472433794191ed60de48194e1580c233dc81d903d1c270d0c6ac80cd0faa60ba6acccf7207602dc233847b08de40d497290369aaf3bdc681cd51207133de06680e71cde00dc67b90411a06354c02e4d0399ee41046818d538902122c23b9035207e345c81b4d5182e605dc7b580fb1d59340e076902301ce39bc67b90411a0635346d5976f0a5619f470e4d4da44a35061448d0f8d72407a681d0391a1e340c81b4d0f8faa221467b904101ce39bc03080eb1f6203b481185092fda60c4a4585690c7e40cc980903c9a0740e43eb87e119ee41040738e6f01da408ca1d8d17206a0bec9bb4cf799ee40d407690230596039c737803700c203ac7d880cd09024cb43ea8d03207a144c0d988dc9a07033407680e71cde03ac7d88cf7206a00dc240932d2a1a1f5c3f090231a063dac0bb96ab00f246c480f82852f763bda681c7d70fc21f5467b903501da408c16580e71cde00dc03080eb1f620334681948b11ba40cc0d78f2d0202342426290390b5a1fe40b881732d560de480f4d0980fa01ec1448173285e407a681c0b3016a02bc288850d206e40e4a6e85ad0a7a455267bc0ed20460b2c0738e6f006e01840758fb1019a36a4c1990370a2211dc99687d52916237481981b3035a06bc81e8f6b1e5a543408080af06820d2486091330b565ae2672c82301b2180c669c2ff03c5332e6ab878e994b1d0c3d990f6961f1d6caf58355170248e22afc08f2972157c25986d91fde3c6c360873b0e7a1cbc39a8275271e2c3c86086649907069c134939c98771cbc7f74c01872247cc8fd839b122224640ea885d10f6504c1e882ef029a) (ReplayFast.packedGroup 6 0x159481a80010bfe1cdc81b91312072101c285803d0902035c02e8c610faa164443e96c3094a40ec25e92ea8acb3a3c81b8565207a15a4769456598a24454a118e8f206e108408685c5208e40ec2378c630ade15b42b38f2d01b604ec0e88fb10bee180c28f852718aa279463d90392082159420488af21b21b74372917f03624732823d1150a324d54904977aa03755b47b54fdb89d2134c737866f20713ca68d597ec9da711dc6314e8f809e49aa70ac56b260640f267bd8b50fba22b4d1e8cf69c2749d448691451f6253948298f6a9ab362d43ee88ad1ab268f481c98212202196425e90410a0e43426acc6030bfa3ec48ad903c99ef44c481c4ce5b16a12fc203952f0fad334e000892e986717bc576903c925f14542a7486fa09e39ba3f4d8c70b1519be23b83748cc753947b5465788ee17762b78375a50a5e021a3c56f18c50bc6c199036851b0b9480f42838e024102110d4692b8d0786283850520823e6481e40a7898e1fa203ec4c30a7100060538e6f01ca408c146903d00fa3ec467b903b019a078480f8001054a54320f0c1b30c021414bd1882919a500060538e6f01ca408c146903d00fa3ec40d98cf72076180428280010e7a1ce439f80cd016a36a4115828306f60dd47b5903300c60f3c8d740a7851a40f403e8fb119ee40ec30085051ab203340f08539114e1f84053803700f5029e1108ef700fa3ec405380b302e605dc70941e199ee40ec26381e12069088667b903b051a40f403e8fb10c0214146ac80cd007e05ec1a3903503c230cc03d41e1814e33dc81d80b7097a130ca76903880fb0a3481e8001016e02cc05a8c5901d239bc81181e11dee0884408807d050a0a24497901f1ed606e4115828302f203d4969407d84421f8c05980b5016e31647378037014e33dc81d80cd26c23b4c03e9035207212f4a764221816602d405b8c591c2a39ba0f0c00103c20bc4110824285e303a4a8641e181d2195a053c591014e07847b582f11cde05dc0bc8fb11dee03a42ee8657809a54322eec0010b22029c0f08f6b05e239bc0bc8ef701fa4b6a178c0010b2207847b580a702e6038c7d881751dee03f4c7f41e1814e05cc00080b3020e0c6c0b440a799ee40ec146903d0bfa033467b903b1ab20a3481e850503c239bc1788fb101d20d1c053903485e333dc81d828d207a141400080cd0c0206cc178903306823cb42ee85db10de20ac0ef45dd851a15ac81e4347898e30cc97c42f1851a40f40d98cf7207618040f08e6f019a077c146903d036633dc81d860100c214146ac80cd104620ac46688ad0bba14e43c984c3208240e435c958711b9078667b903b051a40f400080cd01ca038c8118fb10c020bc41a0903307ee0f3c16481e1104619bc30b89ca85e333dc81d828d207a038c7d8860101ca408c6ac80cd016e3cb496a882710461f649269a37068e40dc382903526921964820428d8002356467b903b019a0a347d88e8f05e240d4d1b803d0faa1f5c3ed880d0fc220a46728f6b0cc64be479481df1cde17ec0729155204616441e78153206603dc32b46639fb639bc1468fb119ca3dac0ba8ef7000203f433198fe99cb0bc481a8d5919ee0a34d1b87d510fa198c000903b0166041c0b5944719c93f6e17890351ab233dc1469a370faa21f43318fb1000240ec05981771fb63dac81c810702d6164482146638cc63dac0b982f1206a00041468fb11d1e356467b903b019a68dc01e93410faa1f6c7948e6f101a20a407281df204617ec1e79155206616441a0815301ee3cb2331c17305e240d4000828d1f623a3c39e87390e7e356467b903b019a02d46d49a3726821f6473780e50cc6020c042902306f6537480f90390a025a5a747c1b1035e40cc32bc3411e590bc61468fb119ee40ec05b80b30cae3cb40d78603121a40dc207914b091e0d1c3ea87db0fba20a445694451d1e40e41788fdb82f63f6a747ccf72076033403385011d1e2372486c56f12193fe6be18f6a8caf0a3400081032472052c0008103063a0d04819828d1f6233dc81d94e12072019c280865702e6631232bc1b119ee40ec9788657104e408c70a80e51cdd0a367fc9035015e02dc05a8c71204602cc62c8e6f00021ce439f8d5919ee40ec6d497810faa20e480d84bd098640e420886811ed60a3449481791dee03f4027803321e208ac7ec9391203d0a3600080b5015e0a1414682891fb2407c1108051190a0a0a7fcc0af016e02d463890230166316473780010e721cfc6ac8cf7207636a42638ff91ed64d049128179050a0a3477b8fd9009a4b427fcc0b3016a02dc62c8e6f19ee40ec26380af18e2408c6ac892f244933962c88ce4925f000439e87390e7e02d46d48285051224ba684d0530b2216b4672d043207124be1bd901e868f3564bc082f19cde0394bb740a78002543411093e6802b180c936932c800324bc7378cf7207603948118d0919ee40ec17890370a0624bc7379047206a012c0718fb101ca408c0538d591b520d1c99680012876195c00a90328caf06c4a458ce4868f33dc81d892f1cde411c81a804b01c63ec430180e52046029c0668da90fb620a4385903f002a0d1c8194015816e02cc05787a71ff2210496f85b90c3e195c3c087bd258216ac00a42f1a08e40d44978e6f19ee40ec0729023016e103c8a5848f05e1411e4978e6f01c6)) (q (ReplayFast.packedGroup 6 0x21f441484eb03a2070c0e4903d1f623dacbf1914702e612f482444eb8faa178c73781170c62048481f83070002000c00a85650936145c06582c30bc639bc9fa84eb207240d46d481730326066c0c58fb10f1e3dac06b91e1035a4e2c81e8f1f208118c607c98fe8bc7048481f8307022e00542b2849b206a40e4203800308ce4cfcbc080cf098a05cc3ea9225141221f414286311fb2013488d92311f62407c0bb8289250e3dac811904103920b7c48a4121822e005481a9039080e000c2b28467092240dc28481211cde5e0426283750faa15a443e903d094a14640e89356824340e42b28003092240dc2848015206a000408b803d00ce119c034812102e6064c0c58fb11ed6035c99691e1035a1f5481e88dd0a32074413ec2c3019504860239259022f40e400a90350006159423380011e5a048424890370ade00f408b83752fda39bc445888f209245143ee84bd29ca4cb44498f6b1f6216440e086548243048402698e6824340fc1838f2d002a000c2b281210ad615bc81e90370a3209f42f18149188e45bc90483b93149178e70d8af5223e119213ed039002a40d40018173267e39bc27581930316052457a89212d6a1db2090cf2d207215942338117023a1f5440094e520350476bc0976f31ce474c7374117802a40d401e856508ce05cc99f8e6f0326062c7d88f6b13824cb200ac0030aca119c2469037002a3cb42b7811720720dd4bf68e6f11165c648a2818b0cc5045e81b8f2d0ade3f6c66940158006000400a84d3125d0056000856500061cdc7d8848d206e119c81c8117039204740b9818b002a39bc81e97810a321f542f8887d0b2249dca9a411d83925c649b58e6f06ea15a481e956126a9045e2b2800309261cdc7d880f9009e3dac08b9719023a39bc0bb8e2f1675045e00085650006124c81f83070e6e3ec424690372072119c0b98015207a14640e880cb0be217dc1e385bd2ed216da00ac5691e525f8a001d03b11a240d402780030c063ec409088d1206a15942338f2d002a01a403783071cde40e481f848f0bba40da00acf2d2076000c3018fb1002a40f42b28467022e40dc2b78e1324ea16448a294e51ed616b481c889306ea12f443741178aca40ec46890350006180c7d88015207a071c0278001091e148c065920925b244543ac86f70772045c57a400391a240d481d856500061cdc796827d0a06140481b9039091e01bc81f81e10bc51cde027812181f2048213ec015207a000c0e388d1206a013c2b2800104fa15bc81b840f091e148c985903f24121d64183988501961bdc1dc8117822e5c1213ec00311a240d4027827d206e1cdc0da8f6b030a55b2455c4c31cdd09f600a903d038e234481a804f20761594000840f091e148c81f830701b6032c16191e51ed603ec0c293632ac609f40194737a0761594233914900fa1f54be7407d910a2004226800f0255000e81d8fb101be005481e88d1206a013c2b2846700060d2c73787372f0204ec0a487dd03a222b46a890390a0201f21a5c0df0002412425e84df2072140429c88a9114e1f64444932d000b00142534003a0763ec406f8015207a234481a856508ce05cc09d8e6f03163dac0d692f110521f6cc288fd900063cb40a4890d069640dcc42840f261504ee06f80372f021f5c3ed87e1105201eca0396f5097a343a001c173002a40f446890352076159423380011b52062c0cd91d71ed606b49788827104a20ac3ec880f115a4cb400181530b2244fc8a89037262e12f491a8241346a0c44abc401591a240d481d856508ce17f4282801502e6036c09d8fb12fc622ec413882b0ad21f6445690372f02614429c848f1cde3f6425e83112edd04ee4558f2d01f2234481a804f024304ec09048bb8bfa119cbf18827105222ec93a858d206e1a7468448ab802a05cc81d85050bfa234481a856508ce06f42b588ab1002291c0958fb1000646ca00ad03b0a0a17f44689035009e159400a8fb122363cb452388ab8ad6119c4f288ab206e3426247903e948f15ac0de8801119a654c2ed8f6b0b22414a455c5fd1155279606d81bd22924934a9f48ab91721a742c64737a90e401c53f4015836640ec06f85050bfa234481a856508ce00044558539097a4e047378061006e5e0400a87d5079a1cdc1a148ab8366037c45488ab1d2e1f64414978130a2291c73782f31fb2474c81148d1a076342481e85fd0a0a23447d898b523c21f740b988ad1da64342468d03b1a1240f428285fd13ca3cb42b590ed037a3dac82985910bb623443ec98b4a1db342481e903b13ca3cb4ca9914521831f6cc5a49e5800204ec0e189e5041134268608fb1264e3cb481d98b50faa200443e8d0922094306210903b0aca36a430190ed1e5a074424b849f316a454429187d50fb616442fb887d105245e488a90c1207228547b58417304216a4b7a91411cde011c68a5105a3723daa876c1af2076180c06f856508ce000401e98b5002a1f6c3ee83cd105222b496a81731da6434428382ff20824a2c81150c18a4634b40e6993b20713b4e00084bd098e41247374c7ba3f2639a4f2c17303264d04737473785860bdc18790228acb31442b29035222a1cdca119047207622be2f78591316a1f5443e90432072147c904977b0bed1cde81e91150ebe159481a88af0e6e3ec2457d3271e5a12042b58c628e6f) (ReplayFast.packedGroup 6 0x428b8e5702460b0c00185fb008e01347378fd900c25e0406787d52e0620e428993b1051a41020f0c127002a052408f4177824e00540e69447219240e42c8811f0292001481a80030bf618348bc903a822f00f49964027802a009c73781170c623cb208bc1e10006001481a846b089215bc6318541092d009e0f08005206a11ac00181772076150401381e10006001403885bf022e1b5427d41e1800a40d423580150002412473781e1207213141418f2d267e5e0433787d50ad221f4993903d2a6a3ec40e88e1c8507078481c8001002a41247378005206a11ac2ee41e1800200548248e6f02ee40ec22480030bf6045c796856f03c268743068fb10506624c7b54283b0de5bd208bc005206a11ac00a97810faa2214a7e903d0ff2045a0f0c015000a40d423580030bf615bc98a888b228a22f4a72858d1ed6319407d931082ef001481a85030275009e1a38f2c800b001481b8477004e40ec00a97191cde001481b804f2f021f54400812301f203ec7968f6b0ade5392013c005206e0054000846f02ee22a43ec802720723bcc26f904882ef001481b817708de140c02780030bf6036c29c84bd088905de2378503082240e401388a9000617ec06d8177115614e2013c46f002a000c2fd91cb0fb25fb42b78f2d264e5e047d8834b1cdd00160029833207500160028e6f004e103c001812b097a130c81c806f0a3a44040f090410e024bbc81f41e18a56000468b903f0e16408c16f80cb0bca481a095c4872f021f7445687db1052033c00a80030bf614e428285070a0240f48209039288e01bc6a68f6b20465bd40f08fb0800b005400090492e32137c25e903b2072140406d848702ee22a445387d91112001402e4027881e005400185fb000203c407c80fb1e5a3dac03181b5004e39bc82497192076048470a812b101622b40bbc0152e3240ec0009049000617ec06d84870309048626f90390a02119c247903f01b6061445288dd058631ecbaa402781f23cb407d8f6b036a018c013840f000236a41418467091e123481f903b019e5e0409087d502ee20047d89953207a071c2918669019641041619324850703e479680fb1ed606d407f80fd01e236a470a812b228a1f6cbc084870916063681d903f0a2e443a09dc015000617ec76998b524a6434200ac13b206a005473781931f62062c7b581ad000605cc2fd803d01ae077c41387d90902017209dc0151cde064c7d8818b1ed606b40b98003027660cc81b85fb01ae077c41388290fb206347ec847730a1063693784e91b5251ec15282b52046407cd0e97a28277005473781931f62062c7b581ad00c605cc00185fb2076037c0ef882710561f64456813b206e140c97098b130a2061417a8fd90622408a09dc0151cde064c7d8818b1ed606b400185fb02e640ec06f81df105622b441387d903361704000813b30a23f648eb95e1030a0c44bb7848f0d55061625e84df1aae14e209dc4872075005600185c102e617ec0388015206a06147d8818d207604ec23392b731621df4207845d2ca904ee067978102761f6c81e882913a906360c68f6b030a3ec400a9035000601ac06781730bf60004c19903708ee5e043eb87db0fc220a40ef97e3036240f4819851907ce2f0c0cad01f2d56408a0c6c1851f6200dc0678071000617040b985fb00020534b7a81a5104e20943c087d90fc25e0403d8467097a4adc2a68618830b005481a8173000606147b58ead036a0634306903d32a6200c40798450b22164c87e9038831b4a0c81d80cf0fbe1f54a0397812072119c89898b0824306d401b848909d65e0425e84c30faa40e440698450b2264dc1414015819e0052020c51723dd005600a8f2d0082045e7b580030bf61204bc087db10525bd49938fb08083005479680f902e600040e48185031a3ec4020903708d6178c26384c5207640e486f91e1207a16b48cd804384fe5942020c1851f6201ac00a8f2d01f2010c0b980030bf600046d48041097a01ec3f2882903be06cc0d8903d2066148c98383410692570c08c96dd08323d3c3144041830a3ec40218173000617ec020807b0fbe1f9443e882903be02a40d9903d29ba65bc81c4041898a045c81c4015808605cc00185fb002a15bc2b59037207a01040c28fb125aa20943f0807b097a1314a6e90388083148c0218173000617ec6d48f6b036a03dc02084bd00f61f7c3f2880d1052054c96a85911f624a9c0ca99aa80833dac001804302e60104974807a8083049c4e985c1098e131481d90390c1a105c880982114a6657c2d940158006274c02181730082222c3f2801500f640dc25e84c5207244042c881171ed606d4434411782e653740c2903d23c23ec2020c173000617ec8a2882929ca4b547b581851f610056202846b008617ecbf894fd089a5fb481d903d0152144481c860d20823ec49b38285266a350481140038aca119c0018015206a045c0208173024212f426c8e6f0bc7010c275d781019e4cf2090c00319a6045a020c1170006000402084d9209101062b28e6f0006045c28a80410aca119c00181170a2a00042a784bd244a0a14949404188ce39bcbc087d70fc200047ec854f097a489402082850516408c92b87ee822f005481a803d0aca119c09085e31cde045c996811d03263ec208bc5e31cde000408b8015206a40e420387d50fb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c796410b89420bd481e81c70002385c28f806f0006105c0d58f6b0b5a0a84053817321ae05ac0b687f90032041c13f81472886042a0d5c41700063bdc0bc81ab036d04ee889903c801715bc28180031dee00046d485fb027640f42d68e170c1e511c3049929058600bc005981303764aec1b99032827715bc0798503037a493405f813b114a22e429c858d0d0e3d321a0c4a105eb033c07f42bb89b244c4248903f01b2408c18898e0800b105c985806f0a46000437b80050bed03fe81c806f00063bdc01c800101fe40ec24385fd0a0a01743ea87db0fba22144008891117a22b4bf985391e5a12f417a82bb206a158ca7e8589206e440467b98210b22127c31f86590256410406582c33036175c0028a0511b90bd646688850a0a17f481c851d0a4240dc82085690e02662c32486dd145e163437087610bb2102c8e49172857703fc81d85fd090e14140018ef7007201743ee88ad0a7212f4a768591087a04de81d848700063bdc01c805d0faa2004bf98f2d0256233444285fd0a0a04dc81b849d0ad219f451784530bb6176420681bf26c904de07c8d088257000c77b81c303923fe47d840ff8002145407f854f0a2a000c77b8039000236a425e84d909aa134c26b8e6f206a120402e84eb0faa05cc0bd817910ce20047d88f6b2fe6395cab18f2d05860f341f783df26d6408c81983611a9a06fc1d28793208103fe29580031dee00e42fd80ff097a150426c84d31cde40d4240856300ba13ac9128ac70fae1f6c0bd86cd2e5221fc45e8c05086e163c17e8691120d03fe00082bb026e1f9cbb798e7091a0c4481b8e6f025603fc7b542bb8bf6000c77b8039206a12042b1805d0faa1f6c44288bd29fa163c81b841732be1a7481f428b80063bdc01c85150a2e40e481b84770ad20356942805c814f000c77b803f2076029c06a82bb12520a1427584bd30320a1403880012a1a507c14542bb88de06ac81b40d5a076000c77b803f2072130c24384ea814f40ec81a847b207640d40018ef725f21f8c3fd80d50ac64b7400780a6836f01bc0018ef7007e5e0427584bd22021a042c88f6b032b000c77b817901ea1f543eb880d0fc2054c0018ef702f200040dc81b7207a40cc28f8c7718b6065215ad5cf324e05c2141c0031dee05d4141428d8002437c28a80031dee2044959828d20461fbc16e8b8c851b000c77b80f5035a20440a9859101ba077c2fd85150bfe17c481e428985be0bac811817720650a0e0018ef7035a4bc481d80d72fc646c481e90352fd643f481b859108ee5f0a0f0c1ad00063bdc07a8f2d01ae3db48d88811206a054c0c6c59121f905de06e9288827703cc2b883eb042104ae28a85fb00de000c77b8001007e04ac7d881c11cae0b0c09d809d037e06f48198f2d05c6316c080901f20460a240bb807902e6570c0b44177a03e1f8c3ef91cb107253f481a841109a63d2a09dc061019e15a428791cf2e06472c2c894fd21fa40d2095c0610a1e000c77b8001036603440bd92e103be0b0c41390df100a072479685712f1d03fe0018ef70bf605e407ec0031dee03d42878569119e164487e903529fa5b2c96e4005800a010e20780432296148c81e966f208213fc06391312072468481d80db00063bdc01c85fb000236a430b848700ba318c38087dd0ad640fc4568f2d0cba194c29c893d097a130c0fb93811cdd010e81d80db00063bdc01c8467091e017481f87d50fb62004414804301f30c1c000870b0e02408c15d9040808717ec0018ef7004e40f430b97f303863cb2013c0031dee07440e381cd1e5a3ec47b5817525a900160018ef7000a40d481d847b0ac617ec0a398b519ee1f6c3ee849f117a22b433e858f347a40e4c10865920822b9437e987c800b001400ac1c3206a40ec00185fb000236a4c5a8cf70fba127c4569a3d207201bc28e98212532197432c8653208224f4382972920460b64c4f8308800b40d481d847b00063bdc2b180450c2e148c0e880050b82187c3c087b5034617e42c885ad29be40e2002cfb1206a000c77b85630296000c77b979714f605d47b54003802a001481a80fd1e5a03e4001903b1da604ac0f04003800603f479680f9000a40d424082828007009c81b85170006452c00a911c80071f5c43f8027206e001481a80150006000423385410922412481f876f007a39bc0218403082e116481c84c522b210ca021c027206e124481f830701fa3cb407c8da900861cfc39c90f131cd010e0139037000200540018541209239bc248903f060e1f6c414851701fa3cb42fd93271f625bd47b5936b00864c2c3ae9596808703f479680032cfa03e40e49869002a4dac99386190f02010a07ec027206e005400185fb000236a40bb802f01fa03fc07d8f6b031a04ec81d828d023a1f543ed880110525394ca98e15207a150430690491f625bd4737428d8a2e1244887413b82ee009c81b8005206a36a409d85070cd241020c6c0ff01fa00bc0139037000a40d46d4846708f611fc0c64177800a40d4240812702ee3dac1468fb1000a40d400a80030bf6045c0a487db10525bd49558e6e851b001481a801500060a3481e860d20763b4c09599051cdd0a360bb8f6b32a645143ed8283802a5e040f0d8ff1cdd05de002903502ee40f42b581bd03c20a0c81d850502750a0e00a936320a60d842c88027206e) (q (ReplayFast.packedGroup 6 0x174a5684670a2e15442fd80a903c500fe01381b300063bdc01f80ad1e5a042cbee8805104e05dc161809f020d05de01380ad1e5a042c0018ef701e6001481c850b0366019c06b91c0821715c417840ad807e02b47b5806b0392035c0029039004e142c0d98067000217fc145827d15b102b606b80031dee00fc0029039004e142c0d980670b265dac8de880d015a208c161810783ba02a61e682f32696408a04ac039265a477ca22403f80063bdc0b9817b2e3239ba013c005207240f401385090a0240dc81d803f2fd640d201fd03d000a40e40138509206e140481d850d208200fc0018ef700724cb43ed88290fae21fc3ea8839015213fc0008563080e10c425e84c5094639bcbe180691ed6073445180cb0496407c144902302e64e44b058fd8807f119c982903508fe0252013c03f2082354c0134095a84240fa013c03f2082025481981b1207a001481c806700063bdc000803901ae4cb40d587d70fb60b24ac387e11052408c4518107004e073473786031ed60a7c81d8175236249bc81a41078362000c77b817b01fe4df40bb81dd050a408c1e69334807f025481981b1000a40e403380031dee0b5c0858e6f007e03440d58195206a40f42338477020d042e0ca9035207a00046d481b708ce042c81d851924de5c642748198836f025481982d70362001481c806700063bdc01c80d7035746949964199872224ac87f854a830b05cc0c29380832b025481982d70362001481c818d80ce051e24080d7234a045a04ad03d000a40e40018ef70002074c04a851918de407c0a39035008a158c203848101ae045c3ea87d70fb221f443f8431098a39bc0348c4320820fcca4a81ad035e16447b58f2d2b8605c20a8c0f51ed5051e04a814708ee0bc20a3c0d700063bdc01c903d03a6000404a851918de407c99687d70fc2051c737817b00f25aac142902305ba4d620a3c7d510721f6406b81d300021464637901f072a01a49378c430b4a2f0c14290410586408c1f9826f272206b44194095a07a001481c80031dee000481d80ff01be180c73780691886410401c88d3090e4cb481a87d50fba1c140258839115a408c0c2809528620c44142901f1fb208543f8410b88ce11ec2379035020f4c1481b40ff80063bdc0bd80a681fb22248218591004217ba04bc30700021c2c38090232a22410200ad5830bdd002e10885711016223c98a4005800a40f40838f6b001639bc250800101fe063406c903b2046145426c82bb062240dc23b801502e662ec07e40158ad2000c77b971918ca40d42b187e929f900160018ef7020e3dac07a800b1cde00046d48097097a136426f84e109c640ec81a810b011e62d406d87d707d221fc0ba96e11f6240dc70b81c71e92051c898849f2f9a001400a8d590cba44342d088ae8217000c0058e6f012e137c81a80011dee041c7b580f5097a136481d810b012205cc96e87fd2181042e0018ef70ac6011423d80491fb262d43eb887f047610da04bc51f00063bdc0838f6b01ea002c7378001032a40d40858097012a05cc00e92dd236212ec3fb809d0b224bfa085c0031dee065481a80450a3e041c7b580f500c6002c7378001050a042c00e804909763f642c884812f863ec470b82c304ea407c10a826d107a1f643e298b500ba101481d82bb206d042e0ca903500063bdc0838f6b01ea002c7378001012605cc96e87f702163ec40cc81508217000c77b81071ed603d496e87fb035a46a481d810b03a207820a8c6d7072205cccc8851f1ed601bc00180011b52389c4cf8e17038e183c13a901f02a240cc62187a12d4666920cac00b1cde012c208844482db18342a7416980320c8c9e58090820f002c737806f0002065481e851f0b5a0734065816902e6511c0b6802d0032041c04980910cea138c139838905ba55e20b4c1692076002c7378195207a147c2d694ef206a11ec0018ef70ac601140e6800100de032c0d58f2d01e64b743fb87ff1072221444197f1206e440425e8431002206dcc9481871f62180caf841b785860d8413f8271203d06ae0ca903d039a16b428f800b1cde01bc00087f9020205c4bc595c32d4d06560b4903b0942063606d80fe82d3002c73784a1000236a426c818d207a06542d3816902e6541c07f80d901ae408c7d886d707de0abc309956282d306542d78da90002002c737818d207a05a4bc281c12e323ec48f0903482d306542d380031b5200040058e6f031a40f426c851509423bdc0d580932a0e5c64b0580ff003240d463280d902d2158c5a0902307121b5caf09440835736a4000800b1cde063481e84a1030e3ec406b80fe832b36a4000800b1cde063481e84d90a2a000c77b957b29de440425d8187206a40dc2018fb10ac611ac906418d89b201bc2d681cd0d0255ec017801d0c5a063c8cd80950dae4e7c87f86f123b9002e0018ef7000201c401f800b1f6203440bd8341014e40f40c68f6b0b5a073487e90df206a158c0ca8f2d2cf617ec69641958b5a1fe415a817107164dd4b4f418d80163ec41a0903d00063bdc0bd80a701ea06b40f081d102161fec96e8283206a209487e880f1405042e413828c801701bc0018ef7019e042c81b84772f02002c7b5817923620654053818d2069002e25082f5207a16b489184a105ea40f42d6810b206e11dc28f80cf2076029c0b987f92242) (ReplayFast.packedGroup 6 0x32427f8523208240f402184870bfa01f4566870503ea4814811400ba06e11dc0018ef700720114015800b000a40e481b8409004e3ec40338da906ea5fb48ff8e6f111e061c3ee8f6b2eca03d406c87c3204608cc1fa8fd90092454a022d8b12076036c0029039001640dcbf6888f0fba000cbb28ef68057002c81b80052072000c77b802b207662c401c80db01a900ae0058005207240dc20480031dee000401c866f08ee39bcbf691ff2e32222c43f9035117a5b842b184bd0b16582c496400b804e3ec400581c3206e001400080450ad240f4048820d041200ac81d851922464d5488a8a15077604ccab093892ed2592a015d0370016009c7d88045012211dc002903900063bdc01c80db00ba1f543eb87e110fa142401590350002070c1048409026602547379709097a129a04ac0271f62002c0e19037000a40e40018ef7280a130c7b598392a69024681b8569207a01140138fb1000a40e428485fb0c1a40ec237807d804e3ec4002903900063bdc01c80db11a6017481a87dd115a14e425e84c32e1239ba022c173004e3ec400581c3206e11dc2b4903d008a006491c81f703ea0244bb4807d013d024600b80271f62002c0e18091012a39bc81d804b005640d2022d0370ad240f40138fb1008a029c0fb99452c21029e81b8477004e3ec400581c3013e002c08280031dee00e40b980271f62070c0029039206e10240339769012239bc0348187012a3dac81d80f501b600ac02e90350faa104c3e082130065027e0b980271f623144a119115208e17bc0539a1f030e39ba022d0370ad240f40138fb10016070c6d48045013e07d4bcb96272eae687c619409f804e3ec400581c3000240dc2b4903d008a083c23b80031dee00e40b9800520721024033813300fa5da40488e6f00d2061c7b580f5012a40ec24b80db082601745698032812b4d541e38c468123009c7d88005207240dc2048509014e5e0489187d50b2221f4254407da06e15a481e847700063bdc01c8173000201f473780a709d6146493b407d8006009c7d890370ad240f42b3856d08ee3bdc01c8173000a40e4204850900ce36ac0c393f31ed616dc07a85ef2246445481d849d01b619f402e87d50fae1f7444287c1234e22b4c188625062e045439585730aee238429c8e2d19fd01160b980271f62002c0e18da903ee18343078139014e125c0178e6f084613c4222400ba06e3cb42b7800b000a40e481b84090a120114c7d8802808b3cb4001812d1ded00ae0029039316a1f5443e97908017000c77b8f2d01e6001481c90370a12009c7d88001097a00ac81d8045206a52b4005903d0a3205b2022cf2d206e011473780050cae40e2022cf2d005640ec0029039206e14240138fb100063bdc6d49719030e3dac0da8045204600e406c84770ade017403e87d4808b5c64025915307e900ae25e80031dee03cc0029039206e10240138fb100ce000426184bf1cde40d40259709289a3c040b98f6b036a00ac0709023053e0aac80f8fd90ade452410a87c6805706d40018ef701e640dc0138fb1000a40e40158803100a203cd2181530586164c81e81c718b2149c82082cb05a2408c14f901e805706d40018ef7206e15bcbc74027804e00ac81d860101be001481c850b0366019c0018ef7008a473c3f692e1100a47440b981751ed6027c04a9035004e000c77b840f01225fcc7964091800200ac07f8e6f012a40d40258091050a01a408095cf26d600cc7ee836106f2084c90c901e808b025481a8045015a3cb4083809f2b1e4104165810b2045027e015903b206e11bc00290390812472c015903b013e28ba083c02b01fe39bc04a9035009601a4013903b0c02037c0d985c5000a000c77b8001104e077c0f1817302ea0bdc04899651ed6408c14f82ab0202573c6bb95030b6102b6161802b004e40ec30080df036600040569023021641040838805104e491a083c0031dee03cc04a9035008a041c013410b858600ac07f8e6f012a40d402580011b520b5c1689033203e50c414f84f109de0f7418640ad805640ec38280ad2081041e108958f206d02b60018ef701e6025481a8027005640ec30080df03661c2c17b903f03c6345c4139037100a084204ac02b004e40ec300800511a640e2022c027005640ec30080df000a40e428580031dee119c04a9035008a101c25f853911522204b544095820e40dc233802b01fe39bc013903b0c0206cc002903900ce000c77b8001012a0484056410788ce00ac07f8e6f004e40ec30080df0366001481c80010812041c81a8569145e222c8e58829115206149784107800a40e42048027005640ec30080df0a1612fc29c88a9013e472c51740ad82e64e0201fc4ed12564f62015c02b000a40e401f9035004e142c0d9818c8153145c93e409f8ad2009a015c02b0586009c05480ad013e15a481b409f88ce000c77b80010a2e124481f97f3060e3cb404f80ca815b00fc085409f800a40e40e49803025500ae04f80031dee00fc81a8045000a40e40568f2d020e00ac81b94ad01a900ae16180010a2e4bcc2318c630056120c9a2903f2066196416b9040821740d40ea80031dee052c2b18481158d041e0018ef7007e40d4022802708ce01743ed88bd0bfe4fe2056c0031dee5f74054d1450fb62014413809f0586000c77b803f206a011401381b30002))) (q (ReplayFast.packedGroup 6 0x56e2085d7132e6656e2083c6cd0d922e4c07e875f0d8e003c34e805316d2041c58b81110b0645ec8c897331901041e0298b6906ae260c34e8a5f0b860e3c0fa8bb323e64644488810d2db606a41ca808507ee49a493999b30615002e934800a81ff09ec6348389167a0e5405040fd8d9253c207cc5c30722023c641833e81431a7405040f58dae1b0a06ad549111902fe04482bc814f16fcaf0409d84ba41d203eccbd014e027405f8359295601f205fc0a7182e02fc056c695015903063b8993c813b315434c809d182e029c05680bfb27a1dc466140ad8d920bfcc9e97010e3e255a04ed189014d01f650380a706b202745c898ad00fa32f2054c39b3435029e65e86c9198262a465e40a1b43647cc48c887b29e5027604e8c1700a6025c5f0409d85fa02741e68285061202846e4835b15c50286366992f19790276660869d311232f204bc6cd046a42ca04ac6c9047664bc3918f5280fb32fc66186c90dba19fc7f08b9100fa33048f3967104b2136a03ec38d04761eec65f8359018100e624791a0801f00e4007807d317e00fa01cc23b001f00fc03e82410612694404a86a50d5618fc0078097014e02a47d49229027e3bbc79280390e961d8448c887b07b2608a01cc0f30072119c09691450fb6017404e80a1286e02fc2488ff6815300fc03e80950d56003c1849a510d4a025c1209a4107b221d448991f30ec21c5c05491bb0122182cc7786cd2a322eca053da5104820c247f88fbd34820f64439887510a2244c3b0871d014e043419340a784823fc477e80a7237602a62c09872814f07dc04fcfbb022261ca04bc241012d003ed2882410612003c04bc35f1fe2004611a8a94801f025435584670d4a18fcd28807d007e0904184809f012e029c99687d50fae22148db887f001e3c9419c813d066a3f5c7778ff305a6093400899831fea124c2478ffb12163fda007c467265a1f5c43f87d5100265e4c8397b5001e3fdc2bb848f086a3fd2053c03d00723fd47778493091e04f47fd8ff7121a3c9204bc23908ce027c0ea8097028a0ce419a80d7265a096c3eb87db0fba3bd4812887f105222b40d880a7205a124c24890272fbe40a2053c1d508ce0904295860325e246ec0b9817528f2024430b8c652a32171425e8b5b21b614e204bc0d708ce027c09e8097014e4cb412d87d5100202a432d9087320e3cfa054cf2b320e40a2053c6590cc2096c818409788ce027c09e84670c7e4cb412d87d50fb2200404b80a9014e12443308da71e5640b4bda86fd230d02a6288990726e63cda053d32d0fae21fc3ea880120fa3ce4bda99790aee65c204bc80108ce096c09e8493091e025c81490811e720ccc0d797b532f241dc00397b2812f221431f8096813f18fc1208ff100764cb412d87d50002221432d866120ea41ac04bc0a933150256d28807d007e09041848fff20e669041af8095012e0904839809f1e7a3ffc11c8fe3065e035c1208fff014e01743ea88012f6a02a62bb9872814f1d746eb8467090e11dc844952d2109027e19c8fe2812f01f41849a51007e09047ff9a4107b221d448987610e9608d45ce409584823ffc04a83d910ea244c3b08749046a2eba04ac1d520e609047ff80d7012a051479e810d035e3f8c124833328aa41ec82c82cf042a08d45d787492ad63b3448b91b50e4e23b432740958672096c81740918b7e1704632407d8d3a00fe01f99d1061267241208205007e363cccd877921d642cc021887b109a216413499c51eaa485414c832b06360e540bd837d071601ce34a8b58807f0904102999b007e67241848d8f325d00fece48241040a0c2492d803f0bf6119cccd8bb114c230dc6c7877921d6503c55093db10f6213416785070a56485414c943703622b6403981aa807f0c2412099c9040a496c2338d8f33361de4484804300fa21ec42688590fa22ec467f921505320cacc9081db007d01f61848241339208146c7999b266501163919672808764f461b403f807213aa015c7232921009e7f38ff3247e3c92005c7b706160eecb9b40059ec209747b140039fa23f52000c001007e40f2000c001206a002c015848d2076001481c8003098639bc02584bd004e3ec47808f6b01b6164c09b403f804e3ec40009035001600ac246903b091e40fc0e380f8800700ac23380031dee00e40058001206a123481d80db00ba1f74456800520721404247903f004e3ec429c85fd207a071c04b40018056119c0018ef70072002c0138fb1000a40e46d4856319ca40ec28b8491207e098c7ec80010fae5e0408e8e6f2ede065c1fa831103424fd2000c0031dee158c0029039080e002c015803908ce339481d8491207e098c7ec80271f62000443f91a7086212f42628e6f2c1605cc0c3815125b900ae0138fb1008a40ec015803f027500ae0158481206900fe022903b0016010c8a5801d00063bdc0138fb1000236a403e97652f0203647379023007e0fd41a9963280fb318c00290390a1601f40058043229600bc0159035080e009c7d887d510fa12948a385910ba23dac01081c102d631840fb8ad480fb011481d800b000202a2022c005207200ac81a847d316a234c3ea87d70bf621f407e80212086652c81e4043805640d400580052072145c291903b207a11f4c5a88d318c61f542e39a388057002c0138fb1081e60cc8a5966f2076) (q (ReplayFast.packedGroup 6 0x5436585310e9e028437186e50ee244ac8c083a1124a22840ec93cd0af201d40d5414f828e1342050c5cb0e9e58b42a989350fa209943884015802a10dc0b981ff0142053c14a81630896462461a41638daa1e442fd85bb09665f5458e843b0e760bc49da81632cf268342b98c1a852b053c00a87710f3215cc49892c31989053e15081ff01421a843aa84370daa4c64313817306c21dc40a784b3095e64cc4178dbf10121b6c1348677091a58b43b383db12621eec0388845258666a45ba9a510529053e0ff80a10d421d5421b81310c4e172c3c887710bf617bc191814f202647c48ba86db1f7e4ff4ad082e1123e1d9c37e86ff0df61eec845934b21950c8e3508755223e1d9c3dd835b157502860ff85cb0e9e112405086c9064644ac1cd857923123022050c5790141112e36483230ae632da224c1ff0e8610dc36a817306c21e442fd85bb0966112458e873b0e7a1cd49da9637222248f2224c4b30b761d0c36a862702621d54c06873f247a1544ca8999683ff17ec6288437002a15ec058862702e6172c3a787910ee217ec0ff85ef089224c48bf993d072a05cc1b08cf316161c940a7875d06ae3e3c6f3816f2fa25b62224c57b0ee2230c961901319e507fe36a9319326612bc36d81fe802b10dc2bd863f0dba5b04c7489311186404c2b98cc706c232d40b987910bf616ec2598b1d15ca1cec39a93b5271e00549f096372ac6149c8c699171f96306221bc4492312112c21b844908a61e6460986a11c5e2ad2229c771126224e4961887b2ffa3042225c7710af264f405044498af615cc6444437b1d215cc64344338a621b2c48490fb0fa233ea218c7552e3d108e552840d08660782206c3b123120ec42189721155a2aac3118a9d08462ac420686c90dba255c17f90cc886310c41f744238846078455589df154e64f221ac391133d10ce2b98aa288632a942ba8aa288472a8c2b98aa4881b2a8c1d8869f0d160fbc5569721154a15cc0f0440b8e3a520a203c2ff33cd0ec6bbf8aae84e719fcaa988ff2d99049613985bf0e861ee4a6b86c907de049487c83b1153a29dc3ba831512e62ada1d8c6c90d260bfc1d886a92a6211f49a943b18d26101a139c23b07de1a4ccbf82730c7a10ac547427384e62a5c11d997f11d623941d88a9b0ee21f2a1d8c85923d22a2443d89d1072a0ec48f68a8a84e708ec1f7869332fe1ee4311868311c223ac46b8859152209cc8f4844b0db62a24b928a9a880f2a8c53a842b080704441fac23b0656389456f885687e743ec859877905de08c443297ad05710fbe26580a087d71b3ca0143dfb4aa0f4a02bc55b0ba25ea4a90893111c6230c02b86348757004485943a58efa251c22a4385806e13aa096d8e5025902fe1c880be86eb1b5cd16430b8e6a0c2a161c7bd0585045e240811684a718ac12943739eae1e720b1c02d02c50d660e59a3a82631bb409843538dae67821a5c73b33ed0d1e54f879e86835f24ce9433f8f161eba191c7732e850c3633f8b4686171cbc5ca42f58d9a4e82179c62d2bad0bc6313913c85a7014469f42c381662f4a15dc1110ab2053cb838f2132450ad636c800e855f1b2cb1c42a183b6557a146d4c5046a56f2144c69d23e502860508c0d18ae462463f40a18142320463a8289305a31241468bcd07362cb459a81db25ae39a2146cc8106362404c5b93cb18da0e540a696ff18c50a2663a896705120c6c49282af11920a340ed8b35146a502c636814d2442318a146c9672c890a265e681a1190102866408967014223cc15082b510e63eac5e640a18d8e60b462480a1179a0a241c480a718fd0286640839b01420a3215acc8112ce1f2c479877922d621cc43282a1179a0c541cd97f52f3e46147aa8b35029a0434cbe8b82855f0e5462042a185120a366058c7e85170bfc0cc428999020c6c4b387470d3a0a2c14491f68517320434e87470ec2243c86c8967072a0eac4939591181a1b6c63e8f5514362e0a144c67530590a0e0a796e727a109f6ae198b684e71d44347864c84e31b5447d80e7297109be36497d884371dcc3bc886530525e7c9e885d3043646d2124c7810efe442a11fc6cd124905ee42386d1047a0bf414c8853065605ecb124239ab865dda108d261240e03b49a587ef2ca10826930933083c32aa40f08bf483c744ec38f993c83c357fc5fc81e11c5e1a8404a8bf683c301f45e5857517cd0776088807c83871b74343967082ab3c2c0aa8ece837b3ad476441b79c0211b46fc41b5ac9e0f0418d8e5f020a2c3a0d0c2ff144506663bc93db10f614ac1ec81d53049065e2df94d6832b5e6c94f418db4961de20c2c029002e524c11f417782221c820bace6b04b639e20b6d07504c240220a9c6d30f9505461d795168277096c4de4137847608d45d94133840a3642008c23b002104b61d6994682571e3c399837c82431e1c3998382823b1e1c3a0411ba7de286a08ac5af21ad011e02380fb0316046a085c3c106360e1207fc6c901fa042c07f4107871a51cc9c440ff81fa1b2407f8107141a5c4cadc85bf2175041e36480fd01fe5c4cadc85770b7e28a485d40ff820e1b2407f8c19199202841ca98b7322d03fe08a869d0d92041cc1197132b722f142bb976d23e62d249d980fe822b1a74364810701fa045408c9823178a15dc60080ff81fe2fa208aca0f03ee) (ReplayFast.packedGroup 6 0x1df43d98057092a056c0af808301120bc435e86c304f2228c58d44958bca1ecc047828500c6019c0308065092a138c3078899274e26ec4fc8613934627b48bb93d08c1f018c03291db0bba271452493d1135517768ed917500c6019c03293c30b364f044db44e38136028c0528063139627bc52d821b94720784365821a892b015c2f287b30efa02240ae838785e220c208dc06300ce01845248a37274e4e8c9104057870e17943d98fc901121d0c02b85af16361d5c899405789c617943d98387030e062c047806700c2561408d805727ca27e202bc06300ae273c4d88a3d144e0e6cb7f405782e2440415293e30efa1d0c02b893b0eaa189cb7d90bf0bba1a8424a45dd828a508a02bc2310e9a018c03285dd00ae172c4dd920f1345046e041808900be05640ae811b17a22414c5b405780ce018431188e9085a27f402b8a0089c717943d98387054a3f243be80830112023c14287430136028c052805f00c6272c4f78a5b04de29342718a39043607840ac811b1276015c51044e39396018c032951b02c216bc58d988703c244cc36d87452ab50e1e2f287b30efa023c02f806300ca105c1c389cb09b7296c13781e10ee24f4a20bc0830112023c528815902ba09ec069811b09c60bc4c4a438780be17943d98fc90efa02240478417070e1ecc9f1877d05e6104424b44178bca1ecc7e493e30efa061c1c884db006200bc31684b9082e466c30786b90c265ab43538f068c2756fc3b285008c1f481cba544db80be17943d98fc90efa02240478387870e5d2c26d8b1b24c212ea26dc083011e136c78d815b096e29a48814387830e064404483910e8609e435d803321c60e1a2f2c1910e8610d22f1c17f0f1d1596c1385648bbb289c4d489e913fa10b459c45db9cee3b1c3258eb28acb04842b245d9a09e4a822ebc93b00c601840328e431c9a36fc35c8e411caa192c3218e4b0922394a2d9c793133a0bf44ed45658b6615922e9c06100ca0bd22d9c86b07160184032894f128a25242d6cd2f0b4f218442482f48b3b0bd4b85921482434624090456582fe5d72148c06300c24eea090c121133601840328a1314c21674425939682430a444c285650f7a0184032838d0dae284c2ce88631a5e26d413d85a72cc20484692816731fe04446a245a7930a018c0338061148616969c688cb10424eea2cec291130a018c030881f27750a462b2805f00c60194148859d2e7a298439786c90b4a4ebc4da45a5b2c6168636b827b2aa916764cd8a6100ca694a148c5650b4226d4148973d0e6619d2148c5a1136a15949fb82ef03fa1ef4031806700c201944cd8235052222544218729062645d4ca3953305b2290c9ac94bf0b39168603280632b4a08ec530458fa71a284a2c6c85f1a5d162e0318067271a434c4fe41bd9276018403281bd0b1a39b473886b90c8239ea0dec93b0b1601840328e890d7206f22c6c0610c86191475b86b91d01162e033806125ee39ca2c4c8a12779161e50d893a8acb15948c48a310ae6284a2bdc65b2ee915968c48a548aa705fca8941ad835a06cc7c7454d8ebe003a2a5cb3704ea020c2f697e48a1f0e442de8b372daa2c6a286c0c92c7914261d994a68a07461421140bb80da01bc05d80bd26351406a9c83ee89e303b42a486d92be913be9e282b889db404412d955089d748dc16044e38062136e36b862f04f2136a270c033190a620a26ec78904865f1a26dc6bf31fa1b0a26bc25b201d1356a0694ae89a3014424b4401a4561002265cd4b0f1d12bea949360894b0874cb044a38d161a5458444839c7215bc759447b892e31ca236c46d260505d60ba826304be3992237c7430ea668ca236c52326161a84491446ba2fa108a231c23b15b51156120845488bb189c32c91010d7911562a483ef15a20044240900e88a74a8c8d098cc8897553c90044498cf25b321fcc38d07f20a6cca3443799c2663467943ed98b643a21edc75b29910e8692b96c687271d6c1c49617078255f4b0181cd33fa1eaa191d18503c102063ad85bf0a82119c25e87b513be17ec191873301021eb43d4959d0c360d64997832d05d6614c3528f9120e642ac85789c901c214140008539058e47244524081864616fc2a087b528560e4c071831d063e1b54ca7808133010e4e191873d0b7e15042f383db13be2cc43da942b2676608470b849709ba64c2191c5bf0a820c8c3c595ed0f0e0f6c3da89df07424454c02971d2b3a19f40ea83ed0bce5f34210844924ce0e4c4e499d52492533c3649541086e23ac1ca887b07a65e4a224c5bf0f1657b494881fb078e68ba1c9c3a1222a0c8cb8e83ed0b7e15043c597cd087656742f387b50f0e57b41ed89df2596499c4e499d5086e1e9c1e083931e36090c14a4437a0ca0d5435a893c874316fc2a087b506461e1cd1998530d4a0e8421b842108923c141af83ed0c3d1126c259249299e03fc79744378a8212121d0c7870f160e448b2800e86470c8c1d043db8f6a17a4cdc8c8a874315042df87b50c2a179c54643238e8666aa150c2ff157d030e71a80250b0e22e444297ed01850a563e7826104ba3bb20ffc659260655ca0ecc261200106ae16f9a2482c73e9c0128ab8829f29cc54581db1525028621698c280eb47a40f040158b96005436585310e9e028437186e50ee244ac8c083a1124a22849e6814f0b96)))) (q (q (ReplayFast.packedGroup 6 0x1adcc7640238f661d4c030806700ca3a0c726874322c660dc1158fe51d7661d474d9a33066a3abc1848e370ae22dc474840078e86019c030806500ae008c003809b00aa3a0c726815f2bd655ccbca835902121e920afc15f00ae0154726806100ce01947418007041e3a9cbbe83e6841f019c02a806100ae083c75f8023000e026c08c8eba841f015c030806700aa001c72696951d4e008c0b88e3701363aec2b5811a837b17744d9415f8046001c02b80550136155c0308067019239340b88e371d76579c753815f0a4a092c757415f80ce018475d81191d7d015600380230e86015406480c72d4a14841e581bd02be4fc47e786bb2c99015604d80070046015c3a180552e6206f41078753341257ac1ac9a28841f0e44b98820f00c20194b4a8e7f04ee52cc903821a84ef0194030973102e238c474391011d02092e2b8811a8437466c01780fb240a283c25d420f85be498a0dec0572e62026c00383912ae606f490e9262837b018402b80651d16026cab98e87000e008c08c8e7e80ab1d5c04d800700461ae4ab9874300aa4efc0af93f11f9e5fda0afc09b2ae6001c011805700c601847288e550232392202ac09b000e1ae4ab980570722018c030815f0b865ee40de8e511caa069c7248793021a01520dec3911f7e3c6c02b805f0382055c78e8033009a13f20afc09b2ae6001c01180570e86018488084bb345200bc0af81712f2a059408d84830236018408c8eb70ae238ea0b2c0611d563a947198571144228dc2e48a1c82bf026cab980070046015c03180611ca2395408c8e49065a391a08cc7930236296c2e38a488137008c02b806300c2019404d81cd03a6393472186b920ca17ba04dc023000e015cb71809a81470cb4832409ba25e1d0c726919b27e23d3c01687410be2018403380c90a4e148c31380a31275001e0118057023232940b2809b0bea001a04dc06300c201940ac9398800f015c031806100ca4e6408c805702e6026c003806100ca06f41bc94b31d0e057c73e9411066a396c9058e30837b09dc08c81bd04fe52cc16f948e837b057402b811907221d0c87b86d5037a505cbc19599009e0e920dec05f02ba2c140b285c309a613c4caa41658daa017c4a69498823309ec08c805702bf0184032835b1cf9046601180570e8604640af87532d4a68a413d816506ee5cc20afc1190046015c3a1806100ca057c0de827b2e623a1c1ac820f0eae68a2107c05700c2019428a97591d0a396c3008960837b015c011811902cb3edca4786b52671057e031806100ca3f249cc411980ae0184033806504f63a0a051d36d04ae39ca011ca51004501562c689b68047008c02b805502b6057c36c839100be019c0308065096652e42af94991d060b9480c824b04f22c141609569283901562598e4c80470e443a180230f66154a011c5bd00ae0e44031806100ca138c02a8023034a390cbdc8e490c36393403180610a6212dcc268e4e80ab018c03284da80471b5c0af85bd00ae017c01180b5016e58dc02a873b2ea6028c35d811880ab008cb1b80b7016a1d0c2de86d702be015c1c8805f00c20594ba984b90146046413c86b90066083c9b1804f0a1e03b40de87552b421d041978e9d1cba01544b041bd8dae6084c7981bc841f12e402b85bd0dae046435c80b70e8610d41c88061323e682c50f96d329f6083cc1099e9037b06f424b86a6841f1d0c3aa95a10e820cbc74e8ea30e0a3a3208cc391057e0af49009a0a81475d4c25c86d70b7a0e443a181e702322c6c27582791e36440c05182be82cb0e4402b815b0dae68642de805f00ce018403285af1d063a9c75d82792252046c0b2962f0232079a0b2c06700c215ac71b411b938628dc1cd89a880470e4402b815b0dae686402f806700c2019410d801b00461cec39f85ab0b5e3a0c75d85990d7a09d47578a6934423ae408d9797041e38dc73085712495046e5088b808047017c02b85bd0436007436b815b0722046c08c8165054e008c35e8275096e079a153c6d707220184032862712760a9c15f82bd31f23a04745944f0c9639b2153c62712761d0c2de84350722019c03082750d76079c2d88ebf0a463abc3208ebd0eca3a6a0b2c6d700ce01840328a69054e3a0c35b8164854f1b5c25b86b922060af210dc6d702be056c1c882f1043600cc27582791e365e6c53498a084371b5c0af82f102b600c4a1299a28237057c0ad85bd00ae0e4410781a924021b5c1608375061d028e3aa90f080af0e443a180a30f66154c02b808f0236018c032829f043627b4cab89aa8437018c033877304364e3214fc06300ca279ccab89a48437232c43288c91a5e599c4d1411b80ae018c03389b1147a34bc43188c9271a282a052cd2f1341028e04782850136028c0528063053e046c02b82a71396086c4f742a780c6019c03080650c1e22649d386131375046e52d811b13f1015e02b9408854b1744510429f80ae023c2de84950bca023c031806514a2138c15386251ef63e54152829f05c65ef459b462580c6019429889f913464f4443289390f3227a2153c08f054e14c430dc9f90736268a153c3910e86018c03380651f363dec153829f0d72544c7c28fa30e063e343b28fa08bcb4f8c896979c89c7018c03289bb13421b2c9d74495811e27bc3658a5114b61dc44e5806300ca4f4c0f040578bca) (q (ReplayFast.packedGroup 6 0xc24748405b80c6019c0c5922d1f0609847b340578006015418d875700121d0ca7186bb2c9e5d6c2b04055800e0904001838b06360df4003800900aa0ccc1c1815d0eae1d0c02f822f00ae285c01994e302fe1b0a02bc00307160c6c1be800700120154199835b0706018403280570022399a02bc35b00ce01940c8808b0096015c810825b1fd9015e00e87432202478c0bf878f0eca127422a405586360e2c1c196b70eae1d0c033806100ca417473e94e32e22061c83080551fd2016c04591e300ad016e0328fe900ce41740308e7d0326015e0ad823513290156032806720ba018473e80490326056c52d82a5147100260018161000e0e2c3a18757063628d402b838306660d6c140954711f21d0c031806700c200243b2951306121acc26640099fc600240ba4023800e262c00187430eae008c02b80551389015e18d838b00be018c03380610b7a54cc0b083bf077a3e2c7238383096e316414086bb220e44da02ac06300ce1dcc4df938d119208fa011c0071316000c032835b046a008c4e287730d9a18ea011c31b2cda0dccaa389db137604343b895bd02a5000e04d80030046001c031806500ae01541ad805b27a20e6c42e887307a20be44a2405b80c60194b4c899c80ab018c03380651f164174af4908f0736015202bc7570006008c003806700c201944c4805b072a046402b8e9b20ba061c6df8fc5069a0f3c115979920d90466031806700ca39347bc9235046a3d9a02dc06300ce016c02b8f8a80b7019c032805b243a57a417c905480b7019c02b908e80130b6491640038046000c2e280070136002402d409b800e262c04d89a08013046c00380091b7e008c001851f02be21ccbd39687072a04644a4415f80c2019442282f48237001c0048dbf0046000c28f89db133a26dc0b2839512da046699096908013008c0038119000e018c032815f0046000c7e4800900c601947b9805786b6108a004c5c500c60194907839b0e9a1d3c7ba81d307960b9c7b98f69066a002478c400380ca000c02b811b129205c61ad90608237001c011805700ca016c031969880b7018c032898b13122674907874f1321015e01180070236016c02b89950b96264202bc0070046046c02d805703c2172c4d440578046001c02b80070046046c02d85c900c601941b68861113e05944e284b3279a26ea0b2c06300ca0db4430884900c20bd202dc06300c201944ed899d00b626da08dc023000e046c08c85cb00ad056e7dc905e823326744db809b80c60194b4c405b8b4e0db202ac06100ca276c4ce85ad136d000e0118055000e1ae46df86bb0006016c02b809b0232056c0b2893b304241420add653127629b48284119831e1acc3a181910f1e061c3b28fc70c0642a204dc0070d72000c02d80611d8e3b0438283091d29016e00186bb0d661ae402a851527c6018476380071b7e056ccca8e950e063b1402d85490136154202dc06102ca12442ed893a80071aec00386b91b7e0154011805b0006083c08c815b800e008c02b815b32a256140b2893b0dba29240de8a6682cb1d54acd41198a2a1aec35c8dbf0e863f3c08c87550ce61a84ce0984082331aecaf486b904363fbc0b881193042059210dcfcf0d761d0cb4f875706f5083e001805b000e015418480070046015caf485fd00c23a4c2d98ea88007016c35d86b3000e01540118743031e06440c393e30f1e015c79d85ff041e17f47e0978b0eca1c0c001420f830e17f47e081cb928a0bf44a7405b80b6015204dc0b51fde578a02dc061000e008c02b86b900b634e404d852b0396172c4c894671385072e4ed94671339026e35c80610bfa3b0a02dc0070046015c35c818727c617fc7e9405580aa1ae402a800700c6018435986bb00b639447d293e31f3e3cec3828f8680b70154003805b01360b64b09419389b24f6204dc09b27c6018c0308e551ca61c0c722409b80c6018404d93e31c7a17fc0e5409b800e14549f195cd0d42175a02dc0550d761acc003806300c2026c7278fa303963cec7c287031f4217fc7af80e30326016c76c8f970ac60ca417e89be8397008c00380568137015435d80070046015c30085310396026c4ed89bb0b923fbc4e241cb931a26747f785c91325026e03080650b390156011800700c6018403297311efa4f8c7bd85fd00a9015e031806100ca01564e58a5b03c226542d393d08047008cb52805500ae57acab9956f0d720f2402f80cb00c60194b988f7301ca0ccc8b6405780aa008c003806300ca015cb98809b1ee60d6c0e58f5901c6569c70b41cb80ca018c7ba806300ca0c247b883cf05f6262a0afc98b2d32268204dc023000e015402b87a700ca018c7bf809b02fe1afa04dc06300ca189c317893b30423ddc325978d1ed1015eb5287530e861ae483281d3340a60da02ac0230ea6001c3a180550d7255cc8328fe5306d015601180571a5a1d4c3a1806100ca57acab981cb1f9e39f419686b50e81008e3d980070e86008c02a809b000e018c03380651ef20b8c0af817f2cad057e033806300ca3de4003809b22c6087c7b3822d1b7e3dbc01186b11e76057a04dc0070046018c033806520ca026c7bc8dbf31321ac435b8f6f043e3cec7b3815f84b23e0a04dc0070046015e3d9874300ab063c0c885e280471d4c3a1806700c201947418e4d004657ac8328f4f0d62) (ReplayFast.packedGroup 6 0xa004c91110ba34bc02989b0800f00244c586cd00c201940038911108a55fa004c00900062f3cc5b89db072a686c36d86dd0b0d0026003891110ba0292003c0030d3a1d843a589c280070484001894f0242000c003886b139626fc2b989c28007000c004802300aa26549c9881f10f2311202ac0230012015c4a24023846a0bf4030806500a9000e004800302420184032896f12ea008c11a8055912a1c8c9f64023800604844ba800905f225ba004c09b00aa001c01180090242017c053811100b616344d540a7940201f44df858b11824e4a04dc02300aa001c004800300c6019c4bf8979271a232c4328d2f12e2017e3d9839280ab018c033805f102e45d48ed8055004600246978bcf1355017e0018057127e0a444aa405790d6001a02ad38d0b36156c4fe40238012000c031806700c2008c52489870b4a2862011c02300ae0154004807d1472016e031806700c2169202bc05500120484031806700c2015c4e285a5024226fa02bc00700aa0024ac2809b00ae27f4003809b00ae018c0338065271a156446591750506208402d993500bd026e00386d70f72002403180611402026c2df89ed0d96111a04dc009000e1d0c9db89ab0222163202bc06300ce156c03282832dfe47c41ca86db291e015a02fc06300c24eec36b8007014e279a02dc3891351015600180231302000c003886b127d008e00480070006018c03380650bf601544c3897f01364f0c2e488cb10ca008c18d817f04f619d44cc8171127d0156090800900c6019c03080551492276c0ed93ab0ab628da02ac009024201549c98817103e21e430781db07bd0156004812100c6019c03089c52786232c410805a8013015408c800914b628642b98a368013017c02a89b707120024003411980be277c08c8bcf03c1046602f811902fe001c3d9874307124edcb0b85a32c05017e02a800300be261c4ef898112f2000c2b9897a80bf017c03180610236277c0a9807c82370154031806102a6286202fc05f2726205c8ed8d2e80bf000c090806300c2017c4ba40558006048402a811b12ea056c48089a1002a270a0adc11b024201543b889bb0b124f320a9d3a91a5d046e031806500aa046c9c9881723b64f4440e889f10421dc40338061274e177c4f889011361046e02a87710006019c030811b12024f944bb411b8006054c02a409b80060e2404d811b02a725c4011897b10ca449208dc06300ca4e4c40b91db27a204664d485731349026e001812100c6018404d897480ab1b5c003874300060484031806100aa25d44e587b90b724edc04dc9a100bf34bc431881f00b74eec4df40558dae1dc400380550712240402d89ef149a1b3c03380611212227c267842d00f9016e2dc95e080ab001c02a81e100af21ac206405580c601949e8885d10e65efa011c0030242018c032897127a225d2004c5b902fe5782003c0090242275c001898500c20194003899b0d9a0bd44258849103e4e4c52a89df113a29c2003c0070d922982003c00900ce0184003881d102e208444f91db0ef234bc3b889b514e224044ef89f7274e2952003c003130a018c03080068013290c5098003130a018c03093bb00c6019c40b91750b1d001e9dd8a128007000c03380630046210c8ba80070b1e290a003c0231092000c004899b000e277c53887710d9a2422011c0030012266c09085d313ad00260118a51000601544fb806700c2290c00488c7113e298436784cf085a284a02ac023000605ccc9f80070242275c0478a6100aa290c00488c5118e23943e88fb704621b2496396f118be24ea02ac08f00be05848b4941b1c9a5cc40f584ab28ed008e0018173327e001c09089d700be019c03089b51a5e218c46480091486277c538839b004627dc04784b30abe3a9cb4a8e4c804734bc8ed877532690026001806300ce163a003c00314aa00245218023119621940038d2f1369001e0018a550012290c3b980071336008c464892502fe05ccc9f806100ca0c6c02a8a710b9209ecc5b8a6113321b3c743808f13ed01560018007179e266a011c063244228c2004c003000e266c0048a5113690026090800313ae001c4cd806300ca1dd4697858d2b4a21748ed810d046221cc8d6993513ed001e001800714861dcc09093ed13ad001e001806300ca001cb4c89b4800f000c09089d70f3a59b451a89f714e20e543698771281d000e09085650012000c3a187570636015402d800729c60462003c0550006046c1bc81590046001c033806100ae3a6c753835b01363984a0881cb1d21026e03380610135015e02a800302360de40bf805704fe0024011800707161d0c0338191030e1e3c3d982492b0a056c1ad815282b7423c7e283cf20d9054e03289450022072ccbf90ea82370154001831b00c6019ca05811b1c9a3e2c19992351ede096c7b3411b80b61d0c001831b0eae538c004805502331aecc75405b82fe015c001805506361d5c004800707161d0c031806700c200640ae961700b61cec08c835b1f16391c35c81931f263e3479d87051f0104662f7815d00c6019cb50877f0b860464d148aed1f3904660ae8019016e5d64a73819e80b7006402f838b005e4f240ae831b0eae1d0c03180672c9e2ccc35d83351f15015e003800300aa0a04004805711f209fc011806700c2016c726837920a63a9c730809b879e))) (q (ReplayFast.packedGroup 6 0xc2417d823704823fc41ad8ab6814f30645b780591839016e60c805b183e029c60e805916de1b240338911179e51945dc40a780b6307c05386db20ca0f041f340a780b6307c13983e7179e2dba02dc63f0f220a4402d80a685231d3436e88f12859016e36e867f0d920a4402d870c85231b7433f86c905221c3c02dc05b11f90a4628281bf0e9a1b7433f86c905920384148886d07460fdc42a840b336a23bc02dc8e300b5102e12c91e887ef1d3436e867f0c46239c47695c1258d08f61c593c8837b08f40de40a5814a2ee21f3cbb9062a29ba1e5c3a72f26078c60c43b98f5a4c7476a424d905a09321d7c06712221a74479958b0ee6054a033c3b1075e0ee495e86eb291a5a048fa80cb0f6a3884a41874b0ebe0f2c2df85450c3e080403343cb87720ebc34e83b113a20e54c3d94831c421d2cc598c251f5a47b21dcc3af07621ed4a4187490e961c7438b8a2d0dbe02d4b3f8cb10402160c63194c1293e2d2cc4d8c9087633884adc43af8d3a47cca41874b1c42338a1c9c58500f90df6b1a97a486f721b4148437396ca2f8a1b6d6390e2e1c8c8ec4147a4ae58a2001c003028d0d760018ad886b3000c97043438006661217ac00329150b8e001834285b3000cbd942af80066162153c003237d004e0018012854b000c3fa429f80062372149c003239d0a4600187f28513149c3d388408287050c02a428385f60bfc5bd4277ab3e095a125c5e71661092661d89cc847f64f411d8c78845f2e843b887730eea1c8c6748cd517da277c66d822f169a076cc8d9214845f0e2c5d082fd0d9a28cc66d822f06e6170c66a877321f60e5448487790fa221ec90a81d500aa67ecad48a172b5e4f2436d87110a5614d4b778c62845f336c1c58ba1192614c4670822f19d208fc3b9966d19a908fe11e82fd0d9a4f6ca528f552df219f41348395016261fc4b586e929ba0e02117c2fd0d9a1dc434a93da845b6274058422bb12e1e0c4b1421ba3121a92107d5cd07ed072e17d930e837b1b44999419f8f22064e0c980ad02a5064e8c4819f02a6090411d86c900c61a4c3d9874308ce3054184815f08563fd40c9843d21ee06f20cfc19f23122aea0cfc06302a6026c215819f10d6017c0dec6a91775067e0a9875300c615fc9ef835d071a28eccf64193a22e2c920c8d3471aea21cc9eb402b8eee00aa0c7c11f010105fe65a8b51022262f2031c0631c4205fa0c5c691317d061605a80b7195505fe65a857719a105d670f8c6480c7054c0b2806319e60254c9e80b113c2650a050c23b014105c607c885b2359018e0a9806302ca003a031c15302ca054c0b88ba719e6694c1348a2b00c62fc20b8ce21174a1a74c3b940c82cb05940b887b321de4454218867d06b62bec57e82ff0c6d05c68c483a7157505966298acb10d6318c2b98c6a82bf0bec17f8b7282b733acb6f8c9682a733d4c9e81518e3e1c8c11d8b5c82431b340ed9624823706147f141198f6e0ee4a6180ca814f306460f9565183502961498c18813732d411d86950d92026c7998cb8813732d48c48c15015a32ecc9e4067a9e23382032c38f075e05640a881a3034a5ffca1a98ce80c334344ef8cfe80ab2c2c0608b1100aa2b04030842300c70c54c3d8a6f0161018602a80531581015602a8b0a80b71a14b02405580aa2bfc3b9993c80ab015458889df15e9015e08680f880ab1dc45858057150a05ec54c86c900aa0ec44808add0f9622cc69e8ae880af01541d883cd14a200fa02ac39b062a647454c805515ba2cb454291ed10e62144beb8ae880ab1b2c0d0402385f6346a004c8fd080d001ec2f8c468007000c00489112906008c003871d00c2019411a8894800f001c17e80238006002448894830e96264400180091222520c3a5806300ca008c5e789a90136289a011c00300122444011400980aa00240018057179e008e14480232905015e004885d0006520c3a58d2f1351015602a8057046a263a02bc89b108a029c02d80a480ab0024428800308160c92011c74b146d002642e8009014e008c4f38d2f134a24040118009014e246443d8a01118621440318067023608c419287290b35008e00480a7123221ec46188511032018c033806100ca4e3408c82310242008c02a93bb065609ec1c4897f021a594404794b3141e442473e402384622404259885d10a2238c00183250046015c39393690d3a53d2090c06700c6230c9c6885d103201844f68d2f2776268c52889768233019c03188c3271a2174001811918ca27b45288d2f1345046608c811b800e420c02a4119800e0f3425989010046023c4ec83910fd60dd49a540a7908a001c03080a7023252c44c74119814e2114003806129622634033806311864e344c9885d1032018469793bb13120dcc4b740a7908a0296003806100ca029a004c845000e01840328009014a029e17a8996814b019c03188c314164e3425e885d014e08c405240a78006319451e8a5100ad0296001869d10a20c9439182ae8013226c02d84bd00061a740048a1931120a7c5e7898e8013000c34e9806800f000c004948300061d2449d87470e96001cc3d8a36813708ecad2405b80ce018436793d48047217440c806300c234bc01140579a5e26c202ac8c310ba018c03380571a5e015202bc85d1a5e269202ad38d1355008e9dd89708013001c00486c93152) (q (ReplayFast.packedGroup 6 0x672c1c983a11c0a34c4262817712510e863a185310d2a33fa1c9c743330d0dfe4949225098e05da1b9ce091c0e5fa469a434186820c0a1b6d4691f9a0902099c743048204ca19dc74330a50c460638bd685bf09d4bcd926285870e6c9274171821a05c2041c083011262dc18d95c32796658c0ae8a16823b47ec0ea839b2a1d042e1848ff0814b2b9401083a7198d008601080a50216001c710811d00fa029c59f8cc50d1a1d2417f95b2823b042c08e99af00ce2444428810b1c420294beb858116a90916428823e823b001c3af811c8403019c488885123d266c20a3d1631b7e397a010c10b004202941618c650482019c48880a5058631941188bcf04021ddc0a3420180ce2444c08820104890b0e033891108ce1e4441a80630ee603fc47942ad80da01bc99d42718642656a0e6d2fb03c10296003875f014a04765e7800e814b07340038067123221ec48b87d112221a7408e80a704e20ab40528be2855b21448f49255230909c603389110d3a0dcc3ba88f325861b345c9411d839a019c488885d10a2042c08e823104e21604cd681e100ae0c8a138c06712225194cd7411d80ce2444428811c84031a74365836c839b073408599af0eea019c48888f30b0209ba0e6c10b00ce245c3e8891110a21a7403e81cd0ee61dd43918bdf134e2f5419299e704620bbc1b98391258a152c33241cd80ce244447986cb0d92321a08ec58100e9008601085830725042e085811d03230e440ba85c128ba526a0bacbcf2d02277c0c286de82d703fc67c411d800e1532085c10b01fe1a74033891113be047447987730e4605fa08ec1750d3a019c48887b513be047436d94eb0782521208ec0071222245c3e8879111e643743b9806308561c3c5c780a6821731940ba87b513be1d6c0c8968107821eac18d875b270e467c085816b0ac21adc08e9616832305d40c88c6504622144192837f0e4623ca0bac75f0eb61a740339681122221445e7817518ca08c413886df016e073405a89d1064a47a415683130afa2accc5196dd0d4a12720e6c69d00ce24445e7817504e21b7c0e68201055b3194118885123d25dfa138cc65046227cc1b641cd82ea31941188067122221440e6810d0655073636f81cd0a8e588c56441cd8dbe02dc4ef817518ca1ed43ad86d70ebe55a4a7d84bb32221a940e64175a72a1b7c2a287b528561ed400393950dbe1514043875b00ce246443d86d722325a0405a99bf082209c41ca87ab0f5a1ae435a89d1016e31c410082bd02ea1e1c028893d1a2a5b12138c75f04e2075410083d32e7109c62a2942a8493170421a4245a8ca2f62107c64b21350736b7e8484834b58eccfa4107834a53440d440858f5a149c3d5400baa9e0c0a003c007071e09243db875b2a2a0edca3e90b7010a52040fe93f700a65a041078fcd001653fa042c00714be0e3c04281070052005c26e949a820f0214003947d020e07a485b81f9114654543af8f990dee52cc35283030a9e09c4ab494fb093d041e042800714be42dca3e83b72a2a1d6c1c782490f6e51fc27b820f21720734a0d83032a9e480418883b8810b001c52f90b70d3a041a005c5c3071e495c0058c4b010a485c68e41078db61d7c26a4007800e091415686d5076e0924b1482c306ae041c1d042c3800e091462782adb0f65ccc0c7424580ce244402982490f22001c23380630ee6051e632823110a223cc8f4988a800f42dcc3d9835000e051c632824504e355a4a7b84410909091628d92a4828f001cc3d875f0676051c1c698350db209141f88deb2a863142122c1470db2001c1c697c1048a444c28d80eb2b9a11c48154007800e0916c3d9835135a0082003c7b7028e0e34003820f85be6802003c51b028e09c40a3838d2aea524c00341478ebe09140a382ad2c420edca8a8357041d001ea3e83b70f6e4e2400383fc855b60d4156801d31020082156c021306a5454c3d845f2545051e1228249028d0916c3d9835055a00a400b824528b26772156d87b2d0242dcc1a802129fe114c379853c84e30edcb4082c30196524c15694748493277c3af827104921b640838af4849342dc1db8271071a0924a3e85ed0bd6277c3db8c652ad251a47e6938907fa001ca7d8c731a0611ea138d4ff28fa17b485b89df13fe1bc4138842101fe019c34e90dd2b7109262de838f28fa17b42f583a304921edc36b94752b5a1bc41dd87aa849351f412494fe874751f412483a30dae53fa1d1d47d0f6e07e412483a309ee1e9c2de89df15f21cbc35e8d2d2e8e53fa1d1c30529fd09262de838f0bda17ac4ef87b7049212cc36a92bb0de60a246ff80cb2cee02141ff437fa3d22d8a148ceb1087d09ce1c4910d2d06395c10683bf06fd08de2c2857f197106464888066815b337c0568e21016102b65798237184e0644435835b19b202b45a580c119ce5b448af9a0917d619f4648877507d5064666f8b9f0322339c3b882730379064666f8b9f046e309c02c80b105fa0644139c69519bd08de8c48cdf047602c4033891110a247a40298bea815b32c411b8273015a339a139c1db02221dc446a86331cd22e7c43983df17d508de2c080b0814f306402d8e211839029636498bf17ba1c6202dc05b183602943508e2f156d02960538237179e029211bc2370d92306211bcc1f0ee2301434f94031831029e0538c1916de) (ReplayFast.packedGroup 6 0x514075872f0e5a1ccc33d851b0cd506dec808d54827f553c120946900161e14397872d0e661e1c3bd878330d64dfc98881410cf613ac10f94b30a36039c2a7861918860d5209ec017001604fcc35813d1abe09746b0413f802e04fc69d800b1a8e0ce412e8d42827f1d0c00b86a52a9e51a407e800b0f0e1dec09f835f036e0cd49a683fc836f1e143bd87431ace2bd42b191c515d22b9457580530d2e108a09fc743002e1a9431f94690016045c6b48d671ac205142b1810f01d6353c28c860d038e448c03e85f702320bfc7d9411780160ce408b8daf04ba373208bc339027e0904142800b0ac605246be8da5022e1f543eb91b70fc2536c9be8dbd246a349a0a4c13f06ae0ce419a825d014e36b41e78d7a827b04f422540fd87de632c07e85172ad2452a00bc0171bb600fe028800b0f0e1e0c12095690486111427484ea802f002c3a18dc7002e37ac35586a5092218fc6ef803f02670974000403f8016371c06c89411bde14449b94017801609946e3400b8292002c00b98cb07de60cc09940178016052489887850f06005c01f98a6802f005c00583ef087a63320a4c00b3196002c1f7814908ee38020a4c00b0273122c1f74133891612046fc412f807a00ec6ca40fd836e11e4159403fb1e213ca00bd8cb0017002c00b806d005201a4a389458801703f4099803f06ae360409c87870ef60fec1a28d63035e002c233821b0c7e196c3308def025e377a09cc1390266086c005413983da04cc09c80b3016e0db4000825b1b2104e601f80fd03da04e43c381330ef60fec397872d0f0605240e7934508b629a433d41ed82660d5c01f41d7ab72663a09cc13301fa00fc3c3877b05ba5c52099c0fd0f0a1dec903813305b6670c005813305b64d2c3a180fd08ce1cbc3c186a5061e4a7c32d80cd00ca04e4d1f86be82af03fc63241399af236446cd8d211b460ce419997811aba364c3ec81af05b104ce005803f026604e43968785270a055c010874300ca344cc9e998e82af1d0c3999a3f04561a9209cc00b02664d2c07e803f08ce1d0c18482850d4a0c3c94f863f019a628cb1b8139347e553c0f681571b6e370c0eb8d3283db36d46e08d3103af085c166824d2f01055e6c3850500fa055c68f922509920dfa0abc1b302ae0d744948d23059a34920abc17302224c446a18d45348a52843ea4139807e04cc184830f314658dc94f8285269603f423381391af236746cd8d210c024894494807d098e13240bb4139807e04cc18798a300c904ce39787832f3503f601f80fd240a0b7416d872d0e664a041a640fd807e07d41f283f108ce1e1439987870ef61e0c07e8d9131a60904aa783f9262234a414297fb099624a40bc8d7281fb00fc10180658e8625f411d95b919c100fe3968733007e019409581ed07e20f941a781392a9e03f2095c0e92485019601f800b025605cc3a1835f026634a4c6980652bb904ce3a1867d08ce01541c2892929e208d4688412b8e860fc4d0b40658e86019402a40fd8e8601546c88065847653c201fc00b0cfa1d0c02a803f05de1e143bd8067122e1f4407e955d0e2900fe3a18af4801700fc3a1800b245e0c14099400b82660c140058133007e04ac3a184670e5a1ccc3c3835f07c21a740338d89122221440ab835500ca49c428181d72d79055e19c81391b72553c12d8d9e801704cc010803f08ce0bbc3c287870ef61e0c90381ed060a0f8434e80671be6362448b87d10016047c66594cf2b7601940e88e0d0f2655c2032c91b1add002e033891110a21a746c492070f0a1e1c3bd806500164d740e48d6f1236140a005c69d240e002caa78157283600446cf43058d3a37aa0f6c0c7018a1cb439983f107ca65cc1a741d788b658c428d849c82671d0c01f805482571d0c3c2877b01d20f12083c69d00a900fe01f810703ae0e9c0eb812b007e1e14397872d0e861cc4c2986772c6204cc28d86f50a42149c8fe85b10d3607b46ce9559252907b63a1823b331d04ce0eb8133025704ac34e83a703af1cbc3c1979b061d04ae01f810781da127201fc4670e5e1d0c3c1979b03da481c93089150196039401f8021001e0bcc1428107025653ec34e8d351c120e842638df882571d0c007828508ce12f434e83a0820f008407480e50e86003cc519637240e1cbc398810718ca603407f83ae820f1e0c3c382bf04f23edc3c2810706fa2c6a01fc72f0f065e6c0f6920724c2032cc51891508ce039407480cd0e5e1e0c1b981d7304208c4aa79a3f0d7e625cc849637007e362469a8e091b8a36e47069781059a0b8c3ea403f807e1dc41d1403f8e8600fc07492070e5e1e0c17787850f0e1dec3988043060a6714095839521f60f44ca48873301a2144d24945b06550c163a191e9148221642ef8d0c83af1d0c01f872d0f0e1e0c7db82bf04d209e40eb9853338a197c35c83051bde1c046f143738f0a1d0c3c1839309f26522182c72d0ef65cbc19983390f560c146c28d65123645f2182c7750e8664f439241d78e8600fc3c18787057e0a143968d191b120dcc69a8deb1c12010cbc098210cbe1ae449481d70fb20ccc70782d91be507b61db87830e5a1d0c1d3985327ba04ce3c3877b06ae04cc1828fcd0a1207b41fd43b78d3a0e9e1ab8dea87471d0cc8c40738e8601ca1d0d2251a690e4e3c2878309f21d0c01f828506e6))))) (q (q (q (ReplayFast.packedGroup 6 0x8ba0afc79100c614d41e0812f2bd6171430288df10f60f645e7815e836f2d4c02fc19f16a101163c88063078204bc6178c2920ca14d436d869f008a23f4389805f02bd01160978851316e2dcc02281ca82ff05fc5e7817f06c21e44031812f036e16145d141b78f22018c0db8585185106de0318067123221ec48b87d10d3a4354b5d92152d0e141c29b82d703620dec1d4417f80ce244c48881530ee205fc0cbd2c3298a2e920bfc0671222054c3b8817f12320c6c1d786c7025e4b0c6158c8f19d505fe9618b5082af1a5c5b3414980a61d742df87bd0d3a1b5498c99a10db6564c2e294d527de07c430c413f8016065a097c053025e462408d80671222001c9dc8152825f462408d869d025e2fba09ec23102ad04be18a817e824f64f457d411b99e62d4c65c81198222078a08bc1111971043e24e849f2c56115c22241078c5e00b4140832104e220bcafc40fd8d0e53e2039c43716b101b645682a4807f562403e40178a4a4bb2005c0fd00e600fc00b806d020e1e0c0058787048255e400d82bd2ad2553c3a18cad04ca09746da8db90d56119c6dc863f021e36bcc5a87d5110a11a46d886590e0a36ea087d2bf317253ec6d88db3011e4974091888f021e350a083c0fd0f06002c3c3803f00da0904abc801b057a55a4aa780730c7e005c3a18dd31b7a3694656825f1bae1aac23381071b9a572cc5c94fb1ba2023c92e8123111e351c087c7dd2ec9041e01e84670c7e01743ea91b729b503f600b800b01fa090410f9235050a090c028810f1ba6349c0838dcc821f03f410f824300a209041429235007e005c12e8db51a4636bc083c4c708fa489207ec03f00d901ce01f800b0e861a94c29813f1bad00fe005874300e61a94c2994551bae00fc00587870f06087409e407381fa045c0878073002e0904083865b007d041e1208106822f01cc07e80170cc219b470487051c1d043e03980fd002e043c6fe8e010cb61c14701410f80e603f400b810f0cb607cc1f7849904a200fa087c28500e618fc00b872f0e5a1d0c33886ab08ce043c08b81191bf611a444387e126c2098469b84a51b4504663828072822f002c6568e0b1bee0b2c1a18de306660ce46f881bb1ad5043e1288107820e09846cd41078e0a09846d1407381fa18fc00b800b1bae374c330865b01b6373c6ec8473020e349c6e383330672372c6b082d703760d0c86380731b99041e0058dd71ba6041c6c684730f0e1d0c3c180710582003c1028021060604dc25e9225051e562a083c00b0e86094425282411b9a349c14284ae81fb002c13280171ba612241f7867d0e023d046ec4073b1723742032c56328c5005e00b8065001609941318d8c80cb1cbc3c18119002e0194036c00b00da05246c6406d8016098412d8da480cb005c0e7810f00ca06dc0838493025e119c039806d066603f408b87d5110a360406b8ddf1bb64dcca7e85111bce074c6f7411780164cb46be82611af103f60758c7680e70b9c249846700161e1c3c182b900e61f540938467265a002c3c287430f0609846be81c518b208141a0800e80e70b9c249888500e6119c6cb8d95080a60c4a7e844f1b323674288806f188e074c6d14073910a119c00582611b9e3734228856f068a3582032c1cf002e002c032849101f901960e781170936005c6cf863f021e002c3c2872d00ca150494b978d023601cc96f930121e9045e31f81168233145428d86bc821f046431f8017001606dc0e78467021e36346cf8d97092604bc6ca8405024e1f54442844f0a22368c32d814984ba362a093c00b27f63632087c1b70016079c0e7800b021e124c0a4410f823206dc0e7800b0936043c1308dcc821f00ec233863f001610141308dcb04b6371c6d2865b1bb21444227888f0fba4cb46be81ed024e07d46a38d6d021e18342b48dd483eb050495441ed85ae002c1a181bb067235820e7c1b7002e0fbc0e783ef001611dc0f3c2611b9d073e23b8d96836f005c083874309221aaa0a4c2611bad049e00580d9019e349a08cc017001603f408bc7430d49041e00580fd9bae00fe1308d9e802f00fc00b4073b1ee640a00bc017024e043408381190cfa03f400587850f0e1d0c3c1821d04821294abc82e10d3a672c088807303ce145c24d4017824e041c08c80170e860524c29863f022d0526396873306aa049c086810702320c1c33e872f0e5a05248708672824f04643a19853023203f40058127036e073c12f8da483a71e143bd82eb03a6670c14441cf84ca04620dbc00b0cda61ac6ad87031a8d052619d8118824f19f424d410782321d0c083411981fa002c3c287870ef61e0c09384911bae0464665986b027f09746dc4119848204fc07e81270922005c08c9569259104663c3800b0f065f04248810f1a56158c0868dd701b2145c31f81b707d205cc0a48d6f028a15ac0758e0d0c1a45bc0e39123023248220a4c00b0292375a0dbc0f3022e35ba09fc0fd024e34ac2b182310e862b94c5f8054824f03f4093849a827b55e4120412781fa119c00b800b0e5e1cb439987870ef61d0ca34954f0d4a18fc09e8127027e0d7c90081b7039e10041fe867b175a0ecc1da82892a0a49920e7c72d0e660f8c12a8c46836f049c0db413f824e18fc1209469002e002c3c38783027e05140e7821d2af20b8462381b796021b9c0db41cf824e) (q (ReplayFast.packedGroup 6 0x2c2774289801610d2138c00b346909560058b3284a3002cd18424d80162722110c00b044108f60058da0846f002c4cf422f8016677a116c00b14c908ae00594e2844f002c95d421b8016612210bc00b0ed1081600595448407002c8b241f9801624f20fac00b31d907ce00590f683e3002ca6b41ed8016106a0f4c00b07b9079e005927a83bb002c33341d380165a120e7c00b25690716005961e837b002cc2341b7801661020cfc00b21f1065e005930c8327002cb6e418f801645320c5c00b044d05fe005841882eb002c9cd416580164b9a0afc00b0829056e005914e82b3002c899415780161e3a0a9c00b0e8104d6b90818e825f0cbcaa641278dae3d74c5b827b04fa310cc6a4063b14e145cb44405b8b76005202cc00b2e79005602c9189002a016402d8c2910d62aea02dc06307de016400a857f00b5018e09384670182018a093c01500b24624615401580b200540cf80c102a5046e36481178d2a091417f94ba81f31a241f740dd81063eda054c39b07e5026e17f906e802b016400a816519a215d405240158016005404d8ba5072228fc02c8757079a054ccf780a90d8e38442e1808f06d62fbc27e995504f662dcaa7821124c2481c16e830f266e4c6ca0b959918b61f34c8f969d217d02a617f809b174a43ec0d0812e81370bf414283cd046a0c2402c82411fe20d6c57d408ba3e6246443d890f21b2244442e97b122e247ec8c99211015206e416880dd0a2646d202cc01500b203e4cec809b0116019c48c887b1222214434e8c2b05fe0f441ca98b731ea2fbc1cd91e902a608c40ba81271c22056a07cc059001d026e11d818b0115016604d808b01f2001c0a9805300b2055a04dc0530016022c07c800702a6005434b973d03c2160404d40f981f2014c5f740f98116001c0a980f9174a08d44a840f98116001c0a9869d011600548f9919129122444086823110ba03e47089464811733cc11d808b193233cc08d8429022d046e0458c9919e61b3c0318771334e21641928727257210b465c41178d26630a045ccf3048a1a5447e86c902361dc400a808b022e1b649479417046214ac386817104ea2cbc08695f6822f046c3b881bd174d022e210808b0d522fc2045c8fd02361e4452280150716045c3be815f026a0564038808b011e137c5d3817f18d24cec642966505e105fe2108269052d056609a817f022e1df400a838b02361e442e18a452932064ca5a81b704fe032c0ac8197189906de08d81170efa00542e1813502fe52d4a4c81931f6e2e9c25886c9148a05c4b5d870f185e0bbc0cb812d2886139c065873d08761a8c37786be83273edc5d384b1022e1df408d8791148a00540c9828102e2681a0c9c38b03261efc873971722d1064e1c5916703f20574a708f1c82ff1084364811b0a5643f438688bf0db602ac0584135802a1b2408d928f174e05fc14081930db61b747df80b1026204d429582fb0e29065e1c581e92bb104d608b877d148a005471591952b8604d20c9c1170efa291400a870d2d7614ac6178e2b232a643404584b1095a0eb411e417f822e1df408d8a45002a31a40b8870d2d7614ac6178e2b232a643404584ad288505c636d86dd0459057e08b877d002a0e2c47e86c90236170c0af801b00325664b6a808b21e60144295881502b213ec38690df0db61b7413f822c82bf045c3be8015071623f4522815f174e48c46348c8507060574c4386db340d057e08b877d0d92291400a808f04f6655463482ef190a1c3c9e586db2c1d049e0b88bb48237018c08d823719dd046e00581530f6a045c5f8801521f22e9c65c806319e61b34215869324a1045e00590f70029011629783ee802b011408d811710d6005208bcafb008a01540cf81530ee2049a02fc42b07dd011602f80670042054c08b93b3122624443b883af0d92065c022812fb4aa2fba08bc05f00ce00840a98117162a01141ca839b316e2c7a08bc69d0042054c3b88e292fcd017e09780a70aee3082022c7711222243c48c88f321b221eca799382802b057c097805f002a054c0108c2f079615cc610401582be017c097804517762c9400a8c2080bf01140af8117163e017c5a282ff16ad017e022815f022e054c02f802116a5017e022815f022e017c0a9411782fe064c0a980630b0a045c29a90ef0cfa076c62282ff10ee21e43e888db0e265b5c302411797e2045c0ed82ff2b69064e0ed8bef2abe33420bfc17f033e2fccc9e417f8d92076c0bf87710f220b0c1d78bf082ff054c03185350d2616145f8875b0d92076c4838775325a2364927415f808a04bc61481e10eea33ac364815f19de1a7471491f682bf5c8c0c94045808a054c3b8815f327a2d420afc00b008a054c3b8812f0636057c0bf89c716e662dc1ca83bf2796692486b8c2b003200bc9618da112625644616417f808a057c0bf8ba3316e002c0bf8ceb0d9201140af8ba31476054c18d8395077e4f2cd2490d7003200bc6d08ced0e9a46720bfc04502be054c3b8817f327a2e920bfc00b1eba0e240ed81530ee20c6cc5b93cb04f61b5c1ca83bf07aa4c8c91390d70bbe00640178da119e1057e0a9812f0ee264f46158771024233aa022c79100c60f040bf804519de2d3c83286db0d3e057c5e78ba282bf08d40ee8448808b05fc022879100c60f040db81db02be62dc5d381210af2) (ReplayFast.packedGroup 6 0x33fc0308135002a2d640c8ccc70eb60aea0b8c5fb03ad03a60748d0c82b305641214135879a040e61b8059186e2ec4029809717f903b66868cc70bf601843ad836101da30dc10191eb068e080c8f586c703fa00543da947d0b8a179c2f4880733fe07f41c785c1100e05340d19843220e1762076cd0d198e1ed40b983cd0206338409a80ed161607dca4f81458aea0fba09ac1911a19040e3da8c370b8205cc081993f033e2dfc6504103986e1dd47aa8bb081df66f466340bf82ba09ec1c388310d8202fc313981c81db2ec45c4877519421de443d8c370eb60e641cb83950f561b6c90a946701da14cc296835881db0bf421940cba8c62ff2039c3cd0b2205cc0398bfd07121b6413d810702e26954b0c80cb2ce903a607483cd001e69543b891ed10f65d244808ca081d30f345fe95a301d20f34ad191ec81d31dd4438887b21b25d34058862701d212ccca4877881d333843a787970db660043bc40cb8e9e3382039c79106c201ca061d5ef19c1028e051966d0029028e5e78bb101461ed4cc740a38ee6014c61b837119c207cc6508773071664d48ba81d7042e028c2e2966b31bd028ea648739067d02663458406810313ac16095992a9e5e0a013c3892ca22f1a012c6d90b7e063a00bc20923121aaa002c00521de005c01c840f091e07fa00bd11521de0014b40835b0ea6009c8328017228627740fc8331003200bc32881970102111200bc0172312445401383092bd600141ad9681019617ec01280e9014616fc30396070132047c88a835b21de1d7c07780c309da0aca074c025004e419488a90ef06b646244ef875324ce03a432d824c81d344541ad8025004e41949e795eb0c12183400280cb13be1d4c3dc875f0bf60d54276873d07de04d4d26821b056500960139065222a43bcb4080cb0b82028c0ea93cf03f6030c012911521de46240a890650db60d6c33e80171bea2a42061d0652dca196c07640a3804e419488a90ef000a0d6c0659189002e1ee430f9999266a0fbc7918011349d009e88a8017231243bc0518309000a124c23380272ae61d4c196815f06660d6c19a80cb13be1ee43af85fb018650acc1280e93076170402782b28187005c88a90ef000a028c8c4830906b60cd419980cb004a2dc40a8849308ce009cab983c7072a10844ef80150f721d7c2fd81d50c120f5c43988b112b62e1409a9a4d01860acc2ac949c8147445419990ef06b60cd41ca80cb2312005c1f7867d061213b4012852b02a25bb45484027802e462488a833321de0cd41ca80cb0cfa1b6c3d38027052e14ac99a802502a22dc4ba291ec804f1e9c00b9189000a1d4c88a832d02be0ccc877835b066a032c4ef87b90ebe17ec23399eb2b3a0c242e0993729b20aca002d11521de1d4c3dc8103000a028c98440058206005c8c48309222a21acb4080cb13be00543a987b9086211bc189831d065e0cc4196831b27e21ec400884231e46001416882bb004d040e00b9189061221acb4080cb21de19f43dc875f01c640341f784310a8e14fc07681030de6517a081c3ef0a7e151c2a0968113be00543b985fb15664a3486f8025018602b44f589531451028e95e86590146079a076da13049e532a065c241002f005c065911521de277c3dc80ed20ca55cc19986072ad2040c4f186d7046e1a9c15199930d8103b687780ed0dd61a9a076c017019651a407686f3298d03b607680170a3646243a987b9299218643c4878d28da35fc2a3935081db005c065860d0c2251a48e3401781da032c87795690206005cab941038f7211b2076c0e30196014412189df0ea609c2074c7b928561112071d0b5092e0fba065c0cb01c6039407680e9016e02cc05781ab0ea61ee488a8b8528566094b57878d020610c4c7981452dfa125c94e94d906b661a40e74145805e4474c3489dd028a073e71f8a81012a2a0a081d6af0f7250ac081984f25ca0b62081c3ef304a1ee4a1590b522ba6184c3489dd1dae0514b5f40e3819606ac8c4830e81971d4cb7b80cb056e0b0c07190f513be17a412540e38206151c877911501c61a9c3dc822d065a2742081c6d72dee02d45c280cb32ba0a9407182c3056e1d4c3dc81cf05b25154081849704a25bf418995e521de19f48c489df002a1dccbfc829505a20a2cadb410387de466485a40e38196276436c85452232657415240cb859a1e243c682b90b8216fcb7b82e72d02038c06585e72ae6683c14b40e3adee0b3417396810f1216fc3c682b90b820b843a980e300fe0c1412a9065060e277408181050d6e054a183c2cd0f121e342df85c105720b84071830528aa277c00a8773028a0a54175d93d299d095630b911513be1d4c4ac82eb04a90c16435811e85d70cd488a4255865a0d2c12a40cb819631bcb7442e78ea6039c30394c92ae6146c9a842e1ae424af421e8f6505b35c841f790ef13be117485a42d1814a29bc57342cd8f72002c43596f70f72462416680e70dbd0b36c1e861e854b5a048c487b905863b944ef90ef054a0fbc21885fb026a6934166929d24710b3615b945507de123c3af811f05650b0e3c499e4856700940618295022229f2152c467052e179c9729115054a189c3759065066657ca152d0ef08ce1a9a14bc9b92ae504960928a9482a330940a8993d1849015e8f491850462015a124c9df0029002e0058248851f))) (q (ReplayFast.packedGroup 6 0x1cce74233800e6522117c00732b108b600398168443001cc25421b800e64fa104c0073225080e00396428403001cb2e41fd800e32ca0fdc00717d907e60038cda83cf001c5e041d7800e32220e7c0071925070e0038c9c832b001c58c4191800e2e5a0c7c007175506160038b7882e3001c5db416b800e30fa0a9c007195105260038c02828f001c674413d800e341a08ec007199d04160038bda8207001c5b540ff800e2f9207ec007165503b60038b22813f001c5af4091800e2e82045c007169901ce0038b4080af1f2c48f916b23b6015a033c3792bd1008618d8152800f00840458e21256201cc03380070d3a5964488885110ba024404f80ed002a03f4c6088f281fb022c0038e2101fa2fecc458bbd05fe070a07ec0730b7a1a740338391000e38848f4811d046230d4ce395d3038617141778b3681db0084003869d2cb2243c86c89130116388407f94d31946327cba68c10813f0e442e1808f09fa027caa7824300a20134076896881230084003869d2cb2243c86c89170fa224444288067011601cc7108059012203f40c88bfb03c25b045f440fd90ba21440338021011601cc710805717fd0246010808b1c420c0c118809123d22ffa048c07300ce016434e808b000e38840c88090813f1b5c3178f1b04f20b7c15440678042022c71092b100ce24440b588f281170084039838b000e014cc6d808b0dae294413d80dd01065944aa7995531426074930934b05e25664cd2408b80a61532039c0211c4201cc02992b10d3a001ccdb91f701162cfc2bb8b488117019c488885100a638840458be3027a47a2045ce210aee5f5c5f440739c4201cc07e8bc480e7019c710809f0bc2019c04f891110a238848c297d716b62c9c033891110a21a7403982851c422c848f48233011503f603998b7072a0e2413d8067123221ec71080070dae686c36d8f1b2af20bbc1e880fd186903be263800c80e70084077854d0d3a001cb2c891110a2040c7dd8e21000e08d45d786dd00a62da4beb807282071a740038e212912040c633805316d1040e0298bfa81df1a740039659122221447108b5b026e0caa048c1e101222fea05ac2fb05fe2dda048d80f17b101ce71097e1172501b631382ad016a031413f97d2804b1b5c31382752f361bbc17640078042009403683b1000e0c6cc718025063e0c4c033891110ba2144489862700e6005407f8325064e08c4086830318ca02441c8817112d209a413a808906de34540a6831101dd03fec45987881df638c08186d70c4e32ac9f784b480e70ec400398e30dae009418f831d06261cfc033891110a216e40c7832504623194144901d06a60e441928327046204341d240258762001c18f831b0e7e1a743138073004a03bc6b88185255d03be00383b10c4e0ab403980ef07de009418d85bf063e1cfc3ae80ff011e0e4427e822112d103be36a976d01de345207fc067000e0c6c1d88073004a160c04fce211992029c0ca8b3e80e73884003831b063a0ec436a831300ce244442886270ebe659c00784b304060ebc100809f064d001e039800700db1d7ca7f800e800f001c01086d500e6189c3ae815300ce243c86c89170fa21a74710875f03ae03bc07f86db039e01b4a9e40ff8c4e4ff4c9996b90ac204140848149028d01b600381d70bf60084710846700e6019c48b87d10d3a073cd0d81bf097a019c48b87d10d3a3884bf080ff173a1c3c38685d506020b2403641d7804238840398067121e436448b87d10d3a189c0eb8fef0db6073ca9e97e12aee2ea20ebc02100e6189c3ae81530aaa019c48888c31c421d7c00a96b9243e16542cb84a1029a659c0a4d60d001d001eb4d807300ce245c3e8875d0d3a38843af800f0d56001c02999a102921b6c0e7d6cd176501ce1d881cf004a388425e85fb00ce246443d89170fa21a74010971330462f1423380ff05fe1d1c527870f07b247b437286e301be01ca0e7c69d1c4200845e2996b2b1507160a99963106210741c4883104f607120cbc627055a02d406282752fa506569d98be2832347cc488885d10a2522402b9a56830b019c48c887b122221744288e21187247b402b8395146a2ffa0bad955231e62da0b8c6d70572065415f413582ea08f2036c06d0a71040e059818481db03b4a5c808d048503be2a085bf09624eb2076c2791f5d03a6382907081970e3c2e18226818716c400a40a385ee2962039d43d055d018621383ee8027663c00980610205004e5ac8cc70222004c03980ca80272d640398bfd0026331c08880a3002a1564c2a97068147663c3638061186e08bc1c6999a80e701840298c3680c30f340078061002634340518b5901d20054039994880c301840098d0d34aa03a406180148147028c1e6800e81470184d2a80131a1a33843a780e930aa45fc49c887b07a20bbc0308a6301066552030c01301d20f346868bfd0e4a0c5467098550e9e54748bf82ef126224e4428885d349647a41b48b59046209a41438bc91761004e585998f026a028c5ac87b500c230dc4ef801503222ff46638ca10ee665244b9817706260c6418b842f084a004cb0183c129d6225c2e286db01de5e4433a94671761028e051879101da2ff209ad98f0f6a338409a81f7293e0fbc2ba8cc6826b663c4ef80150f6a01845ac819117fa04fc007406180a61edc3c88bfd02e2) (q (ReplayFast.packedGroup 6 0x5cc144826d0f7e004c41f85fb315620a429981de810f09e43b8808680af004c0c48057045e64f202bc18902e6015c0f382b501760e4410b8189046d02ee07f879104f2040c05d82fd097a23cc7aa8873242a08d403dc1b11212212421f90eb0532044c16780d100f60ea443387de80af09e4007877500ad02fe17084f881771dcc1248236811707e40fd808b03fa051cbf78150816347a4048832a800f001c19140878f9645ac11f801280130024042c775001764f40094009801205740048105020608d4009824b318610b407f4009979e0414119800930f222cc07f8559010a07843da800b01220262042c0ff0012041436b80130ee610b411588f7322a02c2004c6d7179e004c1248233020a0784125800902b609f404881e2801308ec0f39457001101fe168803280c708dc13c946280974d5c042833c805f164c7c44027aaf20874ba5402180c6152200cc01f06364f2c00c8fb7004203ec026802e80430064caa827b071259447db8231316e0c6c9e595fd0dae004c00f8027066e498498d81150042189cc29954f025a0b8412782330ee24cca013c01932aa09ec1c49651004e48140a1402780323edc118995506364f2c1c4827b2bfa62dc36b8013003e04041a49839005e0144108816f0466071431386a530a637b4999401986364f2c13d83892ca257f4c5b86d70176007c0388027010e0064046804b00fe60e411995c3024e2db4b4782df0e760bbc36080c30a3661a413981811bd237746c18de52d863782043c01f004e0c6c9e5827b0712594436b80bb005e0424080813506166282017c31b279609ec1c496512bfa1b5c05d8a17070e628408a8134804f0c6c9e5827b0712594436b80bb003e009c00c802f02ce021c04980b7017d021e36b80bb004e00bc18d93cb0212006411e8167316e05341ca827b07125944afe80872b8612b4360851b0a4a041c2df82030402165c4648937311a04f2083c6d7017608f495684430d4a675a013c27b003e0e24013810718d26672013c31b04f662dc19b86d7038a285c024802682df016c17084f281db3a747c681791e0502668318012812303b408880fe80eb080ca9d404384f2062402181e7067e42ca021c27d0b8201d40218099100e062404882370ee60d8c19f94a881231dcc3bc887b0f1a1e2404883d102920be41f98170813301d40c4827d01fe029c08e839b0121010e2e0827d0ee61de443d89090fa21dfc3ad80430132029c03e8cfb23d902662e0827d0ee6063c021891f22ea01d43c48189269e1284c8880b10132308c12695808133201c0a6877312121f448c081d502de02640f3416fa8c601940868367296d010e2e0827d0ee6247c8ba8075031e070c9a784a1097e1e24c8881cd02de010a0e6c7890d7a188457b8012838714c403e416f8db61dcc375816f0161063e13e87730ef221640c485c3020a54c40094091a2564b8c3b9891f21b244ac38d828a80eb0c342e0827d0b8601d40e185c7039d01d6365877f0b8a1d6c3d683950b8209f43b9878903121e3403a80910b8e308c1f981e0812309f43b9878903121e340fd83f302a101d63b9877910b2247c8ed80910b8e308c0e68075031e0a1c87d409182a2503c048430d8b82080413e428b8f1225743cd86db311d07a618d82fd10f621340f4422b885a0c32011c627004507a652e90ce83af14845124189803e0576029800e817f289498d40698e761cf462e82e6803f2f3c1c5818900b2170400f940902c20574c5b806706ee1b5c05f81d7077a01a4caa92052daa285cc50875d026a08ac17641d78dae007c20b8fb68313062413e8161071609ecc338289070201bc16f85a10f7d0626a04813d029a0624009820103f255948f88c5f01610626009818903ae04f43b8966883af053409e93c309421b5c02980be8313053409e81e9063617240eb9415119224dc0c4875d0c4e07120f4c27b0dae023c2e181f329661efc0f4828a827b04f408e8573028d05be345973e825b60e40b780b322ae04b400740bd818e02dc05e99f884432b5c567405580aa04341ab972880ab462402a8220868308d40c84055a99a462402a433f8476004a100c201027a171c0a3401580b60b8400a405d88ce017219dc467089d0c9e233844c864311dc1f7431989020fba18bc47507dd0c4629a83ee860f11fc1f74305890e0fba181c57907dd0c062bf83ee85ef16442fc42ed8b2215820b7c59102dd00562da801485cf16dc00a42e18966005216fc4b700290b662d4801485a312e400a42cd8bda0052164c59f00290b062d5801482cf059c00a416182c2005215cc55d002909f62de801483ff1a840ff4239863608e206ecf5d01b9020e7ae827c80d301a404142b38f6611ba157c6c92de10a9636a850c8547001494d40a5814a332214bc013222a340211cd7ab04710a2ec6b8b8a84ff0324cb442798d92004a13ad3c714d65822138c69307dd02a605480ec84ab07848dd90b283030e5418d83830ef243ec0a6882101fa08240c0425190ba21448f4944b25f5043eaef810e849f054c128809f049e0474367911681bf0e741cf83950ab205cca05814d100e43943c983cf0e22037c1ac4007800e62ba009c0070025050e003814280ab001c02a4043800e010a058c00701610626003818884a3001ccba424f800e61b2126c0073399092e00399c4846f) (ReplayFast.packedGroup 6 0x1ce03b83091dfe0904778807705fe690202ac00721de01dc003810300e65c8404880551e2609940838eff1dce481c2fb8f110bfe0412039c0771e26042c1328eff240e001c0398091135e17da085d0ef000d04264d7800680e7024402a8f1300d6042c0398f150212044c78586410d2a342a089c1ed08c9042678881090ad63b3a085c007021201acaf5810b065a0acc0aa407381223c4c88180728217001c19a95ea812301dc789926100e7099477f4055800e26bc04881091e2601ac02a8f110b96041c7738695000e01dc1ad80732945015603b879102121d3c78985c5001258dc1878eff0e120152084c00700d60d6c789869515e1041e03b82651dfe481416d825f1df1041634a8d008207040c1908f0a820704148d081031e26198477c8105081e58fc12d8ef0820b0c647844103820a041c0818eff00ee49849724107862e3c2a081c103020b0c1c7844103ab1e1c0c78a40ff80ee04aa07dc0fb01e503f6b0e800681f701dc08b80a681e7021c59f40ed810e29ea048c06b000e0d6c04840dd8636502c0a6946102c10346003835b00d5031603b8150815f01dc9ad409b84b6098c826406b800e01dc05780c50d4201ac8019115013604dc068823b18720bfc83786d730b60372068c06b200608ec076409b800e01dc0579115018a1a840359003013603cc856981d0dae41bc12c80d10001026e03b806b0136400a079c00700d61b6c88a8f1b01ba001c05780c50d425e3412b80a900125dc2076c00700ee02bc88a80c50d4201ac801981d20de0964d2880010dae03462bd822933e50316855806b04c6400a035c007015e514c0039115000e02bcab4954f018a01ac0e489dd0eae0344854930b067a1344160815881a301dcab480d10ad2426c23280c924c25124b2d906e81a302b4068906f01bf01dc17f815081a301dcab4981d289e4984856800108ca083a035c0071e861d5c0358e2302b2090c10e954a80d7001c3ab95692a9e08c4062814d00d602bc8d1873f063634540de8423006a012478188331d3a033c07981bb28a20172062c077018a400c068809b8612026cd2040d1818a034406ed5570001034600380c5015e514c065876b0efa1e0403b99e281971d5c00340c5a8d255a4aa78241018a13840198213043e087482f800700ee0a1405791151f1a596c83792070556486c74e9091019e00dc135925f00b903167c680510092013484b8e9d01da3c0c06791b08177001c03b831f005a1d5c12b83512ee65d7a058d115000d02be00380b1015e447a058c0b10175030e29286f88177426c18b86a7215502c618c91a1212d02be18c8321212e426c330800125ea555a054d945000d028e03b82830215027e03b8241026e0a0c1848d8e813301f4680809780be09c45cd408b838e001c03b935f24ce00143dc820705ee02bc17099d4810f01dc0038087014e025c435835b00fa076c17f8c45011621c4c9e90d90606514c05296c11989025e04b807d00ee029c6228873048a2b9204bc007000a2bac048c0c115c9010e09c86cb0085022e03b8d83123a3722043ccaf010e01f4003886b15c1021e03b80a703b601dc05382452a55021602f83f480f71d343a780ac80ef46240034075ad161522039c007231230c403981e128c60e6c1378b2d335901ce6188771063601cccd68ba912121de448f913505fa3d543e8887b21b245d438e83d9072a037c0b0940a80e70c6c618877100e61de421f887b1e1901ce618826f011e03740ba82312c3501c6a8f91d51861015e02b9767160d015e2e8805680c70bfc5614059863241a202bc5c915dd015638187d280a7064c071404586620cbc00c4043808a560200fc3110395006600391890612004e00391890416058a007c46501c5002e70b8009818a462a003c085000e0024048800b00c5001e02980068017001c02a81e300250026003800b00121edc065400b810a001c0058059003e08da005c189010e025c0b84007800e002c0c2804301fa029c00c816b0ee2003a00cc18502a2003c3b982490ae6308a007c8d50025002e0218007041209e4a3181e7179e0062003c00f0016010c13c80190dae08bc003809f043602a2003c279001600641178057000e044449288b50ef221644b997d70e520264082400784f2002c00c822f0ef2216402b8111124a22d441086d712e654dc00387290842004c02f81830a8205ba003c8590032010c00385730115002e021800b00e21dcc1248b3a80e3010c0058009097a1e4402b82790ef221ec038819505fa3d5490a82350ef221648f4807a80e32f3c02182790ef2216419f80b08017015c13c811102ee206ca3184210016044400486d50ee60924170805b09f601c49dd95c9029a0784c33800e80af015c039823100ea00241e1834080eb01cc02b8019068101ce17f8057008601cc13c8075023a00643b881910ef243ec090807710f621341cf829107b101d613c8bcf032201d43bc843f10f62134b9583d880eb1dcc3918249064a01f442881db2d9d015e021807301fe1dd402b811d05fe1dd413c90fb31ba0e5403e83db00ea092202bc0a7008601cc13c818c8087015c004808704f204740a9804302e2062404bc0970291010e11680190292518c08690b302d60e440218b7f073208bc3bc887b01460f640ea81a9034601c40a693af042a006411782850086)))) (q (q (ReplayFast.packedGroup 6 0x42649f190df1d3203340758fc3006e06cc087403d837202c4b4f9a212142061c0589433213a06e407c969f344242841659a230926039c84a80d9007a173c2e68c94837301cc09540f981f25a7c0589a2121420b2c07381878e06427a073c50b225a124c84a80d9098a3a64073803d036606e47e18f89030e03c201ec03d021f0a7c3ea805c805f41ac01080b101c21c2c382909f214201cc10a972d0422000484e82c70a0a17f407c82fb021e426426184bf005e3a6484a8fc3270206cc171817310465112087c6b9120a416c84681bf342900be25084c3097e3a6484a9381030e00bc13e9099098612fc74c9095289a02240c382e70826111207cc2ff021d0086010820d30ae152410784d309d2082c05680f90d4e4294750866f213d008608a80490efe1df40ec80210419076610792f506420764835421b8ad2080a10bc6c10d8a1df439a8048832b07440ca4215816251542bd82e9019608a4154877d009101d628b8a6d00e9084600493e8841f0c8418c90948307014c0c1420d860a01aa105c145060601f20eec0cb009d00a601680290036285c14086be820b0c640824125b35a0952082c32120f902fe02d80be81a30cbc0ee400f801a01ac00780d1039e082c092812924fe038c330844b0209082e00780d1001a083410580e2841b003400780d124fd041618c810484175794230406180c2029a082c4d72089018602f806102090496007800d00d6048c09c83210632431474790bc80ef06f40088ffa80e301dc038406380ee018a003c125000d082603b8bc6800b001400340b580ee02d2015c02b000d081e03b9196840701dc5b8406780ee019a100c07728d507fe03b95a683fb01dcd0541fb83fe001a0fcc2b3000d07b603b82a083cf10c400341e180ee0e920efc0770505076e03b8210829f01dc0a741b5836a001a0ccc199000d074e5878006839f01dcd2341cd80ee5b4a0e5c077344d072603b9a2a838f01dc94f41c580ee49820e1da09000d06f603b8f22837701dc90341ab80ee2ae20d4c0772f6d068e03b996c832b295c003419380ee13f20c8c0772651063e03b97ae831b01dc20f418980ee5e4a0c2c0772945060e03b935e830301dc88641798546001a0baca4b000d05c603b992482df01dc933416b80ee69020b3c0771295058e03b981c82c301dcc31415db0ea001a0add827000d056603b981e82af6014003415580ee579a0a9c0772eb10546b8e800682935c84003414780ee5a320a1d5eb000d050603b934a827b01dc9604135a0ca001a096c76f000d04ae88f800682531d9c00341238eca001a090c7b3000d04763dc8006822b1d54003411380ee2ca2053c077014d043e03b8c0e820f01dc609410580ee3042081c077162503c603b820c81af01dc10540cf80ee2afa04dc07714ed024603b8abc80f301dc56140738d42001a02ac0770611013e3b6800680931dac003404780ee30f201dc07716c100d603b8bbe801f0034007803b006a012402780472e75013e04d8fdf04be405a023c06b000e01dc24e849f081e011c3dc804f021e014cd1595d080a70d6c003404980ee0c2401a4047800e01dc9308922806b00d401d902d001e097c844403b800e003c01a800d00d600ec16d835b008e4bf412b4047801e003401a803b00d6001c1ad832f093e01dca35804f2d6204d201dd08904c661ac7fd400f800e00d4006806b0d4201241ad803b30d651541978333001e3fec82b90790022662415b8423008e5d3a007c07724c20b6c0e982572d6200c4007403b800e01dc03586a10ec640b4930803b000e01ac1ad873f2d62014a01dc00700ee01ac1ad902d240e1d8c33e81bd1fbe08ec55f8055228600ea02ac077205a0c247da890701fe5ebcbfc403b80ee001c798806b0ec606f47ef803b0612498406b81af00ba1f543eb88010fc204a4078800701ae01ac3b2805531fe066c0ce82b102ad015600382850d4239d403c8173223a6314007404daad21192024c25b00d600d400686790cfa5e8400380770cfa1d94026835b0e2a66a402499c6809b001c33e87130db61a8486a87150656214443991ed072a41940268d0b175e2904a478bfa809b001c3b286dd31822ecc1ad8049833e047a01ac25d000e0034035804d000e003401a804f00920364177806b04ca098480b8fdf0ec61a84247857b06665154197901520163fac0af833904ee3c9c07881bb054d00d60248055000e01ac1328261202e3f7c3b186a104ae0cbc01a80e280ab001c006806b009b0d6c97e4049800e0034035804d0092112cc3595692a9e05048228fb50246127c07181730d424784985904a809300341779569009a4dfc120954f088a087ca598122806b03240c9400d800e040c02a86a10122003478780350486608426840358122087477c80cf04ba3bfa006c0cf1dfe0244006821d04ba3be2006c1030122033c77f80d9094201cc142824327ce00d40248f09001a642c48187e30fb20172067c09100e60aac006810326de033c02e80070206015404886a1289e3be4039829b1df60a143ea88391eb5024603b80070206015403998c91de20a14350806b0eca1d8c0488eff24c204141f681ab253e0c3c006936f019a096c77c805d03a61f5c1998bcf0fc257ac03c8f4f1cc5041677f8077000e040c02a86a1303a01cc36b985b04b63be2048c2611de1) (q (ReplayFast.packedGroup 6 0x643c354817b30b9008602581428037021c5a1400b87221b6404780808013017cc6140018016013400081dd0cfa0904014821502da0134004852b000200dc3b886dd016a4f6c36699da8017000402a40098002002408a812b00e6012402a803c80130084004800b08ae000412080cb00921df402a98f928aa5432005c0cb00b1002600080a900aa01ac005801b001241c400080cb009e009c17d8328801302a40588009021d009e0008241019601243c080b1015204948dd831b1732401200dc001048201542fe91bb2002086c7f8400b80020154005801b004e032c02782150053000412080552a19009e18d80c9019601243c0877f0efa02a4058802904ae0d3429486bd042e0cf40338068803702a402e400b8192032c024877d0152000402a801b2cae0a94250800a803702c410380cb00921df40278001042a1484bb487c903e9000601b87710162009c06580a900020124027867d004206e403d8047018e13fc0e2801b0db6146c292852700d600e4005802f081201d43ca9071126224cc16388e30132159c038813d069a0c4c47a86470432035419d4071b2c6034c317807081330384163840900f6031405683270c8e221c8e5888905265e4425384a904b20e7c31c84c127fe335a03ac56901be02b201cc0cb009202c401081b90036011c290851b018e02dc064877d0f0251cc3bf80a9004e13cc3f584f909ea10e407881a51a2a48ec1a880bb020205a200dc0cb0092011c027802103721dfc3be80750b8a006c29d97cd0072667a00dc0750b8a011c0e280a9004e000404c800b01b2128483a801b0a510266023802108ae06e406580490efa009c05898f9017a09ec10387c880eb011c0e280750a2e148c03580e9216101d602380b7016201d41038099024e42c204cc02100ea02c40238207016e026429d8127333d026602381c5016e02a40138001003601ac09380e880eb032c0248047038a1df405480270f921af402ec4a1095a002a023c0cb00921df4013804700ba050416e87c902e10176065804f0042011c24880270002542c0138001004206e4065804f008e124403a805d013215a405180ac813309748384075804206e4058816300e90176054802701625d82023c04700ba01d60658021037201243c0877d004e02c496f94292ed20a3a02ec04700ba00840138f1b2a1a01c6268824280bb032c01081b900b301243be80b100b1011e0658021037201243be80b1008e01661798464808f02a405880cb009206ec2fb80210372058c035877d0f0251cc0138001006e011ca9185fd0276096cab484d11a2a0d341ca8070808f00840dc80a9015a011c67e85731989011e0608036804302a40238020809b0454095807300920474026804783460832013c047004e06ec0e29272804f011c02c80cb00921e043be802680b3032c02780a928aa091c0398020808f032c0548049009e1df43c09473008e51540398661004206ec0e289430a01011ea3982bf057a06ec0e28943289e01ac0398304806f00dc02c81c5037606e405880a90bee01740238d0b1a0a1b24c9e81170bfa37a202ec095015202c404e4059815202c404c803703460c440354037806e013608a812b00e6012401ec11d004100de01e867d016200dc0238d0b05fe1b246e49402807b02c401b812d1a0a02b42b98ccc806f013403a803701620164000803d2a1a028caa782e5018602a402e94b3262206040a581592f11030e01b86d72a9e02c429584d105e209fc25080a9006e02c400594b30302039c3019788809b016401e80c9009a543202cd455019601243c0877d004e00da01ec0b100b200f4a2481df026e3fc204ec29719c615cc05240758152008202cd50d00b202c4d1080c300d60c142688243006e087c11186d731410166a86976f00020274051807500b21244247956900d641a4066846481cf025468040cd8a461474838906d0bfa234a02cc20d00b2145c9664075819602a4024877d0efe1c1403584910be601d2051c0010146027202ec0b100d606442a4969f0372688401b803d00020774248809d00ba028e325950a80bb329c68580470d96045a00dc54903720644017800b0c96128400d8569015900de0588241026e028a00dc021037202c4a19969f20e268840999455042d002e0178021037202c407380f9001650ccb4f912d214606fc86f93e334460b2c06680eb1d3e061c01b805d0faa20e414f82f5035e06b48498f4500ce05541a2906106c24fac000400b816200840dc802f01ce03e403581950036000416381b3037e58dc10890a70016147c0c385f7238607447a341bfa162428c35786b50d720aa20d9c0b1004206e407c801b001242c485186af0d72241405880cb069a012418e87812af233e410181df0ada1f4a00dc0b10036002417490b0803706e4a2a8257003600b40658049009e1df410a9886832b01ac0588021037200bc073870501f1061e0588fc71f8a002428f810f908206542fb40f9a0da41c428f96372866002c10888410bee01ac7de907520ce074416b91c31e69039e0178021037202c42b480ad01b2372483680df00d65a7c28a9a21309a41d47de85ff0dba337206fc0c50bfa323466e86cb0d161b74b9f40d9805e15a406f403da8aa5124065974b009100be01081b9016241ac017806b28665a7c896909d34424284d1182cb007a) (ReplayFast.packedGroup 6 0xc6000800b0246067a013c0eb001601cc09895cd004e00c40f7801480631b5431382ad022a14f49f7819700da27ea00ac00b00e603ac09895cd222605740ea816f0052395c00a80ed000e020c211817d005b2a040608a86804f000436a8627055a002c091811503d607cc0cf8e588043004c3b8809e803309f4144400b8002006408a8129023a1e043bf877d00a60724a3980d703fe0084013818f011e002c22581a70382150a013c00100420454094811d00a6035c00c8781039a127424f84592bbe53eca6c808903c10086000801900a60454094811d0392035c0e5800b087a088456281392179007617f80a68033000408a8129023a014ca118001022a04a408e805301ae059c0a981ff0efa042c00c812f04a6127424d81cd01d6134c0af843b253202bc7a8895f1b7e4c6a00cc001022a04a408e810b00a6054c90480d70032000408a8129023a014c0a980d702ce07fc24f81cd01d64a640578e57022a007439f8e5f2816602ccd0401d8002090402a801c8033000402a8241003200760688fe28033000408a81290482123402a8053023a1e043bf810b2d6206340de801100ee3c947fe8eef0bfa015c282856b2185004e016801313c60004009810b019607ec32c817f065a04d2009c001000a014c02484230eea004c09080cb0032070c01991e90476118c0f680cf08662c0a00cc0010092014c211997f0755004e000801d00a601242118315072a004c1188325109e21448ed88730062386400c805b00650066000801d072a014c0248423062a004c1188325109e476c42888730062386401c814d065a07e41e383c9000a03b401082e705720064ab380e3006651a42a140218002014c076804908460c540098231064a213c8ba80050242032c250802105764d3c53e85c714fd008600080530092108c18a801304620c9417080328033042c09092f509260144120844502ca1b6405f40138002007419681f900a60f1c19a8395000a00b400c80130282071c07184210042009c0238045094200dc170800100a603b40248423000a048406588b7057600fc0c48a7d21a650048f640478db200da022c01d078e071c0a084f9006f000400e82ef00a601242118395006e00cc28140378002014c07681890222624453c40278f121e34104402180020124029842304d20a740b0846b04a221cc01b401d8002014c00280d7008e00b409a801d05ca03b40109235038e3e9c14a81ab0ae600fa010c0010092014c0a18135003a1adc0269239000a011c35c80cb05ca00b40e98e5f036e60ac01082e708461dd43c6805b021619f401380d70cca38fc1778a7f26f629e2013c313046200cc192402180020014024812100a6032c0768423057629f42b98a7e803b0004010804d005a014c0e9801d304203d4013401d800200b4010804d03a60c4c0a180532472397c024982b003a013c17080330a060c9411d94ce80670004024805308461dd4bfc8852803b0004019802d004201340e983130286014c2e280050242032c02581bb003a4cec2508045011a0adc1188325109e03b48ba934e808b000402980292c8e643cad88594803b00040a180050196048402581bb01661dcc019801d005a008402681d30626014c08586a7026a075c8968c070d86134415b86c70052643c89a4033800200b4010804d03a60c740a180532472397c024982b000a0484065824300b2012c05c80b3037600cc6348093056e011202cc04f00de01fa027c6c30f120b9a026c001005a032c18f820506a90086000813500a6001406b8049008e00b4065873b0e7a0d549b5802103a6553c01486f30d5a1ad4173878d04120154c87814f1dc23b7412c8eda80930004016805301960c6c1e081b5026a0d5435b87a2808f0004029811f02f2011a015c71f0055011e0008049008e0484029811f021a042c027804d19f2518c211404d84fa089c0cd804c809f01240868773009e518c21f823530c9013e000804900a665fa026c6d505c25cd405f40498002014c08f81c302420a24af280470896067416180cb03ce53641c8837502825bf407140478002014caf2811f000a048493f804701c6068c2a48105033e06f2023c10b0242032c0fd96fc806347b404d402d8002042c0298333026a15ec97e80010196042c19981350af6062c0a1804702f23d3c1148225006200b4002805305da0b6416682c90d861e2c0a3404780020ccc19c80cb021604d42bd818b02861874029800501ae3c5c93c8229044a084c018802d05da00a416c86c30dae01540a7990f1da23b7c7708ecb1dc603dc1b282c510250086000812101960cd4b0a8020807b00040298010807300040298833084500de8f68188804300140908020805f1dc4021400d810e047c01780ff000206ec0e28055039e00dcbfc817728c6108c0f1838903b608e456d800d01ca03ba017c001000a021c08f81cf1a9200bc01c81d5006e5fe447984e502ee23f411d8221161a05244fa8b08806f001408e85bf03e205442118503006e21449b88b0c80730474ada83d9084621cc09f97f911e500be08f824100223bba014c285005200bc17c811f00aa3524146402f8052029c0178091000a01e43b8828c806f03f4042402f8ae60312014c189050a0154120823505f2363c17540278002047c02a831b065e09040de801108460a546c794cf0312))) (q (q (ReplayFast.packedGroup 5 0x2417f80f3060200540798111004200345814009802e002c0048021000e50ac29580270d9203ea013c23b000219f402f96ea8013000433e80210476002403e83110235006e00980970182006a010c00b000200843648027014e0094014805f00e600b40f98065006900b60008021014e00a402f8073004a046408940298016008411d80010cfa1b2401380a7004a1aa431e88eb10b200a4039803503e6571408940298042009c36480010cfa08ec31e88eb10b2005c003802904760cac0868a0f002a0622014c00b002e001c01086c9000219f411d863d11d6216442686a9004e12f4053805504820cac0888029007607cc0814029814e0bec14c8fa906020792013c021000219f4053802700be2e6a013c0010cfa029c01280730142041a012c0950042005404a8027150218fc0128013161a1b743b8800b09465cfc0cf97f8804f0bfc00a801302e6047c0438111012a18fc00680d7030a3b840b18eeb0dba2c32012c013004a005404a8b0c804b009436e8771002a000433e80952d922a52012c09500430054067401d83e6002e0058000802f1a9c000400f80e6000600a8013000201e406080ce8003005c000800f021200742258192802f003c009997f0756108c1c58017004a2c34010993c804b1dc43bc803d03d1005e54a80c115350006bfc8013000201e40678771325d000600097f9001e004c00b8025161a20ec08b40258ee20bfc87d891f034264f41ca917508462b9406e81571605007636c808f0722170c50781a9034e07f40ff81532a9e13ac40a8e56801f03b400e8111004a047c009802903c62a5458680cf03da25943b8800d01ae06147748ee10c1604e425181bb0e0e065c2a1800e804b5fe40768013019600a400e811128c6108c0f18157161a033c5818a950ee209d200ec0130059005e0ab8001839e000200ac0530001002e0918000800f00040038015001601cc21e80e30cc2005c00e825d004e01548848201038a316c0124027860a41fa00ec3052089005e00580730631001e0008053003a005c00580730052001c000800b002e00742df8123002a185436c808a803b000400b805301ad005e000800b00e6005c091819f05a60054000805300aa0c1403b4017801601cc00a80e30cb244c40554015801601cc00a80eb0082005c21e8105004e152400e81f7000a19f40f697f90476018c3b89138804f0bfc030401d8002002c039801503064a9200ac001003a00c40298014803b007400586c7004e1964330811500e62df200ec00b00e60c64000800b003a09040399427004e145c295867d03aa00cc9728ff48067241c0b5401d803a002c03981450405) (ReplayFast.packedGroup 3 0x141c001840306b1001e0048013000e1dc43b9800b013d001e006993d002e001c00480210086007400c8015000219f4cbf8a950022008a00ec10d141e006600a8ada801b64f400980190012008417f8043051a0074006815b0602326a00ecbb3170e00745b49497242100660098018803708ec015993c8033002401080010cfa00643b880c1003601f4021801f190e00345c9401b81821dc400485c1004e1b3400d8b92804f00042e0802105fe19f40cc4019814a1b2408b8aeb0a560c440ba807c8017002c00c401b80160a22006c00b033d002600d8013002a00240108adb005e2c32004c00d00120054540400d8042)) (q (ReplayFast.packedGroup 1 0x1dc4c9e8b088003009400080a51a160014b0040018476006c6668021000219f417f86c9048a045c41b887311fa036c13391ed2a4e0abc16a81b10c06) (ReplayFast.packedGroup 0 0xe003c0128001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41730 : (runProg 6 (evenMask 217) (s41730,get4 s41730 0) p41730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h26 h28 h30 h44 h46 h56 h64 h68 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41730 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R Z7524 u28 28),(R u1 Z4 1)⟩,⟨Z802,(R Z4559 u106 106),Z802,Z802⟩,⟨Z1658,Z5579,Z1658,Z1658⟩,⟨Z2463,Z6646,Z2463,Z2463⟩⟩,⟨⟨Z286,Z3635,Z7713,Z286⟩,⟨(R u117 Z1067 117),(R (R Z4745 u12 12) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z5697 u114 114),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨Z2668,Z6975,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z424 65),Z3829,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z4882 u12 12),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u7 Z1981 7),(R Z5842 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2884 56),(R Z7130 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4095,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),Z5250,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2254 44),(R Z6310 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3203 126),(R Z7343 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3458,Z7572,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4595 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5617 u107 107),Z1712,Z1712⟩,⟨Z2507,Z6892,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z306 7),Z3677,(R Z7753 u28 28),(R u7 Z306 7)⟩,⟨Z1106,(R Z4815 u12 12),Z1106,Z1106⟩,⟨Z1871,(R Z5741 u114 114),Z1871,Z1871⟩,⟨Z2700,(R Z6999 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3874,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u121 Z1279 121),(R Z4973 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2019 71),Z6046,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),Z7195,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z700,Z4371,Z700,Z700⟩,⟨Z1569,(R Z5283 u107 107),Z1569,Z1569⟩,⟨Z2323,Z6395,Z2323,Z2323⟩,⟨Z3247,Z7390,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R Z7596 u28 28),(R u1 Z41 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4631,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1761 u114 114),(R Z5653 u106 106),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2619,Z6919,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z3733,Z7817,(R u71 Z328 71)⟩,⟨Z1128,(R Z4836 u12 12),Z1128,Z1128⟩,⟨Z1927,(R Z5772 u106 106),Z1927,Z1927⟩,⟨(R (R u117 Z2769 117) u125 125),Z7028,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z584,(R Z3976 u12 12),Z584,Z584⟩,⟨(R u91 Z1379 91),(R Z5019 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2067,Z6114,Z2067,Z2067⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7250 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4434 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1592 91),Z5519,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2390 126),Z6474,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3317,Z7439,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3594,(R Z7649 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z4687 u114 114),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R Z1815 u107 107),(R Z5673 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2649,Z6940,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z344 7),Z3775,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4859 u12 12) u106 106) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1959,(R (R Z5805 u107 107) u114 114),Z1959,Z1959⟩,⟨(R u56 Z2832 56),Z7071,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z635,(R Z4023 u12 12),Z635,Z635⟩,⟨Z1447,Z5222,Z1447,Z1447⟩,⟨(R (R Z2131 u106 106) u107 107),Z6190,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7307,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z782,Z4484,Z782,Z782⟩,⟨Z1637,(R Z5544 u106 106),Z1637,Z1637⟩,⟨Z2429,(R Z6547 u28 28),Z2429,Z2429⟩,⟨Z3373,Z7498,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3428,(R Z7530 u28 28),(R u1 Z13 1)⟩,⟨Z806,(R (R Z4566 u106 106) u114 114),Z806,Z806⟩,⟨(R u1 Z1672 1),Z5590,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,Z6682,Z2484,Z2484⟩⟩,⟨⟨Z290,Z3645,Z7725,Z290⟩,⟨Z1079,(R Z4770 u12 12),Z1079,Z1079⟩,⟨(R u4 Z1837 4),(R Z5715 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 Z2672 56),Z6980,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z431 65),Z3833,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4889 u12 12) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1990 7),(R Z5855 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2891 56),Z7147,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z682,Z4199,Z682,Z682⟩,⟨(R u126 Z1535 126),Z5266,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6342,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u126 Z3207 126),(R Z7355 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,Z7581,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R Z4600 u107 107) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z5625,Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6896,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3691,(R Z7760 u28 28),(R u7 Z315 7)⟩,⟨Z1113,(R Z4819 u12 12),Z1113,Z1113⟩,⟨(R Z1897 u53 53),Z5752,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7004,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z3878,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z4986,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2024,(R Z6062 u28 28),Z2024,Z2024⟩,⟨(R u57 Z2947 57),Z7213,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z704,(R Z4387 u107 107),Z704,Z704⟩,⟨(R Z1579 u27 27),(R Z5292 u114 114),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2332,(R Z6410 u28 28),Z2332,Z2332⟩,⟨(R Z3258 u125 125),Z7400,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,Z7615,(R u65 Z67 65)⟩,⟨Z917,Z4647,Z917,Z917⟩,⟨Z1765,(R Z5657 u114 114),Z1765,Z1765⟩,⟨Z2630,Z6923,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z332 71),Z3739,Z7831,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z4840 u12 12) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1940,(R (R Z5778 u106 106) u114 114),Z1940,Z1940⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7036,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R (R Z597 u68 68) u108 108),(R Z3995 u12 12),(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨(R u91 Z1386 91),(R (R Z5023 u107 107) u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2077 u120 120),Z6127,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),Z7258,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4442,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1598 91),Z5524,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2404,(R Z6495 u28 28),Z2404,Z2404⟩,⟨Z3326,Z7454,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3609,(R Z7689 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z4703,Z1023,Z1023⟩,⟨Z1819,(R Z5679 u107 107),Z1819,Z1819⟩,⟨Z2656,Z6948,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),Z3782,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R (R Z4866 u12 12) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1963,(R Z5816 u107 107),Z1963,Z1963⟩,⟨(R Z2851 u53 53),Z7080,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z646,(R Z4042 u12 12),Z646,Z646⟩,⟨(R Z1469 u30 30),(R Z5229 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2194 44),Z6206,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3119,Z7320,Z3119,Z3119⟩⟩,⟨⟨Z787,(R Z4519 u107 107),Z787,Z787⟩,⟨Z1642,(R (R Z5553 u107 107) u114 114),Z1642,Z1642⟩,⟨Z2437,(R Z6559 u28 28),Z2437,Z2437⟩,⟨Z3380,(R Z7502 u28 28),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,Z7547,(R u1 Z17 1)⟩,⟨Z810,(R Z4582 u106 106),Z810,Z810⟩,⟨(R u65 Z1692 65),(R Z5602 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6884,Z2495,Z2495⟩⟩,⟨⟨Z294,Z3661,(R Z7736 u28 28),Z294⟩,⟨(R Z1097 u30 30),(R (R Z4775 u12 12) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1850,(R Z5720 u107 107),Z1850,Z1850⟩,⟨(R u56 Z2677 56),Z6986,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u26 Z459 26),Z3859,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4903 u12 12),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1996 7),Z5887,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7164,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z687,(R Z4219 u107 107),Z687,Z687⟩,⟨(R u126 Z1546 126),(R Z5270 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2295,(R Z6362 u28 28),Z2295,Z2295⟩,⟨Z3211,(R Z7360 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,Z7587,(R u65 Z33 65)⟩,⟨Z864,(R Z4615 u107 107),Z864,Z864⟩,⟨Z1734,(R Z5632 u114 114),Z1734,Z1734⟩,⟨Z2576,Z6905,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z319 71),Z3708,(R Z7767 u28 28),(R u71 Z319 71)⟩,⟨Z1118,(R Z4825 u12 12),Z1118,Z1118⟩,⟨(R u117 Z1903 117),(R (R Z5756 u106 106) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z7017,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z3882,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u91 Z1370 91),(R Z4993 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u56 Z2044 56),Z6082,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2952 121),Z7222,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4399 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1583,(R Z5301 u114 114),Z1583,Z1583⟩,⟨(R Z2342 u125 125),Z6422,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3263 u125 125),(R Z7413 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,Z7631,(R u65 Z71 65)⟩,⟨Z956,Z4655,Z956,Z956⟩,⟨(R Z1789 u3 3),(R (R Z5663 u106 106) u107 107),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2640,Z6929,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z336 7),Z3753,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z4844 u12 12),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1950 u46 46),(R (R Z5790 u107 107) u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2790 62),Z7053,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z620,(R Z4002 u12 12),Z620,Z620⟩,⟨(R u91 Z1391 91),(R Z5030 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2081 u120 120),Z6146,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3032 57),Z7277,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4450,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5530,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2413,Z6510,Z2413,Z2413⟩,⟨Z3335,Z7481,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z247,Z3614,(R Z7694 u28 28),Z247⟩,⟨(R Z1049 u53 53),Z4731,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1824,Z5685,Z1824,Z1824⟩,⟨Z2660,Z6964,Z2660,Z2660⟩⟩,⟨⟨Z387,Z3787,Z387,Z387⟩,⟨(R u20 Z1183 20),(R (R (R Z4870 u12 12) u107 107) u114 114),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z1969,(R Z5823 u114 114),Z1969,Z1969⟩,⟨(R u117 Z2865 117),Z7090,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z651,Z4067,Z651,Z651⟩,⟨Z1475,(R Z5238 u107 107),Z1475,Z1475⟩,⟨Z2207,Z6247,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7332,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z794,(R Z4531 u114 114),Z794,Z794⟩,⟨Z1649,Z5564,Z1649,Z1649⟩,⟨(R Z2449 u107 107),Z6582,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7560,(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z4587 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),(R (R Z5611 u106 106) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u108 108),Z6888,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z298,Z3671,(R Z7748 u28 28),Z298⟩,⟨(R Z1102 u30 30),(R Z4782 u12 12),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1867 u68 68),Z5730,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u20 Z2682 20),(R Z6994 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z477,Z3864,Z477,Z477⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4935,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u71 Z2012 71),Z5947,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7176,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z693,Z4235,Z693,Z693⟩,⟨Z1556,(R Z5276 u106 106),Z1556,Z1556⟩,⟨(R Z2319 u46 46),Z6378,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3234 u64 64),Z7375,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3517,(R Z7591 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u26 (R u20 Z878 20) 26),Z4623,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1739,(R Z5642 u114 114),Z1739,Z1739⟩,⟨(R Z2584 u58 58),Z6914,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3725,Z7801,(R u71 Z324 71)⟩,⟨Z1124,(R (R Z4829 u12 12) u107 107),Z1124,Z1124⟩,⟨(R u117 Z1914 117),(R Z5766 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2761 117),Z7022,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z541 u107 107),Z3886,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1375 91),(R Z5006 u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2052,Z6099,Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z7241,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4422,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1588,(R Z5511 u106 106),Z1588,Z1588⟩,⟨(R u126 Z2377 126),Z6442,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3302 126),(R Z7424 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,Z7641,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z971 20),Z4670,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1794,(R Z5667 u106 106),Z1794,Z1794⟩,⟨Z2645,Z6933,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3759,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1158 71),(R Z4852 u12 12),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1954,(R Z5797 u107 107),Z1954,Z1954⟩,⟨(R u126 Z2818 126),Z7063,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z628,(R (R Z4014 u12 12) u107 107),Z628,Z628⟩,⟨(R u91 Z1427 91),(R Z5045 u114 114),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2089 57),Z6163,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z7295,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z773,Z4466,Z773,Z773⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5536 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2422,Z6530,Z2422,Z2422⟩,⟨Z3353,(R Z7491 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z268,Z3618,Z7700,Z268⟩,⟨(R u117 Z1056 117),(R Z4740 u12 12),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),Z5691,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2664,Z6969,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z415 65),Z3824,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1193 20),(R Z4876 u12 12),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1974,Z5831,Z1974,Z1974⟩,⟨(R Z2876 u120 120),Z7102,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z657,(R Z4083 u106 106),Z657,Z657⟩,⟨Z1487,Z5245,Z1487,Z1487⟩,⟨(R u44 Z2247 44),Z6294,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7337,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z798,Z4551,Z798,Z798⟩,⟨Z1654,Z5570,Z1654,Z1654⟩,⟨(R Z2453 u107 107),Z6622,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3413,Z7516,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R Z7526 u28 28),(R u1 Z5 1)⟩,⟨Z803,(R Z4562 u106 106),Z803,Z803⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨(R u44 Z2472 44),Z6650,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z287,Z3641,Z7715,Z287⟩,⟨Z1070,(R Z4746 u12 12),Z1070,Z1070⟩,⟨(R u4 Z1834 4),Z5700,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2669,Z6976,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z427 65),Z3830,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,(R (R Z4883 u12 12) u114 114),Z1210,Z1210⟩,⟨(R u7 Z1984 7),Z5845,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2885 56),(R Z7132 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4103,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),(R Z5252 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2256 44),(R Z6311 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3204 126),Z7347,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R Z7578 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4596 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1713,(R Z5618 u107 107),Z1713,Z1713⟩,⟨(R u57 Z2509 57),Z6893,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3679,(R Z7756 u28 28),(R u7 Z308 7)⟩,⟨Z1107,(R (R Z4816 u12 12) u106 106),Z1107,Z1107⟩,⟨Z1873,(R Z5742 u114 114),Z1873,Z1873⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7000 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3875,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u121 Z1280 121),Z4977,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2021 71),Z6050,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),Z7202,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z701,Z4379,Z701,Z701⟩,⟨(R Z1574 u27 27),Z5285,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2325,Z6398,Z2325,Z2325⟩,⟨Z3254,Z7391,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,Z7605,(R u1 Z42 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4643,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5654 u107 107),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2620,Z6920,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z3735,Z7824,(R u71 Z329 71)⟩,⟨Z1129,(R Z4837 u12 12),Z1129,Z1129⟩,⟨Z1928,(R Z5773 u106 106),Z1928,Z1928⟩,⟨(R (R u117 Z2770 117) u125 125),Z7030,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z593 u68 68),(R Z3982 u12 12),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u91 Z1381 91),(R Z5020 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2069,Z6118,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7252 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4435 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1594,Z5521,Z1594,Z1594⟩,⟨(R u126 Z2394 126),Z6482,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3319,(R Z7446 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3595,Z7665,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 (R u4 Z986 4) 20),(R Z4688 u114 114),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z1816 u107 107),(R (R Z5674 u107 107) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,Z6941,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z3776,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R (R Z4861 u12 12) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1960,(R (R Z5806 u107 107) u114 114),Z1960,Z1960⟩,⟨(R u56 Z2833 56),Z7073,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z638,(R (R Z4026 u12 12) u114 114),Z638,Z638⟩,⟨Z1459,Z5224,Z1459,Z1459⟩,⟨(R u44 Z2151 44),(R Z6194 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3106,Z7309,Z3106,Z3106⟩⟩,⟨⟨(R Z783 u12 12),Z4486,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1638,(R (R Z5545 u106 106) u114 114),Z1638,Z1638⟩,⟨Z2430,(R Z6550 u28 28),Z2430,Z2430⟩,⟨Z3375,Z7499,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3430,Z7534,(R u1 Z14 1)⟩,⟨Z807,(R (R Z4567 u106 106) u114 114),Z807,Z807⟩,⟨(R u1 Z1674 1),Z5591,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2488,Z6686,Z2488,Z2488⟩⟩,⟨⟨Z291,Z3647,Z7730,Z291⟩,⟨Z1082,(R Z4771 u12 12),Z1082,Z1082⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z5716 u106 106),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6981,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z436,Z3837,Z436,Z436⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4892 u12 12) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1992 7),(R Z5856 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2897 56),Z7153,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z683,Z4203,Z683,Z683⟩,⟨(R u126 Z1536 126),Z5267,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6350,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u126 Z3208 126),(R Z7356 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,Z7582,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4603 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5626 u114 114),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6898,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3692,(R Z7761 u28 28),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z4820 u12 12) u114 114),Z1114,Z1114⟩,⟨Z1899,(R (R Z5753 u106 106) u107 107),Z1899,Z1899⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7006,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z3879,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z4989,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u58 58),Z7216,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z705,Z4391,Z705,Z705⟩,⟨(R u91 Z1580 91),Z5296,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2334,(R Z6411 u28 28),Z2334,Z2334⟩,⟨(R Z3259 u125 125),Z7404,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,Z7624,(R u65 Z68 65)⟩,⟨(R u20 Z924 20),(R Z4650 u114 114),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1773,Z5658,Z1773,Z1773⟩,⟨Z2632,Z6925,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z333 71),Z3741,Z7846,(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z4841 u12 12),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1945 u46 46),(R Z5781 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7038,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R Z3996 u12 12),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R u91 Z1388 91),(R Z5024 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2078,(R Z6130 u28 28),Z2078,Z2078⟩,⟨(R u57 Z3021 57),Z7265,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4443,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,Z5525,Z1603,Z1603⟩,⟨Z2407,Z6498,Z2407,Z2407⟩,⟨Z3327,Z7460,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3610,(R Z7690 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z4704,Z1044,Z1044⟩,⟨(R u44 Z1820 44),Z5680,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2657,Z6957,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),Z3783,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R (R Z4867 u12 12) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1965,(R Z5817 u114 114),Z1965,Z1965⟩,⟨(R u117 Z2862 117),Z7081,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z647,(R Z4046 u12 12),Z647,Z647⟩,⟨(R Z1470 u30 30),Z5233,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2196 44),Z6214,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z3120 u108 108),(R Z7322 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z788,(R Z4520 u107 107),Z788,Z788⟩,⟨Z1643,(R Z5554 u107 107),Z1643,Z1643⟩,⟨Z2441,(R Z6562 u28 28),Z2441,Z2441⟩,⟨Z3382,Z7503,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3446,Z7550,(R (R u1 Z18 1) u3 3)⟩,⟨Z811,(R Z4583 u106 106),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5603,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2500,Z6885,Z2500,Z2500⟩⟩,⟨⟨Z295,Z3663,(R Z7738 u28 28),Z295⟩,⟨(R Z1098 u30 30),(R Z4777 u12 12),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1856,(R Z5723 u107 107),Z1856,Z1856⟩,⟨(R u56 Z2678 56),Z6987,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u26 Z460 26),Z3860,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1235,Z4924,Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z5899,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7165,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z689,Z4223,Z689,Z689⟩,⟨(R Z1547 u90 90),(R (R Z5271 u106 106) u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2310,Z6366,Z2310,Z2310⟩,⟨Z3231,(R Z7361 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R Z7588 u28 28),(R u65 Z34 65)⟩,⟨(R u26 (R u20 Z866 20) 26),(R Z4616 u107 107),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1735,Z5636,Z1735,Z1735⟩,⟨Z2579,Z6908,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z320 71),Z3710,Z7774,(R u71 Z320 71)⟩,⟨Z1119,(R Z4826 u12 12),Z1119,Z1119⟩,⟨(R u117 Z1905 117),(R (R Z5759 u106 106) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2755 117),Z7019,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3883,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1372 91),Z4994,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u56 Z2046 56),Z6090,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2953 121),Z7224,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4403,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1584 91),(R Z5302 u114 114),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2344 u125 125),Z6426,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3291 126),Z7416,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3566,Z7632,(R Z87 u68 68)⟩,⟨(R u91 Z958 91),Z4666,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1790 u3 3),(R Z5664 u106 106),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2642,Z6930,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z337 7),Z3754,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z4847 u12 12),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,(R Z5791 u107 107),Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z7054,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z621,(R (R Z4010 u12 12) u106 106),Z621,Z621⟩,⟨(R u91 Z1392 91),Z5034,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2082 u120 120),Z6150,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3045 121),Z7284,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4451,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5531,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2415,Z6514,Z2415,Z2415⟩,⟨Z3341,Z7482,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z264,Z3615,(R Z7695 u28 28),Z264⟩,⟨Z1051,(R Z4734 u12 12),Z1051,Z1051⟩,⟨(R u4 Z1825 4),Z5686,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,Z6965,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),Z3789,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1187 20),(R (R Z4871 u12 12) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1971,(R Z5826 u114 114),Z1971,Z1971⟩,⟨(R u117 Z2866 117),Z7093,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z652,Z4068,Z652,Z652⟩,⟨Z1476,Z5239,Z1476,Z1476⟩,⟨(R u44 Z2243 44),(R Z6254 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z795,(R Z4532 u114 114),Z795,Z795⟩,⟨Z1650,Z5565,Z1650,Z1650⟩,⟨(R Z2450 u107 107),Z6594,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3388,Z7513,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z7564,(R u65 Z22 65)⟩,⟨(R u1 Z828 1),(R Z4590 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1701 65),(R Z5612 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2504,Z6889,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z302 7),Z3672,(R Z7749 u28 28),(R u7 Z302 7)⟩,⟨Z1103,(R Z4783 u12 12),Z1103,Z1103⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5732 u114 114),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u56 Z2683 56),(R Z6995 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z487 u90 90),Z3866,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4936,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u71 Z2013 71),Z6030,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z7179,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z695,Z4247,Z695,Z695⟩,⟨Z1557,(R Z5278 u107 107),Z1557,Z1557⟩,⟨(R Z2320 u46 46),Z6382,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3235 u64 64),Z7383,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3519,(R Z7592 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4624,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1751,Z5645,Z1751,Z1751⟩,⟨(R Z2585 u58 58),Z6916,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3727,Z7806,(R u71 Z325 71)⟩,⟨Z1125,(R Z4830 u12 12),Z1125,Z1125⟩,⟨Z1919,(R Z5767 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2764 117),Z7024,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z573,Z3955,Z573,Z573⟩,⟨(R u91 Z1376 91),(R (R Z5012 u106 106) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2057,Z6102,Z2057,Z2057⟩,⟨(R u121 Z2961 121),Z7245,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4427,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,Z5513,Z1589,Z1589⟩,⟨(R u126 Z2382 126),Z6446,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3303 126),Z7427,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3589,(R Z7645 u28 28),(R u20 (R u4 Z160 4) 20)⟩,⟨(R u20 (R u4 Z973 4) 20),Z4671,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1797,(R Z5670 u106 106),Z1797,Z1797⟩,⟨Z2646,Z6934,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3762,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1161 71),(R (R Z4853 u12 12) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1955,(R Z5800 u107 107),Z1955,Z1955⟩,⟨Z2825,Z7068,Z2825,Z2825⟩⟩,⟨⟨Z629,(R (R Z4016 u12 12) u107 107),Z629,Z629⟩,⟨(R u91 Z1430 91),(R Z5046 u114 114),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2095 57),Z6166,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7298,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z774,Z4467,Z774,Z774⟩,⟨Z1633,Z5540,Z1633,Z1633⟩,⟨Z2423,(R Z6538 u28 28),Z2423,Z2423⟩,⟨Z3355,Z7494,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z269,Z3619,Z7703,Z269⟩,⟨(R u117 Z1058 117),(R (R Z4741 u12 12) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u44 Z1829 44),Z5692,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2665,Z6970,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z3826,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4877 u12 12) u114 114),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1975,Z5837,Z1975,Z1975⟩,⟨(R u56 Z2879 56),Z7113,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z663,(R Z4087 u107 107),Z663,Z663⟩,⟨Z1490,Z5246,Z1490,Z1490⟩,⟨(R u44 Z2248 44),Z6298,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 Z3200 126),Z7338,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z799,(R (R Z4554 u106 106) u107 107),Z799,Z799⟩,⟨Z1655,(R Z5572 u114 114),Z1655,Z1655⟩,⟨Z2454,Z6626,Z2454,Z2454⟩,⟨Z3415,Z7517,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R Z7528 u28 28),(R u1 Z7 1)⟩,⟨Z804,(R Z4563 u106 106),Z804,Z804⟩,⟨(R u1 Z1663 1),(R Z5588 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6654,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3642,Z7716,Z288⟩,⟨Z1076,(R Z4749 u12 12),Z1076,Z1076⟩,⟨(R u44 Z1835 44),Z5707,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u20 Z2670 20),Z6977,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z428 65),Z3831,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R Z4887 u12 12),Z1222,Z1222⟩,⟨(R u7 Z1986 7),Z5846,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2888 56),(R Z7135 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z679,Z4115,Z679,Z679⟩,⟨(R Z1499 u125 125),Z5253,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2259 44),Z6314,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3205 126),Z7348,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,Z7579,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R Z4598 u107 107) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1717,(R (R Z5619 u107 107) u114 114),Z1717,Z1717⟩,⟨(R u57 Z2522 57),Z6894,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3689,(R Z7757 u28 28),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z4817 u12 12) u107 107),Z1108,Z1108⟩,⟨Z1893,Z5745,Z1893,Z1893⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7002,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z3876,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z4983,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2022 71),Z6054,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z7204,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z702,(R Z4383 u106 106),Z702,Z702⟩,⟨Z1577,(R Z5286 u114 114),Z1577,Z1577⟩,⟨Z2328,Z6406,Z2328,Z2328⟩,⟨Z3255,Z7396,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z7607,(R u1 Z44 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z4644,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5655,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2623,Z6921,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z330 71),Z3737,Z7825,(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z4838 u12 12),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R (R Z5774 u106 106) u114 114),Z1931,Z1931⟩,⟨(R (R u117 Z2771 117) u125 125),Z7034,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z594 u68 68) u108 108),(R Z3983 u12 12),(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨(R u91 Z1384 91),(R Z5021 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2071,Z6122,Z2071,Z2071⟩,⟨Z3018,(R Z7254 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z739 71),Z4439,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1595,(R Z5522 u106 106),Z1595,Z1595⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3321,(R Z7447 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3596,Z7673,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 (R u4 Z989 4) 20),(R Z4690 u114 114),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R Z1817 u107 107),(R Z5675 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,Z6946,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),Z3778,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4862 u12 12) u106 106) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1961,(R Z5809 u107 107),Z1961,Z1961⟩,⟨(R u56 Z2834 56),Z7075,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z641,(R (R Z4028 u12 12) u114 114),Z641,Z641⟩,⟨Z1461,(R Z5225 u106 106),Z1461,Z1461⟩,⟨(R (R Z2161 u46 46) u58 58),Z6198,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3115,Z7313,Z3115,Z3115⟩⟩,⟨⟨(R Z784 u12 12),Z4487,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1640,(R Z5549 u106 106),Z1640,Z1640⟩,⟨Z2431,(R Z6551 u28 28),Z2431,Z2431⟩,⟨Z3376,Z7500,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,Z7539,(R u1 Z15 1)⟩,⟨Z808,(R (R Z4568 u106 106) u114 114),Z808,Z808⟩,⟨(R u1 Z1675 1),(R Z5592 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2489,Z6702,Z2489,Z2489⟩⟩,⟨⟨Z292,Z3649,(R Z7734 u28 28),Z292⟩,⟨Z1088,(R Z4772 u12 12),Z1088,Z1088⟩,⟨Z1845,(R Z5718 u107 107),Z1845,Z1845⟩,⟨(R u20 Z2675 20),(R Z6982 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,⟨(R Z1232 u120 120),(R (R Z4893 u12 12) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1993 7),(R Z5862 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7155,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z684,Z4211,Z684,Z684⟩,⟨(R u126 Z1541 126),(R (R Z5268 u106 106) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6358,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u126 Z3209 126),(R Z7357 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,Z7583,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4604 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5627,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6899,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3696,(R Z7762 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1115,(R Z4821 u12 12),Z1115,Z1115⟩,⟨(R u117 Z1900 117),(R (R Z5754 u106 106) u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2746 117),Z7009,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u27 27),Z3880,(R (R (R Z517 u3 3) u12 12) u27 27),(R (R (R Z517 u3 3) u12 12) u27 27)⟩,⟨(R u91 Z1368 91),Z4991,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u56 Z2033 56),Z6074,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2949 121),(R Z7217 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4394,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,Z5297,Z1581,Z1581⟩,⟨Z2336,Z6414,Z2336,Z2336⟩,⟨(R Z3260 u125 125),Z7409,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3534,Z7625,(R u65 Z69 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z4651 u114 114),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R Z1787 u3 3),Z5661,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2634,Z6926,Z2634,Z2634⟩⟩,⟨⟨Z334,Z3750,Z7852,Z334⟩,⟨(R u7 Z1141 7),(R Z4842 u12 12),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1948 u46 46),(R Z5782 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7046,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z599,(R Z3998 u12 12),Z599,Z599⟩,⟨(R u91 Z1389 91),(R Z5027 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2079 u120 120),Z6134,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3029 57),Z7273,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4446 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R Z5526 u114 114),Z1606,Z1606⟩,⟨Z2408,Z6502,Z2408,Z2408⟩,⟨Z3328,Z7461,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3611,(R Z7691 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),Z4707,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u4 Z1822 4),(R Z5681 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z6959,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),Z3784,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,(R (R Z4868 u12 12) u107 107),Z1177,Z1177⟩,⟨Z1966,Z5818,Z1966,Z1966⟩,⟨(R u117 Z2863 117),Z7082,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z649,(R Z4047 u12 12),Z649,Z649⟩,⟨(R Z1471 u30 30),Z5234,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2197 44),Z6222,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3121 u108 108),Z7325,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z790,Z4523,Z790,Z790⟩,⟨Z1644,(R Z5557 u107 107),Z1644,Z1644⟩,⟨Z2443,(R Z6563 u28 28),Z2443,Z2443⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3449,Z7551,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4584 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5609 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u108 108),Z6886,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z296,Z3665,(R Z7741 u28 28),Z296⟩,⟨(R Z1100 u30 30),(R (R Z4778 u12 12) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1865 u108 108),(R Z5724 u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6989,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R Z462 u12 12),Z3861,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4929,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u71 Z2007 71),Z5907,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7166,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z690,Z4227,Z690,Z690⟩,⟨Z1553,(R Z5272 u106 106),Z1553,Z1553⟩,⟨(R Z2316 u46 46),Z6370,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3232 u64 64),Z7365,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z7589 u28 28),Z35⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4618 u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1736,(R Z5638 u114 114),Z1736,Z1736⟩,⟨(R Z2581 u58 58),Z6910,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3713,Z7798,(R u71 Z321 71)⟩,⟨Z1121,(R Z4827 u12 12),Z1121,Z1121⟩,⟨(R u117 Z1909 117),(R (R Z5762 u106 106) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2757 117),Z7020,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u91 Z525 91),Z3884,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1373 91),(R Z4996 u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u56 Z2047 56),Z6094,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2955 121),(R Z7238 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4415,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1585 91),Z5305,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2345 u125 125),Z6430,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3293 126),Z7418,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,Z7637,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z961 91),Z4667,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1791 u3 3),(R Z5665 u106 106),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2643,Z6931,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z338 7),Z3756,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z4848 u12 12),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1952,(R Z5794 u107 107),Z1952,Z1952⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7055,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z625,(R (R Z4011 u12 12) u106 106),Z625,Z625⟩,⟨(R u91 Z1393 91),(R Z5036 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7293,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z758,Z4462,Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5532 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2418,Z6522,Z2418,Z2418⟩,⟨Z3351,Z7486,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z265,Z3616,(R Z7696 u28 28),Z265⟩,⟨(R u117 Z1053 117),(R Z4737 u12 12),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u44 Z1826 44),(R Z5687 u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2662,Z6966,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z392 1),Z3818,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z4874 u12 12) u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z1972,(R Z5827 u114 114),Z1972,Z1972⟩,⟨Z2868,Z7096,Z2868,Z2868⟩⟩,⟨⟨Z653,Z4071,Z653,Z653⟩,⟨Z1484,(R Z5241 u114 114),Z1484,Z1484⟩,⟨(R u44 Z2244 44),Z6271,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7334,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z796,Z4535,Z796,Z796⟩,⟨Z1652,(R Z5566 u114 114),Z1652,Z1652⟩,⟨Z2451,Z6602,Z2451,Z2451⟩,⟨Z3390,Z7514,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7566,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4591 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5615 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u108 108),Z6890,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3674,(R Z7751 u28 28),(R u7 Z304 7)⟩,⟨Z1104,(R Z4813 u12 12),Z1104,Z1104⟩,⟨(R (R Z1869 u68 68) u108 108),Z5736,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6996 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R Z488 u106 106),Z3868,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4967,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u71 Z2016 71),Z6031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z7181,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z696,Z4251,Z696,Z696⟩,⟨Z1562,(R (R Z5279 u107 107) u114 114),Z1562,Z1562⟩,⟨Z2321,Z6390,Z2321,Z2321⟩,⟨Z3245,Z7385,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3521,(R Z7594 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u26 Z882 26),(R Z4627 u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1759 u106 106) u114 114),Z5646,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R Z2586 u58 58),Z6917,(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3729,Z7810,(R u71 Z326 71)⟩,⟨Z1126,(R Z4831 u12 12),Z1126,Z1126⟩,⟨Z1924,(R (R Z5768 u106 106) u114 114),Z1924,Z1924⟩,⟨(R (R u117 Z2766 117) u125 125),Z7025,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z575,(R Z3974 u12 12),Z575,Z575⟩,⟨(R u91 Z1377 91),(R Z5014 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2058,Z6107,Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z7246,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4430 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1590 91),(R Z5515 u114 114),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2384 126),Z6450,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3306 126),(R Z7434 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3591,(R Z7646 u28 28),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z4675 u114 114),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R Z1813 u107 107),(R Z5671 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2647,(R Z6936 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z342 7),Z3763,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z4857 u12 12),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1956,(R Z5801 u107 107),Z1956,Z1956⟩,⟨(R u56 Z2830 56),Z7069,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z631,(R Z4018 u12 12),Z631,Z631⟩,⟨Z1439,Z5049,Z1439,Z1439⟩,⟨(R u121 Z2126 121),Z6178,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7300,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4478 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1634,(R (R Z5542 u106 106) u107 107),Z1634,Z1634⟩,⟨Z2425,(R Z6539 u28 28),Z2425,Z2425⟩,⟨Z3359,Z7495,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z270,Z3620,Z7705,Z270⟩,⟨Z1060,(R (R Z4742 u12 12) u107 107),Z1060,Z1060⟩,⟨(R u4 Z1831 4),(R Z5693 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z6972 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),Z3827,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1197 56),(R Z4878 u12 12),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1976,(R Z5838 u114 114),Z1976,Z1976⟩,⟨(R u56 Z2881 56),(R Z7118 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4088 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),Z5247,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2250 44),Z6306,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3201 126),Z7340,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z800,(R (R Z4555 u106 106) u107 107),Z800,Z800⟩,⟨Z1656,(R Z5575 u114 114),Z1656,Z1656⟩,⟨(R u44 Z2459 44),Z6634,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3417,Z7519,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R Z7529 u28 28),(R u1 Z12 1)⟩,⟨Z805,(R Z4564 u106 106),Z805,Z805⟩,⟨(R u1 Z1666 1),(R Z5589 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z6666,Z2482,Z2482⟩⟩,⟨⟨Z289,Z3644,Z7717,Z289⟩,⟨Z1077,(R Z4750 u12 12),Z1077,Z1077⟩,⟨(R u44 (R u4 Z1836 4) 44),(R (R Z5711 u106 106) u114 114),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u56 Z2671 56),Z6979,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z430 65),Z3832,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),(R Z4888 u12 12),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1987 7),Z5852,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2890 56),Z7145,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z680,Z4119,Z680,Z680⟩,⟨(R u126 Z1530 126),(R Z5262 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2263 44),Z6338,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u126 Z3206 126),Z7350,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,Z7580,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z4599 u107 107) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R Z5620 u107 107),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6895,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3690,(R Z7758 u28 28),(R u7 Z314 7)⟩,⟨Z1112,(R Z4818 u12 12),Z1112,Z1112⟩,⟨(R Z1894 u53 53),Z5746,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7003,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z4985 u114 114),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2023 71),Z6058,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z7210,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z703,(R Z4384 u106 106),Z703,Z703⟩,⟨(R Z1578 u27 27),Z5290,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2330,Z6407,Z2330,Z2330⟩,⟨Z3257,Z7398,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3530,Z7613,(R u65 Z66 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4646,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5656,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2629,(R Z6922 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z331 71),Z3738,Z7830,(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z4839 u12 12) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,(R (R Z5777 u106 106) u114 114),Z1937,Z1937⟩,⟨Z2772,Z7035,Z2772,Z2772⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R Z3994 u12 12),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨(R u91 Z1385 91),(R Z5022 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2074,Z6126,Z2074,Z2074⟩,⟨(R u57 Z3019 57),(R Z7256 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4440,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1597 91),(R Z5523 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2402,(R Z6494 u28 28),Z2402,Z2402⟩,⟨Z3323,(R Z7450 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3606,(R Z7688 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4691 u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1818,(R Z5678 u107 107),Z1818,Z1818⟩,⟨Z2655,Z6947,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),Z3780,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R (R Z4863 u12 12) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1962,(R Z5810 u107 107),Z1962,Z1962⟩,⟨Z2842,Z7077,Z2842,Z2842⟩⟩,⟨⟨Z644,(R Z4030 u12 12),Z644,Z644⟩,⟨Z1464,Z5227,Z1464,Z1464⟩,⟨(R u44 Z2191 44),Z6202,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3118 u108 108),Z7314,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z785,(R Z4515 u106 106),Z785,Z785⟩,⟨Z1641,(R Z5552 u107 107),Z1641,Z1641⟩,⟨Z2435,(R Z6558 u28 28),Z2435,Z2435⟩,⟨Z3378,Z7501,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,Z7541,(R u1 Z16 1)⟩,⟨Z809,(R Z4571 u106 106),Z809,Z809⟩,⟨(R u65 Z1689 65),Z5601,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2490,Z6710,Z2490,Z2490⟩⟩,⟨⟨Z293,Z3651,(R Z7735 u28 28),Z293⟩,⟨Z1095,(R (R Z4774 u12 12) u106 106),Z1095,Z1095⟩,⟨Z1847,(R (R Z5719 u107 107) u114 114),Z1847,Z1847⟩,⟨(R u20 Z2676 20),Z6985,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u26 Z450 26),Z3858,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4896 u12 12),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1995 7),Z5868,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7158,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z686,(R Z4215 u106 106),Z686,Z686⟩,⟨(R u126 Z1542 126),(R Z5269 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6359,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7359 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7586,(R u65 Z32 65)⟩,⟨Z859,(R Z4614 u107 107),Z859,Z859⟩,⟨Z1730,Z5630,Z1730,Z1730⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6900,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3707,(R Z7766 u28 28),(R u71 Z318 71)⟩,⟨Z1116,(R Z4824 u12 12),Z1116,Z1116⟩,⟨Z1902,(R (R (R Z5755 u106 106) u107 107) u114 114),Z1902,Z1902⟩,⟨(R u117 Z2748 117),Z7016,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),Z3881,(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨(R u91 Z1369 91),(R Z4992 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u56 Z2042 56),Z6079,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2951 121),Z7220,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4398 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,(R Z5298 u114 114),Z1582,Z1582⟩,⟨Z2339,Z6418,Z2339,Z2339⟩,⟨(R Z3261 u125 125),Z7412,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,Z7630,(R u65 Z70 65)⟩,⟨(R u91 Z954 91),Z4654,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1788 u3 3),Z5662,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2635,Z6927,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3752,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4843 u12 12) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1949 u46 46),(R Z5788 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2789 62),Z7048,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z609,(R Z3999 u12 12),Z609,Z609⟩,⟨(R u91 Z1390 91),Z5029,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2080 u120 120),Z6142,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3030 57),Z7275,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4447 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5527,Z1614,Z1614⟩,⟨Z2411,Z6506,Z2411,Z2411⟩,⟨Z3333,Z7469,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3613,(R Z7692 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1047 u53 53),Z4730,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u44 Z1823 44),Z5682,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2659,(R Z6961 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R Z386 u68 68),Z3786,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1182,(R (R Z4869 u12 12) u107 107),Z1182,Z1182⟩,⟨Z1968,Z5821,Z1968,Z1968⟩,⟨(R u117 Z2864 117),Z7084,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z650,Z4055,Z650,Z650⟩,⟨(R Z1472 u30 30),(R Z5237 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2198 44),Z6226,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3123 u108 108),Z7326,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z791,Z4527,Z791,Z791⟩,⟨Z1646,(R Z5560 u114 114),Z1646,Z1646⟩,⟨(R Z2448 u107 107),(R Z6566 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3385,Z7510,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z7559,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4586 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5610 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u108 108),Z6887,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z297,Z3670,(R Z7743 u28 28),Z297⟩,⟨(R Z1101 u30 30),(R Z4779 u12 12),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5726 u114 114),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u20 Z2681 20),Z6990,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z467,Z3862,Z467,Z467⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4931 u114 114),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u71 Z2010 71),(R Z5915 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),Z7173,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z692,(R Z4231 u114 114),Z692,Z692⟩,⟨Z1555,(R Z5275 u106 106),Z1555,Z1555⟩,⟨(R Z2318 u46 46),Z6374,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3233 u64 64),Z7372,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3509,(R Z7590 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 Z877 20),(R Z4619 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1738,(R Z5641 u114 114),Z1738,Z1738⟩,⟨(R Z2582 u58 58),Z6911,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3715,Z7800,(R u71 Z322 71)⟩,⟨Z1123,(R (R Z4828 u12 12) u106 106),Z1123,Z1123⟩,⟨(R u117 Z1911 117),(R Z5763 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2758 117),Z7021,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u91 Z531 91),Z3885,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1374 91),Z4997,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u56 Z2049 56),Z6098,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2956 121),Z7240,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4419,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1586 91),Z5312,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2346 u125 125),Z6438,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3294 126),Z7421,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3569,Z7638,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),Z4668,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1792,(R (R Z5666 u106 106) u114 114),Z1792,Z1792⟩,⟨Z2644,Z6932,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3757,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1149 7),(R (R Z4849 u12 12) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1953,(R (R Z5796 u107 107) u114 114),Z1953,Z1953⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7061,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z626,(R (R Z4012 u12 12) u106 106),Z626,Z626⟩,⟨(R u91 Z1426 91),Z5040,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2086 57),Z6162,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7294,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z761,Z4463,Z761,Z761⟩,⟨(R (R Z1631 u28 28) u64 64),Z5535,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2420,Z6526,Z2420,Z2420⟩,⟨Z3352,Z7490,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z267,Z3617,Z7698,Z267⟩,⟨Z1054,(R Z4738 u12 12),Z1054,Z1054⟩,⟨(R u44 (R u4 Z1827 4) 44),Z5688,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨Z2663,Z6968,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z398 1),Z3823,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1191 56),(R (R Z4875 u12 12) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1973,Z5830,Z1973,Z1973⟩,⟨Z2869,(R Z7097 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z654,Z4079,Z654,Z654⟩,⟨Z1485,Z5242,Z1485,Z1485⟩,⟨(R u44 Z2245 44),Z6286,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u62 Z3181 62),Z7336,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z797,Z4547,Z797,Z797⟩,⟨Z1653,Z5567,Z1653,Z1653⟩,⟨(R Z2452 u107 107),Z6610,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3412,Z7515,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7568 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4594 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5616 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u108 108),(R Z6891 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z305 7),Z3675,(R Z7752 u28 28),(R u7 Z305 7)⟩,⟨Z1105,(R Z4814 u12 12),Z1105,Z1105⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5738 u114 114),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6998 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z3873,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4971,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u71 Z2018 71),Z6042,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),Z7193,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z699,Z4370,Z699,Z699⟩,⟨Z1563,(R Z5280 u107 107),Z1563,Z1563⟩,⟨Z2322,Z6394,Z2322,Z2322⟩,⟨Z3246,Z7389,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z7595 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4628 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1760 u106 106),Z5652,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6918,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z327 71),Z3732,Z7815,(R u71 Z327 71)⟩,⟨Z1127,(R (R Z4832 u12 12) u114 114),Z1127,Z1127⟩,⟨Z1925,(R Z5769 u106 106),Z1925,Z1925⟩,⟨(R (R u117 Z2767 117) u125 125),Z7026,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z578,(R Z3975 u12 12),Z578,Z578⟩,⟨(R u91 Z1378 91),(R (R Z5015 u106 106) u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2061,Z6111,Z2061,Z2061⟩,⟨(R u121 Z2963 121),Z7247,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4431 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1591 91),Z5516,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2388 126),Z6471,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3315 u120 120),Z7437,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z194,Z3593,(R Z7647 u28 28),Z194⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z4686 u114 114),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1814,(R Z5672 u107 107),Z1814,Z1814⟩,⟨Z2648,Z6939,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z343 7),Z3764,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z4858 u12 12),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1957,(R (R Z5802 u107 107) u114 114),Z1957,Z1957⟩,⟨(R u56 Z2831 56),Z7070,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z632,(R Z4022 u12 12),Z632,Z632⟩,⟨(R (R Z1446 u84 84) u90 90),Z5056,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6182,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7302,Z3071,Z3071⟩⟩,⟨⟨(R Z780 u12 12),Z4483,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1635,(R Z5543 u106 106),Z1635,Z1635⟩,⟨Z2426,(R Z6542 u28 28),Z2426,Z2426⟩,⟨Z3372,Z7496,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z285,Z3633,Z7707,Z285⟩,⟨(R u117 Z1064 117),(R Z4744 u12 12),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u44 Z1832 44),(R Z5696 u114 114),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2667 56),Z6973,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3828,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4881 u12 12),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z1977,(R Z5841 u114 114),Z1977,Z1977⟩,⟨(R u56 Z2882 56),Z7123,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4091,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),(R Z5248 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2253 44),Z6307,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3202 126),Z7342,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z801,(R (R Z4556 u106 106) u107 107),Z801,Z801⟩,⟨Z1657,(R Z5576 u114 114),Z1657,Z1657⟩,⟨(R u44 Z2461 44),Z6642,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3420,Z7520,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41730 ok41730)
