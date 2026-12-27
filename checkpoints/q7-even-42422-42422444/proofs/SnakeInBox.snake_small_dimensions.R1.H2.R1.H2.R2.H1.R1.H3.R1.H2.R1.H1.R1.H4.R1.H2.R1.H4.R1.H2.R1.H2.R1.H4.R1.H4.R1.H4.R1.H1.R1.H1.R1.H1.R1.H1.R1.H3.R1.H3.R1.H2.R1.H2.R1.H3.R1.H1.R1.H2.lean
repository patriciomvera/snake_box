import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060401176) (lf 90117) (lf 90117)) (node (lf 401445) (lf 1116992771199778870) (lf 401445) (lf 401445)) (node (lf 1646665) (lf 1130512368456482842) (lf 1646665) (lf 1646665)) (node (lf 2007267) (lf 720658409120333846) (lf 2007267) (lf 2007267))) (node (node (lf 139275) (lf 14228217940) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 8043681241621995257920) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130512369530224682) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529118) (lf 7969741125347505913888) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14228299908) (lf 1144014369366392856) (lf 14228299908) (lf 14228299908)) (node (lf 16644513974) (lf 116555346919508) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357961242) (lf 7010429357724455305228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375405) (lf 8560081975002093977638) (lf 3375405) (lf 3375405))) (node (node (lf 10671579287) (lf 900814490588217388) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421873) (lf 1130496974353940492) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214782563847118798918) (lf 7010456383720266088468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 1044953873154637912) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138823) (lf 11543830572) (lf 1138823) (lf 1138823)) (node (lf 783720904639398026) (lf 1116992771199942710) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502125765) (lf 1130512368859136032) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007253) (lf 7969786155846221561878) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 9060532310) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 125357211287616) (lf 12953460881) (lf 12953460881)) (node (lf 12544200349672429617172) (lf 138001461477438) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3318163) (lf 972865486348484640) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 1026930672914726936) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816351084699) (lf 17046683734) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869909) (lf 7969687071156861091852) (lf 6241869909) (lf 6241869909)) (node (lf 3522871) (lf 7969885243834116915238) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 1144008871808516140) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 1103472078591655956) (lf 5033730115) (lf 5033730115)) (node (lf 15638241481) (lf 720657309608706068) (lf 15638241481) (lf 15638241481)) (node (lf 3457383) (lf 1044942872669454404) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 100064887128118) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 900822187169611834) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 138001058660388) (lf 14698537163) (lf 14698537163)) (node (lf 1693419988264484952) (lf 6051252716781923729434) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11879456909) (lf 1106026) (lf 11879456909) (lf 11879456909)) (node (lf 169328146415636) (lf 119860189937736) (lf 169328146415636) (lf 169328146415636)) (node (lf 48934106488855) (lf 1130522266477199422) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326221) (lf 7453250307880231714852) (lf 3326221) (lf 3326221))) (node (node (lf 120409073901723) (lf 1026940568519524376) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705567) (lf 9150612001129799385178) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943691934) (lf 7969732107153134878732) (lf 139652943691934) (lf 139652943691934)) (node (lf 3547567) (lf 1071957878195994672) (lf 3547567) (lf 3547567))) (node (node (lf 6778298403) (lf 1144008871808679980) (lf 6778298403) (lf 6778298403)) (node (lf 55531042054213) (lf 1103500665894404116) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693613) (lf 828753600833699860) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 1044957166320730192) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188989885655154692) (lf 900825487650652224) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 3288719403) (lf 981886980193992762) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1130500274633703462) (lf 7449747535) (lf 7449747535)) (node (lf 1007675) (lf 882806692369694746) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 954857684640038936) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1117009263874195540) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426767385) (lf 138003608223824) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391773) (lf 7305793448880598712356) (lf 3391773) (lf 3391773))) (node (node (lf 1279072873855746060) (lf 8412535047308448284716) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 140200551866543) (lf 1117018059967348836) (lf 140200551866543) (lf 140200551866543)) (node (lf 13134550210374361710628) (lf 7969903243938975268876) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178833) (lf 107764488208452) (lf 3178833) (lf 3178833))) (node (node (lf 6912532515) (lf 864791191127326774) (lf 6912532515) (lf 6912532515)) (node (lf 14295801989) (lf 1130512368188047382) (lf 14295801989) (lf 14295801989)) (node (lf 1949872) (lf 999900282278887444) (lf 1949872) (lf 1949872)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 196619) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 9150566945342316298294) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1130525562596212762) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023651) (lf 6493992586751244533782) (lf 2023651) (lf 2023651))) (node (node (lf 9961593105864873607178) (lf 116557293076564) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1450033) (lf 9371846814931498893376) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1130531061228175402) (lf 6107619411) (lf 6107619411)) (node (lf 140204310388959) (lf 855785095008075808) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47830836387863) (lf 12482723864) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576050203) (lf 1144030862041235540) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 666609716033650700) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506477) (lf 909828290939273254) (lf 3506477) (lf 3506477))) (node (node (lf 14966579351) (lf 8043735273822407524396) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 1130507969470382092) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 693635711844433940) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 891817185193279550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 864791188308672523) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 864793388808405050) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 1103500666699710496) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8121147479) (lf 891813891356016662) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1026940568519524363) (lf 1187857) (lf 1187857)) (node (lf 483379) (lf 139650862661696) (lf 483379) (lf 483379)) (node (lf 117112149942421) (lf 16443179088) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 8560262115688654241824) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 116554004594712) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224218816401005428890) (lf 136347495743574) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810651) (lf 828750301761896460) (lf 1810651) (lf 1810651)) (node (lf 3473723) (lf 8191327237512327004198) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 11543560236) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1130494775867523092) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084331) (lf 6125057704176870785044) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457387) (lf 999907975236288582) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 954865384912748602) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 116560715481146) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 1130511269615927332) (lf 13624713357) (lf 13624713357)) (node (lf 136905775456473) (lf 7231844337501482516506) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675923) (lf 16643981323) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 13422641224) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151174) (lf 1130512371275055172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 7305703376888051138596) (lf 3260687) (lf 3260687))) (node (node (lf 981886983952621706) (lf 868376) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96114251522628260181950494) (lf 1117012562409242714) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 6494001588452941152268) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 7969885249331675054128) (lf 3342661) (lf 3342661))) (node (node (lf 6778363941) (lf 8043618185729653817398) (lf 6778363941) (lf 6778363941)) (node (lf 11953940565910847266820) (lf 1130534358286712852) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 69826438324303) (lf 8191102047635353419796) (lf 69826438324303) (lf 69826438324303)) (lf 3539321))) (node (node (node (lf 352267) (lf 954873081225707592) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1130511269750145062) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 882790194729222170) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 1026915279751708696) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 981901274113589332) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564360392) (lf 1130534362850115672) (lf 14564360392) (lf 14564360392)) (node (lf 3178785) (lf 8191246171619522560036) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 9371765739143089799212) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 136347495776358) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108474425509) (lf 6124994653782087483412) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 1071964475802632260) (lf 3342673) (lf 3342673))) (node (node (lf 10847144912193109418018) (lf 9150485880549023481910) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630279) (lf 1130525562327777302) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 8560145015501272629268) (lf 974947) (lf 974947)) (lf 100064618266635)))) (node (node (node (node (lf 548883) (lf 9060532248) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 12214681654) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 1130493677161185312) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056403) (lf 828753600967917590) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 116557561544788) (lf 1433745) (lf 1433745)) (node (lf 3288702993) (lf 954868681233039424) (lf 3288702993) (lf 3288702993)) (node (lf 14698569923) (lf 1130512369932877872) (lf 14698569923) (lf 14698569923)) (node (lf 1148555360443678910) (lf 972878685319921696) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10256777044239291973655) (lf 1144016568389681176) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 105016045559979) (lf 119853613269078) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066907) (lf 8781316788803793485836) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 1044936279760633894) (lf 3391797) (lf 3391797))) (node (node (lf 4362346521) (lf 954857686116761644) (lf 4362346521) (lf 4362346521)) (node (lf 106115288670369) (lf 134699570298892) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755017) (lf 6125039689778361270292) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 8781650082664010203198) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597587) (lf 954863185889493046) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 864793390150582330) (lf 59926403964965) (lf 59926403964965)) (node (lf 127557845983428) (lf 1130534359092019232) (lf 127557845983428) (lf 127557845983428)) (node (lf 8523800631) (lf 8560145016600784257046) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 1117012563684425818) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 116561655005256) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 138003608961118) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 828753601907441700) (lf 3178761) (lf 3178761))) (node (node (lf 5972959257) (lf 116555078336536) (lf 5972959257) (lf 5972959257)) (node (lf 12953559213) (lf 1144050653250650198) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357382577569822) (lf 7453205258689818394636) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277119) (lf 7453367404769078444074) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 1026915279886385196) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 138001058529300) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 7231862348601457147924) (lf 58830516477995) (lf 58830516477995)) (node (lf 3482023) (lf 8560262136579375169606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 12483354682) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 12482953274) (lf 103915728511117) (lf 103915728511117)) (node (lf 13557596300) (lf 134701180911652) (lf 13557596300) (lf 13557596300)) (node (lf 1121531563521933528) (lf 6125057707475405668378) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3422773267) (lf 136348770959462) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578662) (lf 1117002666804559944) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 138001997496390) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 8560081973902582349860) (lf 3227927) (lf 3227927))) (node (node (lf 2214813709) (lf 125351439925272) (lf 2214813709) (lf 2214813709)) (node (lf 106115691372719) (lf 136354743648356) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 8191327243009885143088) (lf 3260743) (lf 3260743))) (node (node (lf 94569074278532) (lf 837769593363054646) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369543875) (lf 1130493676490096662) (lf 15369543875) (lf 15369543875)) (node (lf 13503584176538449985582) (lf 828759098391920660) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3391869))) (node (node (node (lf 1400971) (lf 13422878792) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1103500667102363686) (lf 14966972619) (lf 14966972619)) (node (lf 2056413) (lf 6125057710773940551712) (lf 2056413) (lf 2056413))) (node (node (lf 5704458261) (lf 837769590141796376) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 14227914836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204616) (lf 5534689831825006821388) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260711) (lf 1044925280483409956) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 9150422824656682041388) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588483047582) (lf 1130484879725854732) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1099005867797004452) (lf 7010438369321756573716) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3473749) (lf 999907981276201030) (lf 3473749) (lf 3473749))) (node (node (lf 100067236438150) (lf 116560447045686) (lf 100067236438150) (lf 100067236438150)) (node (lf 12027664488512367419458) (lf 1130493676758532122) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1007699) (lf 972858889278717972) (lf 1007699) (lf 1007699)) (lf 100064886702104)))) (node (node (node (node (lf 1138821) (lf 819749699509993516) (lf 1138821) (lf 1138821)) (node (lf 96218878664867) (lf 1026920777712959542) (lf 96218878664867) (lf 96218878664867)) (node (lf 57730333810761) (lf 134702523744288) (lf 57730333810761) (lf 57730333810761)) (node (lf 1728691) (lf 8191102048734865047574) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 1106006) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 119859653066816) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 1130522265537675312) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 8191237162221244547104) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 105560230330392) (lf 86871553228934) (lf 86871553228934)) (node (lf 103916399583387) (lf 15301640278) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 828747003226963980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522869) (lf 7305793449980110340134) (lf 3522869) (lf 3522869))) (node (node (lf 12886220958) (lf 11543429164) (lf 12886220958) (lf 12886220958)) (node (lf 869299194036617376) (lf 1130534357749841932) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8121032805) (lf 7010483405318030360596) (lf 8121032805) (lf 8121032805)) (node (lf 3539301) (lf 909834882237677636) (lf 3539301) (lf 3539301)))) (node (node (node (lf 172037) (lf 12214255627) (lf 172037) (lf 172037)) (node (lf 11068262641749675245580) (lf 8043681238323460374586) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175328513094792527882) (lf 1130496975964553252) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17114800375) (lf 999881586957221910) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288604689) (lf 15301640203) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 9371900862525073948744) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 1130511271360757822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 7969741127546529169444) (lf 3326217) (lf 3326217))) (node (node (lf 6107127827) (lf 6845808664) (lf 6107127827) (lf 6107127827)) (node (lf 69823350956091) (lf 136354072559706) (lf 69823350956091) (lf 69823350956091)) (node (lf 139652943790286) (lf 6272631652368769122316) (lf 139652943790286) (lf 139652943790286)) (node (lf 3408193) (lf 855785096081817648) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 94565114363948) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 1130512368053829652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288167125515646877738) (lf 8191093040436098662420) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539315) (lf 1044946171204337738) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1630343) (lf 102263641948218) (lf 1630343) (lf 1630343)) (node (lf 846773498580123788) (lf 1116994970223034426) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1130531060825522212) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 828753601236353050) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 139647305891946) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 981901273039814740) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 138002265931850) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 972878685588357156) (lf 3244315) (lf 3244315))) (node (node (lf 6241394701) (lf 139646433312792) (lf 6241394701) (lf 6241394701)) (node (lf 140200686117023) (lf 17046683750) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731139018789) (lf 7969786150348663422988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 1044939579503476798) (lf 3195211) (lf 3195211))) (node (node (lf 1026915284114751620) (lf 7822284278442500816950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495621) (lf 134702523662358) (lf 13490495621) (lf 13490495621)) (node (lf 139654017433774) (lf 855785094202769428) (lf 139654017433774) (lf 139654017433774)) (lf 3506557))) (node (node (node (lf 9731940485) (lf 109960223342664) (lf 9731940485) (lf 9731940485)) (node (lf 12819243183) (lf 1144016568390041658) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1130500274902138922) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 8560027928508030550048) (lf 1810621) (lf 1810621))) (node (node (lf 116558232961156) (lf 12214255640) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 1026937270118940756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 6124985642184786214924) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244331) (lf 828759099599880230) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 7822320301741961707564) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 1103469879031496716) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616135) (lf 6051225691885624573972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408215) (lf 118759604551760) (lf 3408215) (lf 3408215))) (node (node (lf 7046750245) (lf 9150539923744552026166) (lf 7046750245) (lf 7046750245)) (node (lf 927851487757353094) (lf 134702523695130) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 679987) (lf 828747003898052630) (lf 679987) (lf 679987)) (lf 109955994812427))))) (node (node (node (node (node (lf 155653) (lf 5771558923) (lf 155653) (lf 155653)) (node (lf 860197) (lf 1144014369366655030) (lf 860197) (lf 860197)) (node (lf 44535120453701) (lf 1130514567479771162) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007251) (lf 7969714098252183502870) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 1026937272333533268) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 109964048269376) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1130514568553513002) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902529086) (lf 8191102054232423186464) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 864793387331960856) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 1117009263874326612) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584816600607743361050) (lf 7231790286609372577804) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391789) (lf 855785095410728998) (lf 3391789) (lf 3391789))) (node (node (lf 12819095707) (lf 9150485875051465343020) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421857) (lf 1130500272888872972) (lf 106115691421857) (lf 106115691421857)) (node (lf 108203214782563847118798886) (lf 7231817312605183361044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 1071975470918910040) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204359) (lf 11543085067) (lf 1204359) (lf 1204359)) (node (lf 837765199746654346) (lf 1144014369366818870) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595147973) (lf 1130514567882424352) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023543) (lf 8191147084731138834454) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 136348770959446) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 12885737536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237843) (lf 138001864130628) (lf 121510599237843) (lf 121510599237843)) (node (lf 3326211) (lf 999887084515360800) (lf 3326211) (lf 3326211))) (node (node (lf 1677910037) (lf 109958008471576) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 125351171489878) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761947) (lf 6051252709085342334988) (lf 761947) (lf 761947)) (node (lf 3359035) (lf 8560181054193896308774) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 738671711003901972) (lf 5033746499) (lf 5033746499)) (node (lf 136904835899593) (lf 7969714097152671875092) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359083) (lf 8560262135479863541828) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 1116992772475125814) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511147) (lf 9150485882748046737466) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 1103486373316771876) (lf 14698504387) (lf 14698504387)) (node (lf 206716307161192) (lf 6125039693076896153626) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879587985) (lf 868363) (lf 11879587985) (lf 11879587985)) (node (lf 20669825044) (lf 9150566955237920948296) (lf 20669825044) (lf 20669825044)) (node (lf 52232641470535) (lf 1130525565012131902) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 7969759141945038684196) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 119853881704472) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 9371972930014716657754) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144036915530023070) (lf 8560027917512914272268) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178821) (lf 7305793455477668479024) (lf 3178821) (lf 3178821))) (node (node (lf 368677) (lf 9372062976718496792620) (lf 368677) (lf 368677)) (node (lf 55531042021381) (lf 972858891627593748) (lf 55531042021381) (lf 55531042021381)) (node (lf 1957999) (lf 7305658332095684329492) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 8560289168072744091736) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 12886007872) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 981886980462428218) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 2089211) (lf 891813891624452122) (lf 2089211) (lf 2089211))) (node (node (lf 12013756563) (lf 94563771711512) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 119860995244116) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691760790363645214744) (lf 138004279394384) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3440925) (lf 882795692287361060) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 819749697026965548) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 1117018059967381604) (lf 140200551866527) (lf 140200551866527)) (node (lf 13134568224772871192612) (lf 8560262104693537964044) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211601) (lf 972885284000301124) (lf 3211601) (lf 3211601))) (node (node (lf 3691372583) (lf 9150449851752004452406) (lf 3691372583) (lf 3691372583)) (node (lf 15369543813) (lf 1130514567211335702) (lf 15369543813) (lf 15369543813)) (node (lf 15973810352) (lf 1044936278552674324) (lf 15973810352) (lf 15973810352)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 1138712) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 9371927874227233570870) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416071) (lf 1130531060154433562) (lf 5436416071) (lf 5436416071)) (node (lf 2023635) (lf 828752501456273430) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 116557561512020) (lf 1187979) (lf 1187979)) (node (lf 3288719405) (lf 116561118134336) (lf 3288719405) (lf 3288719405)) (node (lf 14698586323) (lf 1130534359763107882) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388927) (lf 882806692772347936) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447000599) (lf 1026922976333217816) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751532957909034) (lf 9372062998708729348180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733439131) (lf 7969660049559096819724) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522861) (lf 101166210482214) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 116559775957036) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 1103489670241091596) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 7969687075554907602964) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342687) (lf 7969885257028256448574) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335435) (lf 900819990092513334) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 8043645209526441345082) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303684) (lf 1130522264463933472) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147447) (lf 101165136740374) (lf 8121147447) (lf 8121147447))) (node (node (lf 139277) (lf 119855827959898) (lf 139277) (lf 139277)) (node (lf 417827) (lf 1144019866924924992) (lf 417827) (lf 417827)) (node (lf 121510599237829) (lf 16845832272) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 8560289137286418513952) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 981901273039798296) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 139646433280086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810645) (lf 7010483400919983849484) (lf 1810645) (lf 1810645)) (node (lf 3506491) (lf 8560262118987189125158) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 11543593004) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1130496974890811412) (lf 14161584323) (lf 14161584323)) (node (lf 59930564976683) (lf 6493992585651732906004) (lf 59930564976683) (lf 59930564976683)) (node (lf 3285391) (lf 1044943972181082182) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 102263910219834) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 954865382698156090) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832722061) (lf 1103490771363348516) (lf 14832722061) (lf 14832722061)) (node (lf 136905775456441) (lf 7305631313796454940698) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 16644137080) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 136352864600136) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 1130525565414785092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 7453277329477995986980) (lf 3293455) (lf 3293455))) (node (node (lf 981886983751221386) (lf 16643981336) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691405495) (lf 1144034160576118874) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181492323) (lf 828753600296828940) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 8191246178216592326704) (lf 3162439) (lf 3162439))) (node (node (lf 6778298373) (lf 102266795671606) (lf 6778298373) (lf 6778298373)) (node (lf 117111478853827) (lf 1130488178931875862) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826438324271) (lf 8560036929110215540756) (lf 69826438324271) (lf 69826438324271)) (lf 3187075))) (node (node (node (lf 614411) (lf 109960223178824) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 12483084346) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1130512369261789222) (lf 7449731143) (lf 7449731143)) (node (lf 1007709) (lf 8560172040397571784730) (lf 1007709) (lf 1007709))) (node (node (lf 172051) (lf 94564845453336) (lf 172051) (lf 172051)) (node (lf 135802505322663) (lf 9150566961834990714964) (lf 135802505322663) (lf 135802505322663)) (node (lf 16644776148) (lf 1130531064717836382) (lf 16644776148) (lf 16644776148)) (node (lf 3244321) (lf 8560181053094384680996) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 7822257251347178405932) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751548590) (lf 139646433312870) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 125909316706469) (lf 6272568606372032331796) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 909835988728627270) (lf 3375445) (lf 3375445))) (node (node (lf 819750800901554310) (lf 9371846809433940754486) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47833655337027) (lf 1130531059885998102) (lf 47833655337027) (lf 47833655337027)) (node (lf 974931) (lf 7969876226739257507860) (lf 974931) (lf 974931)) (lf 94567328481304)))) (node (node (node (node (lf 548899) (lf 9328967704) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 136351656640566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416069) (lf 1130494776672829472) (lf 5436416069) (lf 5436416069)) (node (lf 2056371) (lf 7305658333195195957270) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 9150539929242110165056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1130514568956166192) (lf 14698569875) (lf 14698569875)) (node (lf 1148555360443547838) (lf 999900283084193824) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10256777044239291965458) (lf 954868679756480536) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105016045559963) (lf 119853881704534) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 6051225687487578062860) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 1071957877524906022) (lf 3424565) (lf 3424565))) (node (node (lf 10625612834976808763408) (lf 9150539918246993887276) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 869299194305118384) (lf 137998105182220) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032807) (lf 6272613642368306118676) (lf 8121032807) (lf 8121032807)) (node (lf 3424613) (lf 891820483728162884) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597603) (lf 100064618528822) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 9150449853951027707962) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1103473179177041956) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 8560172038198548529174) (lf 7986798679) (lf 7986798679))) (node (node (lf 270353) (lf 1144034161180262490) (lf 270353) (lf 270353)) (node (lf 12282388643) (lf 954873079011115080) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 134705745166440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 116555346771992) (lf 1269787) (lf 1269787)) (node (lf 105565801365676) (lf 125358956118106) (lf 105565801365676) (lf 105565801365676)) (node (lf 105785658223678075989245982) (lf 720652911562194956) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309887) (lf 909820588586516522) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 1026915280154820652) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 1103486372243030036) (lf 15235342531) (lf 15235342531)) (node (lf 109412288176133265261609034) (lf 7305649324896429572116) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359091) (lf 8560289158177139441734) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 12483387450) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 1026922976333447226) (lf 103915460010125) (lf 103915460010125)) (node (lf 14765605004) (lf 137999715794980) (lf 14765605004) (lf 14765605004)) (node (lf 1121531563521933496) (lf 6493992588950267789338) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570256915) (lf 139646433280011) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578646) (lf 1144024264971436104) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603545) (lf 1103500669249847366) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 855785095276511268) (lf 3277079) (lf 3277079))) (node (node (lf 1812111373) (lf 1144039658134208536) (lf 1812111373) (lf 1812111373)) (node (lf 106115691372703) (lf 139653278580836) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 828755799320117260) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 891817192172601406) (lf 3293511) (lf 3293511))) (node (node (lf 125355869642914) (lf 9150422830154240180278) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377182403) (lf 1130494776001740822) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503584176538181550126) (lf 7969786154746709934100) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3416479))) (node (node (node (lf 1663115) (lf 13422911560) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 1026922976736215098) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1130525563401519142) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 6493992592248802672672) (lf 2056381) (lf 2056381))) (node (node (lf 172037) (lf 864791188308672536) (lf 172037) (lf 172037)) (node (lf 9076653869361651925142) (lf 14227947604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 8191327236412815376420) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 7822284272944942678060) (lf 4228112407) (lf 4228112407)) (node (lf 9371806279240076607646) (lf 1130485979237498892) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1099004218327990436) (lf 675621313334919188) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490133) (lf 1044943977549987910) (lf 3490133) (lf 3490133))) (node (node (lf 819750800901554310) (lf 8412670160794827784246) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106405347394) (lf 1130494776270176282) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1007667) (lf 8191327227616722354196) (lf 1007667) (lf 1007667)) (lf 102263909990424)))) (node (node (node (node (lf 1204357) (lf 954857688331354156) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 9371972910223507357750) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973352521) (lf 138001058627616) (lf 5973352521) (lf 5973352521)) (node (lf 9224480056518695862450) (lf 8560036930209727168534) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 704523) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 981890278728876096) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200349672429731908) (lf 1130525564072607792) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3195139) (lf 891800692518862880) (lf 3195139) (lf 3195139))) (node (node (lf 100065692762246) (lf 1144019866924613656) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911276715) (lf 835670) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224362949183415074970) (lf 7231817308207136849932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3359031) (lf 882796791798988838) (lf 3359031) (lf 3359031))) (node (node (lf 105563922088080) (lf 1026915279752052780) (lf 105563922088080) (lf 105563922088080)) (node (lf 869298094524989600) (lf 1130485979774369812) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047258185) (lf 7231844334202947633172) (lf 7047258185) (lf 7047258185)) (node (lf 3359079) (lf 8560199085085080240196) (lf 3359079) (lf 3359079)))) (node (node (node (lf 303109) (lf 12214951990) (lf 303109) (lf 303109)) (node (lf 11068532859376786292772) (lf 109963645616186) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175328519692063694858) (lf 1103478676735262756) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16712130743) (lf 1044917583902015510) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 15301959780) (lf 5436088337) (lf 5436088337)) (node (lf 837769598262853778) (lf 13422477384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834291348) (lf 1130512370872401982) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 7114244120) (lf 6107389979) (lf 6107389979)) (node (lf 69823350956087) (lf 139652607492186) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610177917086) (lf 828752500785184780) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440961) (lf 101166881570864) (lf 3440961) (lf 3440961))) (node (node (lf 8338730055520019054755) (lf 1116987273641771052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1130514567077117972) (lf 1613893) (lf 1613893)) (node (lf 109412288176132714901618730) (lf 8560027921910960783380) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3252619) (lf 8560262138778398425162) (lf 3252619) (lf 3252619)))) (node (node (node (lf 204805) (lf 102261695397899) (lf 204805) (lf 204805)) (node (lf 846771849111306380) (lf 1144016568389910586) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 1130534359360454692) (lf 5436465227) (lf 5436465227)) (node (lf 1040507) (lf 7305658335394219212826) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 1144050654123114616) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 14227783764) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 1130525565817438282) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 999900283352629284) (lf 3277083) (lf 3277083))) (node (node (lf 1279072873855795220) (lf 7379517379178834346028) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 105015911309487) (lf 16643981418) (lf 105015911309487) (lf 105015911309487)) (node (lf 59930162274341) (lf 891813890684928012) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244363) (lf 1071961177267748926) (lf 3244363) (lf 3244363))) (node (node (lf 125355869642884) (lf 8043645207327418089526) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377215173) (lf 138001058545686) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927409) (lf 891813891221798932) (lf 16040927409) (lf 16040927409)) (lf 3539325))) (node (node (node (lf 11611021453) (lf 1117002667811340360) (lf 11611021453) (lf 11611021453)) (node (lf 16040468655) (lf 1116994970223198266) (lf 16040468655) (lf 16040468655)) (node (lf 1513254010252492816) (lf 138001058709546) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 137455329837244) (lf 6494001599448057430048) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 14228299922) (lf 1026920777309929496) (lf 14228299922) (lf 14228299922)) (node (lf 136902151184567) (lf 1026937270387376212) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 7305703377987562766374) (lf 3260715) (lf 3260715))) (node (node (lf 10805829783) (lf 900814489246040108) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 1130491476795719692) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616103) (lf 6125012668180596998164) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277145) (lf 122058139484240) (lf 3277145) (lf 3277145))) (node (node (lf 401447) (lf 12214517814) (lf 401447) (lf 401447)) (node (lf 109964519030918) (lf 138001058578458) (lf 109964519030918) (lf 109964519030918)) (node (lf 13651140118577370775602) (lf 6051252714582900473878) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 109960491499544))))) (node (node (node (node (node (lf 286725) (lf 119856096296984) (lf 286725) (lf 286725)) (node (lf 860209) (lf 119858981978166) (lf 860209) (lf 860209)) (node (lf 48933166964805) (lf 137999044706330) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007219) (lf 8560009908611962896406) (lf 2007219) (lf 2007219))) (node (node (lf 385035) (lf 1026937269984591883) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 900825485436059712) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 138000118448170) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902398014) (lf 8560036935707285307424) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 17044108140563) (lf 900822184887795736) (lf 17044108140563) (lf 17044108140563)) (node (lf 16644571321) (lf 1144030862041202772) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825607806998102042) (lf 7305577262904345001996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440941) (lf 882806693175001126) (lf 3440941) (lf 3440941))) (node (node (lf 14966579355) (lf 9371846803936382615596) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 134702523580428) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214755541699262988326) (lf 7305604288900155785236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539291) (lf 1044957171689521246) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335431) (lf 94565113888779) (lf 1335431) (lf 1335431)) (node (lf 837764100167843978) (lf 9372062982216054931510) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906183) (lf 134700912476192) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523817079) (lf 8560081966206000955414) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 14630469643) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 12885770304) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 138001998348358) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 1044923081460154400) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 109958276907032) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029082) (lf 125351439925334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761941) (lf 6125039685380314759180) (lf 761941) (lf 761941)) (node (lf 3391803) (lf 972868784883367974) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 981879283881033772) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 1130493676355878932) (lf 5570617411) (lf 5570617411)) (node (lf 16712016073) (lf 8560009907512451268628) (lf 16712016073) (lf 16712016073)) (node (lf 3391851) (lf 8560289157077627813956) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 864793392365174842) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 9371846811632964010042) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982089117834) (lf 1130507971080994852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 206716307161176) (lf 6272613645666841002010) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 96767761850508) (lf 1138794) (lf 96767761850508) (lf 96767761850508)) (node (lf 1499191) (lf 125357748158536) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1130531062570352702) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 828759099465662500) (lf 3211535) (lf 3211535))) (node (node (lf 837756402512576650) (lf 15301640216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96114251527134608856825886) (lf 119853881802842) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1859683) (lf 8781388846397831544844) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 882802289357127728) (lf 3195205) (lf 3195205))) (node (node (lf 6778363941) (lf 7379535399074901999670) (lf 6778363941) (lf 6778363941)) (node (lf 11953868501719538221060) (lf 1103503964429336596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69826438324327) (lf 7453232284685629177876) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 8781650096957661364312) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 12885426187) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 9150566947541339553850) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 138001058676774) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 101165405175834) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 981879282806915096) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 8412697198885266473044) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762026697) (lf 138004682096720) (lf 136903762026697) (lf 136903762026697)) (node (lf 3490077) (lf 891802891542118436) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 819749697295401004) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833775) (lf 1144039658134257764) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134568226422339960868) (lf 5682272796012252938260) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3244369) (lf 999906881764573252) (lf 3244369) (lf 3244369))) (node (node (lf 6912598055) (lf 7822320307239519846454) (lf 6912598055) (lf 6912598055)) (node (lf 125908377182341) (lf 137998776270870) (lf 125908377182341) (lf 125908377182341)) (node (lf 1900720) (lf 1071957876316946452) (lf 1900720) (lf 1900720)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 125353386082328) (lf 548875) (lf 548875)) (node (lf 58827831894059) (lf 125356540198966) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973286983) (lf 1130534358689366042) (lf 5973286983) (lf 5973286983)) (node (lf 2023603) (lf 7969732112650693017622) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 116557293109332) (lf 1187975) (lf 1187975)) (node (lf 4362477615) (lf 8412670166292385923136) (lf 4362477615) (lf 4362477615)) (node (lf 14295916739) (lf 138001058758704) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 891813892027105312) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256632915856673923090) (lf 102261426962456) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11585104751532957909018) (lf 14630469718) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733373595) (lf 8191020978444014092300) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 972878685722574886) (lf 3309873) (lf 3309873))) (node (node (lf 8191210140627843104918) (lf 8412670155297269645356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171361) (lf 1130512367516958732) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498697) (lf 8781343814799604269076) (lf 57731273498697) (lf 57731273498697)) (node (lf 3514795) (lf 8191246185913173721150) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 954863185621057590) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 105565599039546) (lf 26941055131661) (lf 26941055131661)) (node (lf 127556839325892) (lf 1130525562998865952) (lf 127556839325892) (lf 127556839325892)) (node (lf 8523800679) (lf 972878684648833046) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 119853881704459) (lf 2214731789) (lf 2214731789)) (node (lf 417811) (lf 1144019866924957760) (lf 417811) (lf 417811)) (node (lf 121510599237781) (lf 134704671424600) (lf 121510599237781) (lf 121510599237781)) (node (lf 3547567) (lf 6272640672762163413028) (lf 3547567) (lf 3547567))) (node (node (lf 2214797333) (lf 14227767320) (lf 2214797333) (lf 2214797333)) (node (lf 12953559227) (lf 136347495776342) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 7231844329804901122060) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 828759099868315690) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1130500273425743892) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801067) (lf 828752501322055700) (lf 61030076801067) (lf 61030076801067)) (node (lf 3309935) (lf 1071965570347958342) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221601413) (lf 981886982408585274) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 9371900854828492554298) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832672909) (lf 1130512369127571492) (lf 14832672909) (lf 14832672909)) (node (lf 136905775325369) (lf 720660608143589402) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570207763) (lf 17046757502) (lf 5570207763) (lf 5570207763)) (node (lf 65425170161703) (lf 139651399532616) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 1130534361507938372) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 792723699739787300) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 17046683672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 15301656676) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913024067) (lf 7010510422517748121612) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 8560181059691454447664) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565667) (lf 8412553067204515938358) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1130491477466808342) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438291535) (lf 7453250299084138692628) (lf 69826438291535) (lf 69826438291535)) (lf 3219847))) (node (node (node (lf 1155211) (lf 109960491614280) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 12483117114) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1130514568285077542) (lf 7449862223) (lf 7449862223)) (node (lf 893021) (lf 1044919782925271066) (lf 893021) (lf 893021))) (node (node (lf 204821) (lf 94565113888792) (lf 204821) (lf 204821)) (node (lf 135802505322647) (lf 9371927890719907987540) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354006204616) (lf 1130534363252768862) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277089) (lf 972867685371740196) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 102266124582956) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751548574) (lf 1144050653250650218) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 128108474179749) (lf 6493929535256949604372) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391829) (lf 108863999836230) (lf 3391829) (lf 3391829))) (node (node (lf 95668720124038) (lf 954863182332723254) (lf 95668720124038) (lf 95668720124038)) (node (lf 56630687899719) (lf 1130534358420930582) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 7969885233938512265236) (lf 974899) (lf 974899)) (lf 100064618266648)))) (node (node (node (node (lf 9518817198302440800260) (lf 7113736203) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 90068884532267570048622602) (lf 139650191573046) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5973286981) (lf 1130496975696117792) (lf 5973286981) (lf 5973286981)) (node (lf 1859795) (lf 747680006884605974) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 1117009265149542484) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 12885606464) (lf 106114751783085) (lf 106114751783085)) (node (lf 981901281160872082) (lf 138000521101360) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1148555359906676926) (lf 7969849211738563002400) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 100615985488019) (lf 12885426200) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916399648939) (lf 1117012562409111638) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 6125012663782550487052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473717) (lf 8191210143922015158310) (lf 3473717) (lf 3473717))) (node (node (lf 105563922088080) (lf 9371900847131911159852) (lf 105563922088080) (lf 105563922088080)) (node (lf 869299194305118368) (lf 1103503963892465676) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274569) (lf 6493974571253223391252) (lf 7047274569) (lf 7047274569)) (node (lf 3457381) (lf 7969885260326791331908) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7158066364012550996100) (lf 100064886964278) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 9371810782835944980538) (lf 59926672416781) (lf 59926672416781)) (node (lf 58829979607107) (lf 1130494776941264932) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798647) (lf 7969885235038023893014) (lf 7986798647) (lf 7986798647))) (node (node (lf 401425) (lf 1144034161448697946) (lf 401425) (lf 401425)) (node (lf 12282388627) (lf 954873079279550536) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 138004280049768) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 7453232293481722200100) (lf 3227913) (lf 3227913))) (node (node (lf 3959676955) (lf 704536) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 14630568026) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 7969714092754625363980) (lf 140202699612367) (lf 140202699612367)) (node (lf 3350935) (lf 7969903260431649685546) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 1130507970007253012) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133265261609002) (lf 738671708118220820) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391859) (lf 8781650087062056714310) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 1026922976333217803) (lf 1237127) (lf 1237127)) (node (lf 846773498580123812) (lf 102261427191866) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120959836651660) (lf 1103500666968145956) (lf 120959836651660) (lf 120959836651660)) (node (lf 1121531563521802424) (lf 828752501724708890) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 136348770959466) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1117002666804592712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 1130525565549002822) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 891813892295540772) (lf 3326231) (lf 3326231))) (node (node (lf 2214764557) (lf 7114375192) (lf 2214764557) (lf 2214764557)) (node (lf 140200686117047) (lf 868454) (lf 140200686117047) (lf 140200686117047)) (node (lf 125359560868002) (lf 7453250294686092181516) (lf 125359560868002) (lf 125359560868002)) (node (lf 3342663) (lf 104465953325118) (lf 3342663) (lf 3342663))) (node (node (lf 1026915284114751620) (lf 9371783759039157452854) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295834821) (lf 1130496975025029142) (lf 14295834821) (lf 14295834821)) (node (lf 17114718415) (lf 8191147083631627206676) (lf 17114718415) (lf 17114718415)) (lf 3441021))) (node (node (node (lf 1155085) (lf 1026930675263766600) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 102261695758394) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1130531060959739942) (lf 14966972615) (lf 14966972615)) (node (lf 2007261) (lf 828752502127362080) (lf 2007261) (lf 2007261))) (node (node (lf 696341) (lf 954863182198259736) (lf 696341) (lf 696341)) (node (lf 9076626847213796245654) (lf 136353669906516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 5903624713299868942348) (lf 52233044189211) (lf 52233044189211)) (node (lf 3457321) (lf 8560262117887677497380) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 105564659515436) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 1103466580496564236) (lf 1581121) (lf 1581121)) (node (lf 1099005867796758692) (lf 7969669061156398088212) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3539285) (lf 1071965575314260038) (lf 3539285) (lf 3539285))) (node (node (lf 3288653861) (lf 954863183406465078) (lf 3288653861) (lf 3288653861)) (node (lf 12027736550504854519879) (lf 1130496975293464602) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 811091) (lf 8560262109091584475156) (lf 811091) (lf 811091)) (lf 105562444922904)))) (node (node (node (node (lf 1335429) (lf 94567328825388) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 1116992771199909942) (lf 102815948431523) (lf 102815948431523)) (node (lf 7047094345) (lf 1130507970812559392) (lf 7047094345) (lf 7047094345)) (node (lf 2040053) (lf 7453250300183650320406) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 1138774) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 981890278997311552) (lf 12953460909) (lf 12953460909)) (node (lf 12544200349672429731860) (lf 1130534360165761072) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3227907) (lf 7969885240535582031904) (lf 3227907) (lf 3227907))) (node (node (lf 100066162565254) (lf 954873077803057176) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911276699) (lf 868438) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 7305604284502109274124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408183) (lf 7969876236634862157862) (lf 3408183) (lf 3408183))) (node (node (lf 105563922088080) (lf 94564845797420) (lf 105563922088080) (lf 105563922088080)) (node (lf 1597507) (lf 1130488178797658132) (lf 1597507) (lf 1597507)) (node (lf 8121032777) (lf 7305631310497920057364) (lf 8121032777) (lf 8121032777)) (node (lf 3408231) (lf 972885277557784644) (lf 3408231) (lf 3408231)))) (node (node (node (lf 565253) (lf 100064618659894) (lf 565253) (lf 565253)) (node (lf 11068532857727317475340) (lf 8412616119798322495546) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99740291233317385788735498) (lf 1130500274499485732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114783927) (lf 8191327228716233981974) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436219409) (lf 1106022) (lf 5436219409) (lf 5436219409)) (node (lf 20669939748) (lf 1026930672914841672) (lf 20669939748) (lf 20669939748)) (node (lf 52232775721031) (lf 1130514569895690302) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 6494019616045590200356) (lf 3195149) (lf 3195149))) (node (node (lf 50029859659795) (lf 139646433148952) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823216705591) (lf 1026940568653824090) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943790238) (lf 7305649320498383061004) (lf 139652943790238) (lf 139652943790238)) (node (lf 3473729) (lf 972878686393663536) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 1144008871808647212) (lf 1351717) (lf 1351717)) (node (lf 55530236715075) (lf 134700107169812) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315742821) (lf 6272640663966070390804) (lf 7315742821) (lf 7315742821)) (node (lf 3375481) (lf 999917870841004112) (lf 3375481) (lf 3375481)))) (node (node (node (lf 204817) (lf 102263910383674) (lf 204817) (lf 204817)) (node (lf 846773498580074636) (lf 119859250413626) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 1130496976098770982) (lf 5436465223) (lf 5436465223)) (node (lf 1007723) (lf 7453232287984164061210) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 819749693805658136) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1026937269984608340) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 1130534361910591562) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293467) (lf 1044936279626416164) (lf 3293467) (lf 3293467))) (node (node (lf 1279072873855795212) (lf 7822239236948668891180) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 105015911309471) (lf 17046683754) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134568226422340206660) (lf 101164465651724) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3293515) (lf 891820490707484740) (lf 3293515) (lf 3293515))) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 1130507970141470742) (lf 125907571875973) (lf 125907571875973)) (node (lf 1949928) (lf 101165002522644) (lf 1949928) (lf 1949928)) (lf 3359103))) (node (node (node (lf 11610988677) (lf 116557561380948) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 1144016568390074426) (lf 11745452199) (lf 11745452199)) (node (lf 1513254010252492816) (lf 1130507971483648042) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2089087) (lf 828753601639006240) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 100062403674136) (lf 116558232961156) (lf 116558232961156)) (node (lf 12886417590) (lf 9150611997831264501844) (lf 12886417590) (lf 12886417590)) (node (lf 50033349713947) (lf 6493920523659648335884) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 792724799251415078) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 8043681230626878980140) (lf 12819112095) (lf 12819112095)) (node (lf 175926222913568) (lf 1130493675819008012) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 6272586620770541846548) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 127555697705040) (lf 3359067) (lf 3359067))) (node (node (lf 7046832167) (lf 100062403936310) (lf 7046832167) (lf 7046832167)) (node (lf 113263121064070) (lf 1130507970409906202) (lf 113263121064070) (lf 113263121064070)) (node (lf 2023669) (lf 6125039690877872898070) (lf 2023669) (lf 2023669)) (lf 116553869885451))))) (node (node (node (node (node (lf 548869) (lf 1105944) (lf 548869) (lf 548869)) (node (lf 1333122667527847972) (lf 981884781439172662) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 4899528773) (lf 1130522264061280282) (lf 4899528773) (lf 4899528773)) (node (lf 2056439) (lf 6125057705276382412822) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 1026937272601968724) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 9150485886046581620800) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 1130525563669954602) (lf 5704933395) (lf 5704933395)) (node (lf 115457101795695841518534718) (lf 8560081971703559094304) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 47830433718291) (lf 981886979388424216) (lf 47830433718291) (lf 47830433718291)) (node (lf 1531963) (lf 1117009263874359380) (lf 1531963) (lf 1531963)) (node (lf 122610379350227) (lf 7453151215494289850380) (lf 122610379350227) (lf 122610379350227)) (node (lf 3457325) (lf 891813892429758502) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 954857684774584364) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 138001058463756) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563297027211302) (lf 7453178241490100633620) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277151) (lf 1071984267011932264) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 837769595577647158) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 7379562422871689527354) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 128107668906181) (lf 137999447359520) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121147495) (lf 882806692101259286) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 14630871130) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 450611) (lf 136352327729216) (lf 450611) (lf 450611)) (node (lf 119311307530389) (lf 138002266783818) (lf 119311307530389) (lf 119311307530389)) (node (lf 3416479) (lf 8191327234213792120864) (lf 3416479) (lf 3416479))) (node (node (lf 2214797335) (lf 1117002666804314136) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150619963546) (lf 7114375254) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853205) (lf 6272613637970259607564) (lf 14832853205) (lf 14832853205)) (node (lf 3440955) (lf 1044926379995037734) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 125355869110316) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1103473178103300116) (lf 13356277955) (lf 13356277955)) (node (lf 136355080077512) (lf 8781370836397368541204) (lf 136355080077512) (lf 136355080077512)) (node (lf 3441003) (lf 972886377069412422) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 900822189384204346) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 8043735281518988918842) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832722117) (lf 1103489671851704356) (lf 14832722117) (lf 14832722117)) (node (lf 206716307046488) (lf 828750302701420570) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 13422608456) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 1130534361105285182) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7010555471708161441828) (lf 3244303) (lf 3244303))) (node (node (lf 981871590588432522) (lf 835608) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251527134608588390430) (lf 1144034160576086106) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 6272640659568023879692) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 7969876242132420296752) (lf 3227973) (lf 3227973))) (node (node (lf 827429) (lf 837769592020877366) (lf 827429) (lf 827429)) (node (lf 11953940559313576148996) (lf 1130525562193559572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076833871) (lf 7969741118750436147220) (lf 61030076833871) (lf 61030076833871)) (lf 3506553))) (node (node (node (lf 221195) (lf 1116998270033264704) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 9371927876426256826426) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1130507971215212582) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 972878684917268506) (lf 2056379) (lf 2056379))) (node (node (lf 7748434236364146507923) (lf 11543085080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 981901273845153876) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354006204616) (lf 1044953869060997208) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522845) (lf 7969885242734605287460) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 9150404810258172526636) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833759) (lf 9372063007504822370404) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474425541) (lf 5903633724897170210836) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293521) (lf 1044942878038360132) (lf 3293521) (lf 3293521))) (node (node (lf 6912663591) (lf 109963377180726) (lf 6912663591) (lf 6912663591)) (node (lf 8412670170696942895236) (lf 1130522263792844822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007735) (lf 7969849205141493235732) (lf 1007735) (lf 1007735)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 125353654517784) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 12214648886) (lf 58827831861283) (lf 58827831861283)) (node (lf 7047028807) (lf 1103472079396962336) (lf 7047028807) (lf 7047028807)) (node (lf 2056419) (lf 6494001593950499291158) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 116555346771979) (lf 1302673) (lf 1302673)) (node (lf 4362477613) (lf 954868680964603968) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 1130507971886301232) (lf 14295916691) (lf 14295916691)) (node (lf 1148555360443678942) (lf 101165807829024) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10256777031044749778962) (lf 102261695397912) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11585104749883086422042) (lf 1026940568519524438) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 8559955859918876213260) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 999900283486847014) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 954857685848326188) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 1130514566540247052) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274597) (lf 6051252713483388846100) (lf 7047274597) (lf 7047274597)) (node (lf 3375461) (lf 972881979022901310) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 954863182198259723) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 864793389882146874) (lf 24741897609229) (lf 24741897609229)) (node (lf 127557845983430) (lf 1130531060557086752) (lf 127557845983430) (lf 127557845983430)) (node (lf 8523800663) (lf 999900282413105174) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 119856096428122) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 9372062987713613070400) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 138003206307928) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 6494001601647080685604) (lf 3383707) (lf 3383707))) (node (node (lf 5972893717) (lf 1026937269984591896) (lf 5972893717) (lf 5972893717)) (node (lf 12685107373) (lf 139646433312854) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 7305631306099873546252) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 7969786166841337839658) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 139649520484396) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 134702523645972) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 7010501419716539875348) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 8191327255104513048646) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074183301) (lf 981886982677020730) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 981886979388653626) (lf 97318390243469) (lf 97318390243469)) (node (lf 14765605060) (lf 1130514568150859812) (lf 14765605060) (lf 14765605060)) (node (lf 136904835801273) (lf 7969714100451206758426) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127763) (lf 17046683659) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161687) (lf 9150611991234194735176) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106603593) (lf 1130514570432561222) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 7969786163542802956324) (lf 3162391) (lf 3162391))) (node (node (lf 2214813717) (lf 125351171489816) (lf 2214813717) (lf 2214813717)) (node (lf 140200686117051) (lf 15301689444) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913024035) (lf 7305658327697637818380) (lf 6913024035) (lf 6913024035)) (node (lf 3227975) (lf 972874282441506864) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565637) (lf 837769593094619190) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295802051) (lf 1103472078725873686) (lf 14295802051) (lf 14295802051)) (node (lf 13503516619794991923246) (lf 7969759133148945661972) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375485))) (node (node (node (lf 1269899) (lf 981894679258415176) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 137999850012710) (lf 13893198023) (lf 13893198023)) (node (lf 208915397443676) (lf 8560262112390119358490) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5704458261) (lf 1144008871808172056) (lf 5704458261) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 125358553464916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644776136) (lf 1130534363923857512) (lf 16644776136) (lf 16644776136)) (node (lf 3227943) (lf 999889283538616356) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 837764095804915756) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751483038) (lf 1103463281961631756) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099005867797004484) (lf 828744804740546580) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424597) (lf 972886383511928902) (lf 3424597) (lf 3424597))) (node (node (lf 100066766635142) (lf 8043735279319965663286) (lf 100066766635142) (lf 100066766635142)) (node (lf 56630687883331) (lf 1130491477735243802) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007715) (lf 8560181044298291658772) (lf 1007715) (lf 1007715)) (lf 100059182202891)))) (node (node (node (node (lf 1106053) (lf 9329000472) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 1026920777444524086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047028805) (lf 1130500274231050272) (lf 7047028805) (lf 7047028805)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 119856096297046) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 105560230510656) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1103500667773452336) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 8560145022098342395936) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 1026926274868150296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916399648923) (lf 1144034160575987798) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 6272586616372495335436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506485) (lf 8560145025396877279270) (lf 3506485) (lf 3506485))) (node (node (lf 10805821584) (lf 981879282807259180) (lf 10805821584) (lf 10805821584)) (node (lf 869299194305052832) (lf 1130525561656688652) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66527500738633) (lf 828750302298767380) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506533) (lf 8560181070686570725444) (lf 3506533) (lf 3506533)))) (node (node (node (lf 106501) (lf 12214919222) (lf 106501) (lf 106501)) (node (lf 59926403915789) (lf 900822185827434554) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175256455500754599946) (lf 1103475378200330276) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 8560181045397803286550) (lf 7986667575) (lf 7986667575))) (node (node (lf 663569) (lf 15301927012) (lf 663569) (lf 663569)) (node (lf 12550824099) (lf 9150539933640156676168) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 138004682702958) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 747687703466000420) (lf 3260681) (lf 3260681))) (node (node (lf 3959644179) (lf 125351037157400) (lf 3959644179) (lf 3959644179)) (node (lf 35738356244535) (lf 14630600794) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612319) (lf 6125057699778824273932) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375425) (lf 8560262121186212380714) (lf 3375425) (lf 3375425))) (node (node (lf 12013887651) (lf 9371972904725949218860) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 1103489670777962516) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261412394) (lf 7969732111551181389844) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424627) (lf 8781695123058330501190) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 102263910350906) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 102261695627322) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14765555852) (lf 1130525563267301412) (lf 14765555852) (lf 14765555852)) (node (lf 1121530463204868280) (lf 6272640667264605274138) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403094675) (lf 139647037456490) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 9372062992111659581512) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106505241) (lf 1130534361642156102) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195163) (lf 101166076264484) (lf 3195163) (lf 3195163))) (node (node (lf 6241394709) (lf 136347495776280) (lf 6241394709) (lf 6241394709)) (node (lf 140200686117039) (lf 16643981414) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 7969759128750899150860) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 972881985465417790) (lf 3162443) (lf 3162443))) (node (node (lf 125355399856260) (lf 7379562420672666271798) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369576645) (lf 1130500273559961622) (lf 15369576645) (lf 15369576645)) (node (lf 17114718383) (lf 8560081965106489327636) (lf 17114718383) (lf 17114718383)) (lf 3473789))) (node (node (node (lf 9887652990688889487364) (lf 109960223309896) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 1116994970223165498) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1130534359494672422) (lf 16040714439) (lf 16040714439)) (node (lf 2007229) (lf 7969732118148251156512) (lf 2007229) (lf 2007229))) (node (node (lf 10000416900) (lf 100061329932312) (lf 10000416900) (lf 10000416900)) (node (lf 9076653869361651826838) (lf 139652204838996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 6051198665889813790732) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 8412580083304722071596) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 1130488178260787212) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273482311) (lf 8559964871516177481748) (lf 57731273482311) (lf 57731273482311)) (node (lf 3359063) (lf 111063023091786) (lf 3359063) (lf 3359063))) (node (node (lf 319525) (lf 954863183674900534) (lf 319525) (lf 319525)) (node (lf 12027736550504854511682) (lf 1130500273828397082) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 811059) (lf 6125012669280108625942) (lf 811059) (lf 811059)) (lf 109960223064088)))) (node (node (node (node (lf 1597573) (lf 981879286095626284) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 1144014369366786102) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047159881) (lf 1103489671583268896) (lf 7047159881) (lf 7047159881)) (node (lf 2007269) (lf 7305703369191469744150) (lf 2007269) (lf 2007269))) (node (node (lf 1695879) (lf 125353386082390) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 9371927879724791709760) (lf 11879686289) (lf 11879686289)) (node (lf 12544200348022960848916) (lf 134702926594110) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3260675) (lf 8560181050895361425440) (lf 3260675) (lf 3260675))) (node (node (lf 819742003734659206) (lf 13422362648) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 16643981398) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 693631313797922828) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 891803991053746214) (lf 3424567) (lf 3424567))) (node (node (lf 12886220944) (lf 1116987273641639980) (lf 12886220944) (lf 12886220944)) (node (lf 4765294659) (lf 1130491477332590612) (lf 4765294659) (lf 4765294659)) (node (lf 16712016101) (lf 7453205263087864905748) (lf 16712016101) (lf 16712016101)) (node (lf 3424615) (lf 999906875724660804) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 100064618692662) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 900822186901176378) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198019) (lf 134702523777060) (lf 13893198019) (lf 13893198019)) (node (lf 2039929) (lf 8560289131788860375062) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 835595) (lf 10805715085) (lf 10805715085)) (node (lf 20669939732) (lf 109958008586312) (lf 20669939732) (lf 20669939732)) (node (lf 52232775720983) (lf 138001460625470) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 828755800930730020) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 14630469656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 1026940568922259546) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144036915530023070) (lf 7453223273088327909388) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522881) (lf 1044936280431722544) (lf 3522881) (lf 3522881))) (node (node (lf 303139) (lf 1116987273641803820) (lf 303139) (lf 303139)) (node (lf 55531042021443) (lf 137998642053140) (lf 55531042021443) (lf 55531042021443)) (node (lf 7315742765) (lf 6494001592850987663380) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 1044953867785797712) (lf 3408249) (lf 3408249)))) (node (node (node (lf 598041) (lf 1116994971498381370) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 8412697184591615311930) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1103478676869480486) (lf 6376005711) (lf 6376005711)) (node (lf 1007707) (lf 7453250302382673575962) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 837764092583575576) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 116555346788436) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865689) (lf 134704670638160) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375389) (lf 1071957877390688292) (lf 3375389) (lf 3375389))) (node (node (lf 1279072873453092876) (lf 100067101294636) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 140200551866551) (lf 139654620758136) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134568226422340206628) (lf 1071957875780075532) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3342667) (lf 909834889216999492) (lf 3342667) (lf 3342667))) (node (node (lf 3691307043) (lf 864791190858891318) (lf 3691307043) (lf 3691307043)) (node (lf 15369674949) (lf 1130511268676403222) (lf 15369674949) (lf 15369674949)) (node (lf 15973810352) (lf 972878684514615316) (lf 15973810352) (lf 15973810352)) (lf 3383707))) (node (node (node (lf 774698310208405636) (lf 14228185172) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 9372062984415078187066) (lf 12819226795) (lf 12819226795)) (node (lf 1513254010252492816) (lf 1130511270018580522) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 69826438225983) (lf 747685504442744864) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558232961156) (lf 100062672109592) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261814) (lf 9371972926716181774420) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 828743704692031500) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326251) (lf 7969786164642314584102) (lf 3326251) (lf 3326251))) (node (node (lf 14966595743) (lf 109962706092076) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421881) (lf 1130494775330652172) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 828747003763834900) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 999917876880851032) (lf 3391835) (lf 3391835))) (node (node (lf 860199) (lf 100062672371766) (lf 860199) (lf 860199)) (node (lf 113263053914246) (lf 1130511268944838682) (lf 113263053914246) (lf 113263053914246)) (node (lf 2056437) (lf 828750302432985110) (lf 2056437) (lf 2056437)) (lf 116557561364504))))))
set_option maxRecDepth 524288 in
private def p37400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42b45fa50dd88b20a4a86dd09917f5436686980888e1b1c3404450d78f761b4286ac4c717b5434e36887bb0d8d1c3636486a19ffe0432149c0890d960a4c350870ca1a305b40b88be8a19f019c0348bf4a19b2fdc0b68bd6a19701b484550c98f961b3a84ad0950d6142be2638112a1470a0c02b82db03d51b6e3d586da989331242038c4ca0ff199c86544198ce6199c20c90a300da41fc857828321920954865c1b1044d43268578cb7218b199c331838505b60daa857d07f18b607dc63b507fa14610641278c9d215e015c14181a920fe07aa861c16d0219428e5cc8419218642c461890a303064312851c419218609e4333866321460dba863c7cd0dad43160a88c0ca18719cc333825904ba01c413f90c18356089a85fc6650cc6404c2248cd7199a339420190bb19da11c42a150bd8f961d2a85dc45d217305c485bc089216b1a6436150b38f9a1b12858c17d0cce198c13c838906dd106620c8cb6a15742543745091a12205440368b9899d3184c303805500ae0bd467444198cce198c8558419193a0e141b790a1811e0a8a4d0c6670cc605f41c3836e8833428464584190456316c1168b99009601b403f89a105b642be0fd8c76a15b060c84250ab883242846458091012e09e464e822b045a316c5cc90a9809601fa853c0d5022d429636987ab0de1424e36787cb0d6110668538cb7070a327484984190cce198c0e98c5b03ea31dc85282db06e5429e84986670cc60dbc852c419050609e463b8c9d03ea074c62d50a3870a32da850c66703b701c40ed4ff780e63fda379c6a10de5424e0478095030605f4849509f8fc21e963e987a4a13b0b7408b509b8de6022435086caa12f199c332909683b709fc11141d383a600740ed50998cce19944ddc06f0291106620c8ce91375425e06e814ca12b1f2c3615093981a30c4848c14f02a22f245cc908b809201fa83ec66508d21194677ccd720263372674c6670cc6026c04e8372937726ec141827918ee07ec64e49bd8b12177a4ddc4190cce198c1b58cb7070a32740fd820118ee1aa462d49a18cce198c047809106e51e6e14186a9835207aa20cc6a90c0e17fc20c8cef0ca60b6c0ff8c7688331aa420c864f196d1abe0d481ec8d5317742d085dd0d5e198c4e189bf0cb20cd44c189bb0a9618b43cd879f0d521f8c341479b8b1241f2357c589083213343318659066a33a4357862913411abe19a8659083213342c48ce90cc616844c289c10c821ef4357879b137a152c83ec58108163392674c6250d0626767ea86408833181c2ff8ce9133a41f4845865119de260c20c8ce4a11726742cf908b137d423e02c83a707f5423600f803303a1422e2c4899d20fa33a43318983138626ec316854b21161f8c354879f0b021024672508b8cc6270c32c83350d0541f62d0907ca11318b434190878fba1abc3e7c7cf0cdd41f630785ff07ae15ba4ced07d133942163338665210301bc0a6499d99d20cd45f6908119de1994331899d097e13046768cd70316420e23a8542933b164c4ce508197da33a433186590b123f5c4e089bd0a96189c32187bd0d5e1e6c2c084c113413f5e3128fd6a0ff0b6c65b507d85ba32da83dc6250c860db62c485dc86d70db4050836a8e43028c1b746ad8c420f5429584b28d4f1ab439041f9861a1c8c39286af0d4e1c3c3de871d057a190c0fc82d0a0a341443915079836606d430d5077893a1dcc32286ab8d561f1a83ac13b02b541ce3129054a07b40f43915071857e41be3df906d8fa61c42835c7c10d521cec1bc506985120de234cc69920cf1d8423e50658c660fb4264506383160dbc830c0a50a81417e31d861d05f6195282ec1af0069416e3578736a0b318c4342471b8fbe1c6a82bc5a50bb9415632d86848e271c4c1bd86a90e75414e3ee90518fbe1c3a827c2bf1ff719bc7fd8712a09b14a433d504b82160b4a824c2a703ce0b423dbc7b70bf51dbe3e1876e8efb1df43ef86dea08f198c31c8690a08b0e142f150438f061e3439550418fbe1df281fc77d207b1f7c3de503b8c3a169432850398ed61dde3ef8776a06f199c1928327056e088281ad02d0c3540ce37190318f861c4a817c2a10532029a816c02f00621552815c1b905020882814c10b0995409e13e8220a04b14ac1ef844ea047187c2b750218c620cec168501f899e4076241849aa03706b40d5900ca0330c948068071035609fc1105017869e0c9280ac0d901ed404e039846f075e1112808c0d501ed403e07b802f03ad0ca6333832f065140363338328a017023c049853aa013062429d50078cc64016198867aa007024c0518196a00301641fc4fff8f561b4a7fec66f0f263fee3e187d4835f06b40d7861a9ff3016423783f89fef11c42224ff58c7214e27f9c64f09e13fc60bd81949fdf17742f2827b1fdb11e40534feb82fe14ea0cfc17b032d06660cf808f0331195e30e86569fd3187431c86549fcf02840cd4fe58cc6199c53e4fe388f61d2c3e587608a7b05fc0cb45398a7a028c29c4fe18cde0de43e887d30e713f7e3ef87ce9fbb0a041114fdb8c86157c7ecc7bf0f231f4c3c84fd78c861a0c7eac7bd1fa71f7c3ee4fd181ca051a7e7c62b0c893e46246848f00693e3632285ed05793c567c88f8d0afe3c527e6c1b104fa07ca7e5ca9509aa2a0a7e4c9fb09aa279a7e3c1e7040d) (ReplayFast.packedGroup 6 0x63c1cb883f0cc60cf446c8b6b17a61aa44e08bd096d70cf433181e716d5452e13b81eaa273190c887c66f0f7e1f4c3e848d9a12e0b2c331833d11b22ea4090895891b30cf43398aad22ca0cd40c78397107e198c35488d922be070c89c895891b32ab414e91648deb1ec437a4841824a07e441f8aad22ca0cd4339866310820cf446c839717de425c5e682cb18261aa460889c183860a744e048d98cc607e4092833d11b21994333917303f2049442c8cc1221e042c0bd8bcaa21f04940fc8859107e0474660810b17952106420910ea12b022484a806090832104332885d0cce452c8b98b9ca29704940fc8859107e048c8a58bcb02f604728a5c8410cca45d2887c85d17de2e7c84b910f179944f600d814aa21f048c47f485d8cca199c42e902180de4532660c66313fe0cf45974be7825604c45e648df97ce049c61548d7897e2c7241fc66311ae0cf441f485d83f2049455691650f362f2c42c812702562fec5f78c0707222fdc1028c0b0c9e0c0242cc66311fe0cf44ac479b80aa035408d41f98f3621745e581f9181206243338859023907e6332866714c607e47f2485d8f36199c42e8125155a459419a86730cca425c0a4814b011e05e400d80d7072e2f345cd815516e60a7403f46ab8d561dca354c2770d511e6e33389d1121e042c52b41258cce04943cd916f17fa32846608bb5121e0bf409088df07223072660c6650cce298c7f280d7210a06140fc8cc291bf19cc8aa83968f37199c092885d10b21e6c8a58667173a03b4487479b8ce644f45fd872317ee1e6c5f881c303ea237c5f98255050641fa3cdd13d0e462fdc3cd81fb17e51c8e3318667070a0daa0fcc52f14ad049632c8125037a44da092c1250cc6199c81081f90e4633040c1837304fe27841c286730cb209544b282a90386443a660c9e1070a2c9c3328a070cc6288c3338373031645dc6044723824a2fec0c190da824b32848b781f90cc6288c2ff860f0cb20aa418687230fbe1c3c3de82bd057e06f40e38a190ae216245b28a210c9e23fc0928cc096cb18943214b27850e17823bfc7e10e3f1f4c3bf41f983f218c41578659061a1c9c39687c30e821c7c3f382d103ce196482c8665168a14bc59341f9855e19643318b6516da18ac0fc514b8cca199c0c1814896cb0abc33186590cce0c3439187df0e1e2d946508bfb03060dcc141827918ca46146464b658ce217fc30786630c22256415e82bf037a071c07480f116ca2c242b8864f096940862ff860f0cb2198c8bc82af061a1c8c393872d0fbe1f0c3a0870f0e6e1ef438f87e722fe460c81082bd037a071c5b2859f0ae1408632c82af061a1c9c3e1871f0e461f7c387914b204246160fa82bca30719643318b6d20b2198c5b6866523032d242978b2ca2ff18ac32182d103fa0de28bec6650cc625644a1917b8a5e24ea8bcc6670cc60dd41b58bfd00de45bc33288ff22f2330c0c2814d01ae048c5da51798cca281c3318a2322ef14bc4ff51758cce45ce0bc81488f831f0c3e051718d9602228b7cbfd212e2f728b6cbdb22d7425c5fd476d8fa61db28b4c2a9057d459e2228cbca2bb089c63e4aad86ea199c556915d1fc945963338aad1461457e331866722be25ba8b1cbf317fa184c303866717960be41658aad13a145861c28bfaa2bf270419e8964955b198c8af8337067a2ab28afc66314460ce44f0514ba2960de482dd05b0e45457619d89d0a2b70aa415e5159997a119c663515780de199c1128223005e0284842515582f242628a9c58b1fb5425e0c09096a2a301bc33286672299453e03786650cce00e45da914d81ae052a8a5c2af067a0c328a4c0bf21951f763ef87dd20e5451e154830d0e461f7c3de8642a2832fd42d78c02a1bf09841318c5ca15f321c64090df134305d485748df851207ec2f08287228626848a0914705b62f4c6098bf3024e237a8a3c2890bc20a1c331866706e6451605185d8a22b11a42329114a287198c333818705ba0dca8a0c2890bc20a1c3318667030642b41b9802f00360b6c0e8913f840230d289ec0d7215944ee0d481d0a117023c04a908aa243448489d8b71029e2dda89dc15502a22e7289ccba502422f4286ec0930bb1427602a81872139239633190dd0bb1237e332866711ca04ec46f51378552443a880d101179605945e6513585121782350c6a10b9944ce08680cf01922e722e6c6c90de202242e681e8a263084c897c08921661bda896c6651906404c640512b82fa26841c38091032944a60d3857f03d1449e3dd86eea24b2f545d5912382460432890cb7b173e054c5f7511f830e0b7488c511d8dd6446e3dd86b4a233015408e51178b5e31b288acc6d202631aa889c46118dd444604490d30225443e15e9051061944363ef8722a2170ea422b51098cca441e8098cd0a20b0af4881d06f0c8544060b3816d17dd43fe33386630c26181c0be89a105ea0dca35ec7cd0d7943f63328bf3180615fc8098c009fbf17ec3378fdf0f65421e8438684a1f7421c83950f999a243d467050f78f9a1bda87ac47521d543ce36187cb0d7543c6233846b199d1a963aa80890d4a1b32877c6c7011143b63dd874e87ef0e8c26383f6a1d719943318542a1d300bc11350e78cca119c23590e59926404c64850e38b5e0e8c27d843ca12f01bc84b50e1a026335286fc0c7019e)) (q (ReplayFast.packedGroup 6 0x1a140028bf318ca31845d48391029e304a002c2c506ea1aa417082db000a2fdc5d690cd17ae323c06580390246043436786d10f961eec358872f00c2020c055834317060c24036913a800b0e4442c8711000a44844208bf090b32e745cf8b9b024e0012388c1230e211aa602b8c41191a06a413b81ec8d0b18fc342805710b2015c3548c3d035207ac14285de8d53015c354839117e22e940a78c108d0b0c0463245ff8ade162431f86650cce01bc2ff890b186a3184342829d03a22a5e017814a9217015c180885998821aa464645ff8266048484b806f0bfe183c3338c99068221645e88c3d0ae22e9461c812312160a7454b4c998c26181c6328c61070a0be242cd1550d0a21640e886731932093c64682db072d326603783410d0a21640e8867317cf0a7412c456f8cca199c810856e952f082c474456f8ade2a5c61e8c8d18c206a48514a97870a42c45fd8c6522ea31022b7c63f152e19cc30986070ade0e4c6328c4105e642b22b7c63f0b122a5c2ff86130c1e181c333917905f22f9c5fb8c3d17ae323c02781a903ae15bc08083db095e326409589050ff60c2489dc34118f12f9e1c8829d2275237e5f388dea27717fc332860f22762fc45e88571182245ec093813b128144ee027913aa2f7199c0e9890b17a2049c60851798c7e0c0254bd17922f60c0454b517b81aa01540c38116a2f345e416e82e918c945e606a8a9705c2330461a4a978ce60e4c6328a97188145de0ff8203040a18fc1828c41191a3194899c1a916f709dc4acc05703d900165bd917722020b144ac8061000a1adc7ff913296f702cc0558c17182221045bd40058bfe183c5e98bd117ae06a400281d103a6014c2b75177806e00e45d28b7110822eb24acd10117b6306c5d88959226545d660d81a9009e07441278151170d001616282290482093c00282db182645ce0a88b7e800b45cc5e68b7b229a02ac0025173816600148a6815116e5457e88d86bea29b033c086400580ce1b3c36987cb0f561ac437d8061000a00dc5c08b8904d644f61848210a15b015c354495981661b3c01c87cb0d6201824a1c0690421081e5b282070dea1f1242cd0970c26181c01781a9215a0be241fc28f06f91a1603786650cce44f20fcc33906f104860fc915502410d063338340824307e484b806f0cca199c0908859025a049c8a68b9a824307e441f818502c61a141ba90970cca198c4ac894322be04848bd8be88243199c0fc806f0cca04848b1c0c7029504860598121058a0434374c6cf0f961ba40c9515f8cca250c331895922f630b241fd09903f11c963e987248e2304b45e6468583f2457c38889190d0a0de4100883e8d0b199c487866312b2196439c873f0fa61d0439287e7061a17b48be8684a2bf425c42c812d024e45445cd4859a12e2f340919151173d1ad6093916317d507e635a8bf717f607e41028c0b0cc6199c42c864f22be295c5968b2f22cb2d948b0c2a920e1457e35a8bf7040a302c5fd88590c9e04840fd8bf305c22f2c33286630a7213bc6048425098e300242cc6b517ee08045f88205181607e45ce804f03f62fcc0d481d70ada19c42ff86110966040235ac6b522c221624abc74f07e5216635a81f9173a048430986070cc6199c42c8bcb05e60be417d839117de049c4ac890f12ae0aa415f87190e821f245b2820317e22a5e02781a913830a740e8485983f22e7406a8a9717e607dc8af46b582421ad44e08859152e184c30382f117e607fc60591638c9e0c1254bc12105c22fea42cc9c110b201745fe8bcb22c6049c13b8bef01860a8c1148a97032941fe3b48c078e6a1b0254bcbcb02e6198c333809502fe41fc6048bf5219e09ac6038c01098e2a5c52b8339165d301e02b86652026300c23280890d8a1f3437b8213034207b24e0cc0702420b1433286630cce42c413c8bef06de27040598163030e062c5e58c09024e018435887cb0d9e1d5c088810d098e00240088c012026300c232843d0a5e2562603c6630cce017c42c827906de062c8be8c0890b32ff4388c6630cce1c4235acc0710b21ad420d8c0491af0e9c1fc4859980e198c333827906de061c0c58bcb11ae302235ac8591816301c0fc8b9d0d6a2fcc8b181f701aa457e5f88cc1809e03da35ac12104ee27045b586b500c204ac5fd82e117951ad635a87bb0eca176c6028c0d08c211fa5b5c0b71809270601b803b16ee25565f8885d8182093c15148598bfe181c2c48651060a2fea420c06d0182093c85448158f821cea0fccbfb102a07e40908305107e048c0978bcb180e0b843278bf303fe302a41fc6590cc6199c4ac890f12320ce489b481583f20484331866717f608040fb8bf717e643141708bfd1796048c388c959121e0ce448c4341836209f411341f982422fec17d80e90cc6199c0fc8959121e20544ab83410fa61efc5b2859312a90d061548121058a19643888725057a0c3418781bf038607dc19f834104262fcc37c82e10f762f2c368913283f3048c0968bcb17de0b841c8814997e607ec5fb412581da03d44994121824a07e442e8121173a03b442c41218cca199c0378121030a0522090c12503f2217442089c1107e2dac5e3812111fd2dae3328a070cc6288c2978cc09383198c41f8a230cca281c84b9099030a45dc5f448d997d219fc5f6483fa12e19cc5569165066a) (q (ReplayFast.packedGroup 6 0x84408b85c70612062c663414b824e02cc0b1808f0142052c033914d0da61eac36486f10df607ec0fb81ff052a2ea4151885d045230e462c81a704d2176c109808903d2171c62d429582c6028c0508663175a09a404490e70bb232720a5c11b014207ec0fb895517ed046e05080950cca199c0c2811b02960a54639414b8142026c04a86650cce052c88ac02f03d9442e1358261191d28c605180a10cc6119c2ec8cec8d5316bc66d42958d520a5462e46a98236436c0c18c670d5204cc090816301460284331806904d6022436387bb0e9e28c463685af18d3176463b4a318236436c51880a3012a1994809844518d60e741d484c707e2101c63450db8cca4452860c2731915312605180950cca313c8098445189a0e741d484c718920fc2859c0a30142026c04a8665197a1114657c03303e52dce20383f29463425c08d8bd30bfe2f5409981210146025433286670e222fb42d78be3088a00c40a54711814602841a3c6630bb1046e84b80950cca199c08d83470e2228c45b94347a12e046c0fd8bd6823705e41a3811b016602d460b411b868e046c099812102f206140b180a3014207ec0fb8c17175a045c3d58cae996b11b483e4347826604840c181f703fe0d1c65a8c45173a331265ac0a1068e05e40fb81ff2042046c84b81830c26181c0ee82f9026604840c28163014632d403481a7022e1eac86d85af218242cc42e8c56a1b705e46578cb7996e30ba505c6650cc6199c5058339139143060bc81f703fe408409981210142028c0b181850236425c0c186130c0e077417c8cb5022e1eac0d38069012a19c433285af21662ab466d50b384de046c0bc81630cca11b404486c70f761bbc0f4857f195e308c8098c20995f1b4c6574cb58cc643043318c5718b2176c8598c5a868f05e40fb81ff2042046c84b81830c26181c0ee82f906ea32d41a390db18720a748ab50db830a198c860c083190e32242ed8c8b216719fc50a50ab8f561cc2608cc1501063042810c0b3016e309a1a3c26f023604cc0908179030a058c05180a1022e1eac3698731068e32bc6168c2f0cfe32de2ed8c30995f058c04a86650cce049c6574cb5823604cc0908179030a060c0b180a3014202543328667183a31140598127010631f408b87ab0da632be8b1810c823704cc0908179030a060c0b1811b0596307466181fb03ee07fc0f180b3024e323c6228cc5010631f40348b9d06ea176c663846d194702248558192973b020c63e80a301420254338866510ba176c66385af197a2ab688584448237060c84b8aad03f6046a556d0970e222dcc04a86650cce28c6518814a952f0dd411482a29463425c0bc8bcd01ae05545cd4711a12e07dc4208bd08d6b1994232846917c6404c5f04295952e089a08dcc8f05962f5a08bc269034e01a433186c90de202240f485c70bb241f46764005800a199430986070cce017c02e805b173a07ec0fb86b51882323465a808318f6046c04b809d0142029413c827b19420bc465b871117b645b408b8309005e006c0188445194e07442d78295155a28c2388c269034e0b2c0958caf1946436a08dc08318f609a40d386130c0e046c60d90b101863284178871117b60b2c0958caf194645545fd4ca382e601a433380cf061227142138425194632ac652839f08ba30f600a808921661a6a388c069020601540bd916d022e05bc184802f0052006c053845903a2022411486cb04221bf63c486fc8237184c303812d024e2ec45ed80d500aa046408d818705e11ad65ce81f703f6001431f871104be09bc1348bad187a31148588385230e1ad46084c3d810631f48588385230e2e9435ac6b511bd2eb63338c3d18f21cbe03890c08e232e740fd863f0ce61cbc3888c17025a049c5d68bd7204245d2388c63f000a2e7439781f70e22460c6228c11230e44828c1cba5025a44848c1918785ba1c8a8c1d1831769448609388df17ba0e1435a4ba5983a0e1418247118c7e2e7439781f7174a03a409687111822425c8904ba5974a18fc5ce872f06020cd4309860705f2425c8c19121908244828c2c0d52255460e0279010a2ff45fc1a18347061219fc60585db181945fe33187330f121b2c044846d20fa45f613d85d8a2ef45dc60640838356020a5d2c63f000a2e7439781f700ba31645d28c11024e05a45e8909701aa2fc48958c5722f60b14182837500ce45f439987890d96022423685db20f945f61a3867f0bb6316a8bdc055023544ae02a818902311cbe0fd872f225545de1848c8aa25744ac6478387060944ae89580ed175945462228c92a2570cd4309860706020be4866c05501aa43323a3c7bb0e8d42760e981d7173f06ac12c4b9d973a31945cf902117a6049c8958c12a043035484e4b9f973e2dfc5ce915117e6319431f902101aa44ec0a88c12a2eb0e5c182513b80aa43360bd8118a1471cd43aa50218c26181c17c83009933097c5d48c5d04da32625d4c06d0cce09141114b9f973a319431f830506022ea45cf4c998bb631da5d4c38705ba304c0938bd2973f0124309860720220be25cec0ed17512e0e8798088921706ac0e848598d8a0222397c39106091b3e13d85dc8d5302cc8aa8c128d0b31e41848c8e8bff01c41a0456f81820a8a112c15110822e1a041c66700e2090411240058b3a16640ff8203040a16248bb856f0bfe) (ReplayFast.packedGroup 6 0x1eec5ff874f16e5255e08d8829810607dc5f8474b81f205ec374874b182607dc608474b88da045c0b1806701121b1c3dd874f0dd21bc436487ab0f0e03e40c380a1105219fc3a584fb19062ea40a88b8e9053028463e8ba902a22e223a5c1630a611c8e0fb8b7c8de3028c05080950cca199c219844500660e741d4822718fe3174376912c8dd3045c37446ed8afe2dca374c0f90cca061c236816300ce022436287cd0eb21b243d587310dd2404c36187cb0ec2198c33386ed0cfe0c2453846ed997e32ec375c40b08f51ba6033846d02c61ad465e84fb087716bc21d46b58cca196433186670cfe0c24533834914fa13ec27c84f50b5a16a463685cd859a0b1c7ef414b8b5e298a08bc0f902f6408207cc117014202543338bd301f22f5411381ab03ee2f4207cc11717a603e45f681fb03fe2f5c2ed8bea81f3045c5e98269052a2fa435a811b1796019c0b180a10cca198c07c8be309f616bc5a5867f17ba43fc5e680b301121b143e68759087503e60a5811b1796019c05180950cca404c2228be10062007c1ce83a90afe2f7c01e840707e61d2c3a687cb0f9a1d0c34d83c5002a125c06580f917350a5608b811b0c26181c33186670316062417c8bdd17962f4c0fd81f703fe2f5c5e88beb01062f5418485db17da0a540f389d50b8a274214ac11703122f4c0fd8bd702362f2c0c58bdd03ee2f440418bd50612198c33385cd052a29e22e6c66714e90a560c4811717a607ec5eb81ff17d6176c5f6811b1796062c5ee81f717a2020c5ea806704de05fc5e680b302c6028c04a86650b5e17245f18089202611143638be517c20e743dd840b12ad052e05080950cce06840d3822717a9045e30986070206045c0a586e90de20cd417c82cb04de046c0b180a303f607dc0ff829517de1bb45fd8bf717e20e440418b6b105245fc5fa429583ee07ec165826f02c6028c05086630cce019c14a8c17204230440d3830913aa0d0c39887ab0b9a1764618429583ee07ec165817f052a271c658839119350a5605086eb06122eb4391839102760a52391cc7b01063102375c6650cce1bac4e446f18296045c081811b014228d44ed8723183a2ff403381fb03ee07fc6508c8f07221bc2391c0a10206045c51a89db029643fc08d8bef019e019c0b181fb03ee07fc60d8c17182230bc51487228dd3045c081811b01421ba451a8a2b17fa43fc5f74a3582fe062c60e4a2b819e019c37483750296045c08181630142198c33389db03f607dc0ff86f121fe0dac60d8c17182230bc514c2c5204209a465b846d222212fc615864f17491bc60b1808f01421bc46478c45198a0a8c041885d0bb62e741148c7d1712331c13480ab08da44c2505c7d30f6b1ed42fd49db998643fc61646e986ea052c08b81030236184c303833505f21ba437688d7138f019c1378163011e02840fd81f703fe326c62b8ceb0546020c42e85db0452321c5cb8ced19c2069c18480ab08c244bc108495584520842376cc0902fe2fba374c2cb1416199c37683390dd11bb63318a148dd7198c33389d50dd314bc4e3414b822e040c08d80a30142025433286130c0e198c3338bf3182643fc0bf82f918ce31cc0a586e909f631b4809844518d600cc263822718ba0c244e3833b14b51ba633286630cce282c19b833b14cd052e08b8c1302fe31cc86d80a1020643fc63386130c0e0be408d8bf300ce058c05180950cca199c0a58c5d044e088c0198229088a31b427d8295053a318405a826505250a5633286630cce276c54f833d1455052e08b8c1302fe31cc050810321fe319c08d8bf30cca198c3338309029628d4515852f1451052e0508103022e304c87f8c6704d605fc63990db029631841c88c648297046c5f9806702c6023c04a80b5052608a4116822b16fe42a461a41178296255408b81e3052a0b143918c64852b052c4aa811702362fcc09380b302c61ba48a641e38146028433181df8bb2178208bc18b0166046c0b180a3012a199408b8295170e1bac37687bb0f561a7436886c9187207ec0f181df17ee326c03380cf01120054232839d22a130e609380b302c60004001810f03f6078c64d8089098e117c232910919252e1e09380b302c6064a14ac117058a1c8c14a81f718810a5608d822517f5045e08d81fb052a2fdc5fd8385022d0a560b181fb024e02cc033914d0da605443d581170d9207dc14a8385170e21046204aad853a0e5a0a5c6630cce0dd40a582c506d6255608d818f0206063446bc6650cc614e2378c0a1012a199c0d081a722b90a3665f84010146026c20584131976235c65c414b86ea049c059811b02c6045c5f98067229a1b4c3d586c9029602241468c350406080463a8c61193245ca146c11b17e60a34630884122e5052e05180a10cc6444c63441178236028c04a86710cca052c0fd811717ee04840fb8bf1010607fc60585db181a2ab48a0411782c607ec09380b300ce453436987ab0d92045c0fb8294822f049c0b1914d0da61eac0a58117016607dc0ff89550de209c437d85db1912020c62c49558142025433381a1044e05445c046f18d92019c0b180890de2028c05086650cc6199c0f485d90df6171c2e68b4b027629f237dcc8b0106316a08bc12702c6453436987ab0df61bc436480670166028c04780a10cc6069c134808903d20a8c2ec82290426)))) (q (q (ReplayFast.packedGroup 6 0x4e40bd817d02fe236460a86d31462022436286c90f9a1eac36b86f70eb21cc43888c21202630b461783090cb2148c5c78cdb09f219fc7f282c9069130be5f484fb17c530b667684fb13b530862ff86d30612199466b8cd509f619fc6678349088a0b146574c15982a09ac1368347198d30562ff8c7d068e2f325e5c9db08b633925d6d12d08ce322a5cdcbcd179504e646b8138971f2e1c5cd49559842053c0a88bb9171a2104845895518992e0608d80f90bfe433c0b180890d8e1eec36880a1013630545ea8127229a085616281f08273046c07c85ff219e045c51881630da62e040c68711083209b404486c50f9a1bdc332813b0272085466a41398276046c07c85ff219e078c08b8a3102c61b4c5c0818d0e22106413680890d8e1eec368874f0d8a1f3437b866509f604e48098c2317c6053c0a88bbb171e21048458229187104e609c813b02c6198c3338c2117c2305c2978a709703045c5c08a31814602843328347196a33545188b72970303e42ff81170da6061c46c826b0612046c86781630cca022436287cd0dee1c445c08cd519da08566169013029e054466d8bc7172e16bc845822904292e0646c830909f6276c54fc67f0cc6199c53849db8cca33ba46cc6651976330c80984fb19791b4e89684fb190d045e61788d90e2203e42ff86650cce045c3698a6313b6062c63e8cc7170228d62d78cbc93b7199451a81170cce1b4c531866314ce276c388811b031a106454bc5c514c11b4e51a89db175a1c4409c8a9703161b4c54f4a3593b6236438880f90bfe19940c7817d146a31f46638b8117ba131c65e85af09f62c4a5e5cc7d04da331a369c0f90bfe046c0b180a3012a19940c6841904da30545ea8c87098e13ec60b8c830da611143d5839d07521d441f8840718fd276e46c8bad0e22046c07c85ff219e058c081818713b631f4663826d01121b143e687591702438c65e4b8181f2028c050809b012a19945e5411791b21c4408d80f90bfe433c332813b026e2e040c7817b02fa28d45ee8c7d198e131c1368b130b5e045a5c0ca9703161c4454b8419030e03e42ff86650cc62a7c1368bd5190e131c58985cb162d2a7e54b818703c603e48628bad023617fc867816301121b1c3dd86d118362f6c60b84c719612a5e46c8bad0e22078c08d80f90bfe433c0b18c7d198e3074136814f02a202245da8b890d8a210484587cd188a08a434d86f7153d23665d68711023603e42ff90cf02c62f3404486c50d921f343d586d70f0e30bc5c0817b02fe2a5c86786650cc6199c61a8a67027e033c46c4c35a2ee0c245ea8c870cfe131c2994a97985e04ec04d80a1011e058c07c811b0bfe433c0f18bad0e222f346178b8102f605fc54b8c349873046c07c85ff219e084410a81a518b6315c2d78c48986b198c3338c8b17aa0b3c6434c2f8e2203e405180a1013602543328bef17972f2c2224c1386122a5a5d5cc15029e2eaa5c0cb81023603e42ff90cf175a058c3888bcd01121b143e686f70dae30bc184813f001e08441148c12985f046c07c85ff219e2eb40b18711179a022436187cb0ec21bac64242c98b5216b41644b818cca198c29c8b809857048c0874955834a255260bc127021d2e06388811b02760cd40c68c17029e05445c086630cce2f245e3867f14e12e0606a80f701f217fc3888bcd175a078c08d90cf02c6023c050809b00922a5c5c04c1781f217fc3888bcd175a078c08d90cf02c6023c050809b152e3052357c0a101361aba609c11b01f217fc8678bad02c61c445e680890d921eac39881e3011e028404d8c1183e20a8c162837506852a5e04486c90f561cc436287cd0dee07b40f881a1058a084454b83429817131c5f14bef81f217fc08d8bdf824245046064bd18b5e10f25e6c26b21812f2e01981ec83d70b140f54bad8e2211ac22e8ce4946b28d4661817d18592e968628cb0973b446c3b24b9b8b5e10e25c3c26b06120044009813f086a085a167c4c70cfe296a164c2cf05923f7a5bec67f09f614c25b9d01319b5045e0b181170cca32f48599013058a32ec5b5c4c722212a7e07c85ff18fa046c86780a3012a199401d81a5002a084c1ce85af22cd28ae093914c945343c466b846319b9276e661818917b92756361808893a3442c1328c7c938f176c671474b8bb6302a07cc0a30cc602842ec80f88de30c2452e46738bb6331208bc66508ca11a465e9013197503e607c8187022e0a5614a827104e6319a14acc7704de331a08bc11701f205ec0c3829501420254333867318ee30c46638ced0de2322c11381ab03ee316a378c11b181a019c0b1907d01121b143e686f7011e0c240d3821104524242339c11701f2061c14a811b0cca19cc6398cc318121bc464383090e96119c2358957a1c2336a3a5c6f1190e069c08d8c0900ce058c05180950cca022436286c70f9a1eec37b874f042e16bc66d9013088a33541ce83a90afe2dcc66546f18142025433382270dd306ac0fb8c568ce7045c07c817b030e058c33986650cc611b43a583970dd2255c03380890d8e1eec3a786f113a2304c6338c6d18c219fc4e349d1814207ec4e4c1f71759271e1bb84fb153d255e08d81488dd31d2c08d86e902911d2e23681170236058c05180950cca1d2c0908bf312ae433c5fa9141011216bc80984450d8e43f4600839d0752) (q (ReplayFast.packedGroup 6 0x31bc65f81a70afe0dcc16281e88d6b04e433281172026078c0b880670cc6199c184826b0d6a19fc53c86cb016e3082365c67f196a022436186c90f961eac3b087310d960d22369c3a90182115a365c67f0cc6199c332901314f232d4365857f0dd631ba365c1e718d51ad635a80b719c91ad613585cd996a022436187cb0ec219948098cd7196a1bac67245cb8cc6199c53c81e70691078e09c8cb502e2019c07c86630cce17345cc81e30bfe1b4c63e828306e61ad416282e917aa033c26391110276295c2e58a5a83c717340f186cb04fe09d4617cc6703f6323a365c1e3027217345cc811701f2198c33386b50d960a54133827106de31841c28c648d9701cc33382270356088c1148cb502e2019c04486c30f961aec3654c2198de15fc6684b998832331a0f1c1391916317413881e28b9b17345cc8275027217825ccc5cd04be078e36981e31909173609c86b50b9a17fc3698a9f8bfe32142058cb500ce05c45e690b68d6b02d405580b7190a32545d48b928b9b04e419a8295022e01cc65a817100ce199c04486c30f961aec2e686b50446089c11481ab0d9717845d486cb0e4700dc03b46cb8e462dfa35ac67f027232d40338171066a0a5404486cb0f121eb43698c5d0afe174a2e6c07300ce03e43338c8b0446089c11481ab18b642fc01d8077173113e63c487ad0ba5045e09c84fb196a05c40338cd9016e045c12f80890d921eac39884f5190613e465e828304f2255227cc4f90b5b09dc2f044f989f61ad466e44f584ea178208bc4fb19b202dc09c8cdd09ea13e465a817100ce03e43318667022e320c13680890d8a1b1c36487cd0f761eac37b86d10e6216b42e68cbd06e6178416282e9216230bc5158c228b9b33741848a9e8b5b03e4331866718da16b465e871106dd16b663681a704da05c40338659061219fc1088217069216fc2d685cc822f199c08b471183f6329c1c28c928d6b05c413686b4827304e4388847318420d1a388c1390e22308613d828517dd1c46388834697df326c0fd8c72975b116c1d18b8188160fca388c13919b6338404c847719aa2e0466186e9190e2eb438890d0975b199c07c866306de102c09c8cdb016e019c5d6826119362f2e1c28cb0975b116c85b4b81827211dc66a840b0132116c05b806702de1ba4643826b216d1ba63338341044e1ba4639413982720a1413d825f014a025c27d866512aa404c22283a90d3228c663781fb19291a660b88067016e117c0f1808919921b0c209869892ab255464941398cc604e42ec495583f631b2366d02f070a33a209cc13b027213ec333847708e6333c3668c2f098e294209cc66316fa04e413584fb02e204ec033866319b202dc22f80890d8a1f3437b85d90132027c518413989f619944aa813900e611cc013844496fb11cc2ec4a3588be02dc3754a31812628d45188210946b06840d381ed18d928c63388229146201fc026844e946319c4229413989f625541678139225925563338c83022f01c41a081168e23450c65846cd997a0a1c8a18ca6859f199c0388281044e00cc3328473088904e627d80f90ce21994333811b00e611cc22280330752115c09c81e3190a0a0411341e380ce02dc20590ba8273199c12f8265014e089c0608c788237199c641807106820a0408bc22718da06ac0fb8c4e81f3046c08b80b7180a045c05b80a301421994333813902fa05fc0f19109059e0d1c07c86cd1986336c676830902951b3607c82cf022e02dc0f19109027205f433286630cce1b345318a670e2219fc51a47118142028c08b80b7068e3392366c13902fa045c05b80f9061232fa07cc0f9022e02dc2e4c5ff19090b3e0f18117016e442466c813909f6045c05b817f19c1078e388813902fe05ec0be8117016e03e42ff8c8517ca32fc1848ce519c2198c33382ce8273408408bc11b01460284332811702723004809834717dd04e608b811b01f217fc86781630146028409c81e302f605f40bf8c151462022436286c90f9a1eac36b86f70eb21e1c1a386650b92404c366828d175a033c09f830918610a365f6828d198d1b3663e912d190e2df464545c997c2320465d828d819e0c2409f41e38e221b340c58139022e199433186671702078c146901322b20c245338a630b922f2a146ccd71452118488441e397021c4405080a301f2045c366818b182a062409c81e3023617fc8678163011e199404486c30d8a1f2c3e686b10dae1bdc3ac8c2112aa404c5d680cf027e0c2460e8cbd051a049c5e88c39800e01825d6cbdd17c62e1c5e8495599760c244aa4b818e22028405180f9022e1b340c58c15031217fc5d68b808d9b03e42ff86cd0e2202840518c15083209b40f190c518f51b3638880f903c6045c5188139023617fc867816301121b3486281870832312461c8c1b0cca404c08d80f90bfe433c0b180890d8a1f343ac86c30f961ac409c8bdb024e315c5e88ca698af028c04d839d000e0fe420080609893045c6524c3981f230b62ff8c7a8d9b1b243d587870d8a1f343ac86f70dae433c0b1808f0cca1b346108c2d197630d68098c31887632f2616c6650cc6199c184895514ce298c80986a98cfe1aa2610cc31198e42441848229027e003c10846cd98fa321c64585318cfe14c2164c6cd011104e608b811b01f217fc86781630146028404d80950cca) (ReplayFast.packedGroup 6 0x1b143e687590dee1b5c08b86fb170e276a455c11d022e03e433286630cce22cc672857f115629845a383090cfe2eac6434b97972e31ba4e3c11d022e19943318667138e33846378ce50cfe299c1848c85010607dc6294b87970e10da4e3c16f023a019c239847719b231bc66883a304de022436387bb0e9e301c1f9840f138d301e2be89c692af1d3421dc7cd0eb10a360388275014d047646b811d07f20a346338c0719750fe6332845f08b6255a146c43b023a045c07c8ba9052a22cc332901300ce05bc04486c50f9a1d6408b86630cce42d41fc8c4d0612299c622816f00ce045c36287cd0dae0c2409f80c700b203e408c828c989b1b143e68759022e019c62643f9880201641ce83f8988b2f4464e48b38cca198c3338cd519ae19fc53388b3061232045d5c2750cce01c41118b89853e029a378c0c3032d10ee08e811700ce199404c80a508b21bc46618cbb02e2404c23b8cbd052a2e6404486c30d8a1f2c3e686bb0eb210dc0038b89087631f25c4c6670dd6088c5d58b88980f1994809867103ee31145c6c84108a51bc622c811d022e019c33286630cce05bc5c6829501121b143e687590de2404c5e98c07189a0c245e88a67193b19fc66d4c4d8ce210dc653912c980f047408b8b8d08b2019c0b7829501121bc46038401013e0e741fd4bd38d8a1f3437b86d702de019c4ed86fb170e2f4a603c6c30f961d8422c847c97a71b143e6875908b2045c033843713b51bc608b86650cc6199c66a8c6b19ae19fc53383090de12e360b78459014a0264033866708e611dc6678c6b04de022436186c50f961f3435d86d70dee1d6421b8007170e32043758223171a2eae11480768de332040fb808318990476033845d081604745d482950de242e466146f1823a2ea414a845d00ce05bc35a4673822e199433386f10df50476205845d00ce04746618c6702e219cc14a90b68ce7117408b806708e632f41d18bab175a15f43394bab8e9a2dfe3e68759086d047622e806702de047414a86b48eab117423d411d82de029404f809908ba019c07c86670eaa0474044826b04de31cc62e84c7044e2f4c0178118823b1d545d5847308ba03e436286c70f9a1eec36b874f193a2e042ed8beb0126027c3098607023a06741c882f08eab11cc0b780a50132102c22e80670cce32ac044826b04de046c62e83a30dd6088c1f88b7f04521d54603872299571b1436387cd0f761b5c3a78c9d07e12eae239816f08ba019c3388bab011209ac1378c5d194f1bac2294bab88e6027c205845d022e03e436286c70f9a1eec36b874f193a0fc45c085db17562fae5f5857d18e6131c5e94beb99d6131c5f54bab823205bc052809900ce199c01780c701aa089c09f8309175532760b7811700ce00441d1813f0612046a64cc08921a6043a644c66318ff0a1c2ec4c7583f631aa60ec1330cc6199c0b29101183a31a6174837298b742c465f4c598cca315e0398444989f11d46684c4980ae09dc0534c3197261bac6424c2188e22ea45184bcb882611ea5d4c66322f9064e88e8192974b198c14285d8827305bc0338138972f176c0ff8ce2971f11d423c8cd694b711e4672411791ae045a51ac0f921d52366139806702de022436387bb0e9e03e433286631906317446c9083190123662bf8bad19091bee6458071068231dc0fb86fa8ddf09941378c608ddb198c10ac2810bb1078e332866301f211e42a14139819e0b2c88841178272045c0f182150dd2330c2e5c5cb0dd91ba6377806702de199480988d919da3354235826d01121b0c3e5876108fa338210ac11703c6321c039834118e61ba410a48d98cca404c46c8cd48dd301cc13a86e891b3102c67041e3822e078c377c0b719c11bae13a8ba883c704e408b8cdb03c6330c37586ed98e62e942f046eb822e172e10a80f90cc6199c13c8bcb06dd078e09c811719da119c033816f04e6022436287cd0dae1bdc3ac81e30bfe2e3c64341e38272045c676846700ce05bc13980890d8a1f3437b8c7303c6321c2d78309034e085a0f1c11718e604e4676846700ce05bc139808903c608560fd8c9a83c701c436187cb0d76045c033866704ea2ea41118b9704521c8a08bc139022e078c2e582150dd602cc05b8cbf0dde1782375c1390bc204e465a806702e2078c08b85cb042a2e6413680890d861f2c3b0827714b632fc365d0c519551ad604485cd8d861f2c3b086ea842b05c403383090b5a085405b8ce50cfe198c333805d122108561358cb501121b243d5873100ae173433f821506911a6604486c30f961d8451a45cb83c6045c09c86b50b961a6405a80b7197e09e464a46998272045c0f186b50b9601cc33280a5088a0ea41ce825f196a05c403380890d8e1eec3a7869904f2178234cc1391732236463386ed1971172e0398665014a11141d4839d04be404c65a817100ce198c33383090b96022405b910919ca19fc53c857f18dd172e12f81710cc6199c36487ab0e62172c33f834914f21a640f38c6e8b971b243d587310d8e1eec3a78cb518ee335c66685cb080e14bc1f846b58d6a1b2c05980b5016e32fc64a86efa162309a365c1390bc204e465a806702e2078c35a8b9904da022436387bb0dde1b0c3e587610cca045c80986cb14b7199480980f90cc6199c3758cbb06de0e1465246cb99a209b407c86630cce))) (q (ReplayFast.packedGroup 6 0x3e433286630b9a102c08e80670236442c04486c30d8a1f2c3e686b10dae0b3c0028309083307ec6334005823a045c03386650cce28e409f80030bca01842d2800514c90b3e033811d2216022436287cd0dae082408b80f90cca199c342884d027e031c06786e88237046c1a3814b8cc608540a5411b823a323c63c82cf02350d1e08e85e1068e029407c86630cce11e420c86a918d2434220cc47308f20d1c2ff80a50816047408b80f90cca198c333841906de0dcc1ba82c505b60ba4298843d04c214fc589820d149d10f6205811d00ce022436387bb0e9e1b4452e853f196210f4605453f9936131c5eb453187d2321c6418bd5074642bc26386d521460fc220cc40b023a019c20c8473068e17fc08e811700ce31f463c8c8304ca14fa1a3c11d0bc2047423c834702e22fba1a3c479023a2fbc08e8347041214c486f826918c114c61a380f90cc60294333853106de0dd4239840b023a019c04486c70f761d3c2e5843d0e2231b221ec06701121b143e68759022e0e8c21e88e5041628d22e5c0a519260e8c1f88c8d098e450c5eb43478cce02942988099023a019c1a38227035619cc2e58263227d172e052811d0b951ba608c8bd68ce7029404c866701f2198c1b78375068e088c11488e5014a172e4e48c608a6311cc08e8531185e046e08e811700ce1bbc08d853f81120e8c2e54531881604740338419a21642da1a3cc79029707ec62e411d81f2047413b814b08b210641a38cb50cca198c29f8ce08833116422e846108b62e944ed414b823a09dc07c8531029605bc62d8c1c829714c408e82770bfe019c07c86630cce19cc0a590b106e60b141748731068e10643748c848e63019c64286cd0dd309b404486c70f761b446138a2b17c9052e3398531023a09dc2ff811702960d1c65f8731190a1ba4672414b989e1b2c64286cd197e052c374c6650cc6199c184867f14cd1b3667286cb88ee3342339c531023a1b2c298811d04ee17fc0338673068e2e6c0448cbf0dd2047413b85310ce60d1c3c346738a6204742ff80670d9a22bc5cd8089197e1b143e687590a6222bc08e85ff022e019c46b867308e2296c54b8cd8915f11e467046cd8a6204742ff81170d9a32fc2988787822e199433186670f0e0c24533867f19c91e1e29885c902391b36033847319b232fc64283a304d602242e5cb7f0d8914c608e827701f2199433185cb0a6205bc60e90b10b9b150c35445318a62236408e80f90cc609dc333836f0b96045c3328a350d9a0a74457820b103d14c62e5811d01f217342988ba50e62330c87a8cba8e6317fc08b80f90cca198c2a1814b8cca199c66a8c8719da404c184814b19b514c603385cb023a09dc2e68c1501121b143e687590bfe045c33287310a6222d2374c6c50f9a1d6408e85ff01f2199433185430ce7045c0338ced190e1ba454b8cda8a631b243d58787022e14c433948b380da01cc2294731823a09dc1a385cb823a09dc2ff80f90cc6199c398833521620dcc8628c1d058a0ba42e588ab0832019c63d826d01121b1c3dd86d117b645340938c1a915711dc65245cb8e62047407c866304ee199c1b982e9066a42c460e90c50bfe19944598419115614e42e54a9787462f4252ec3f100220e8c0898be291b304748628c2c9157102c08b8067115609b404486c70f761d3c86a86650cc62362459c731023a431423c8cb10e62047407c866304ee199c1b982e921620cd460e85ff022e019c33288ab1166022451a820d166d28d6332866714b922ce2398731023a03e433182770cce0dcc17483352162307436387bb0da222cc6118be3024e033c4e3c4c7021d22ce36287cd0eb2045c03389c6915719945ea84c716191cc639888ab02de1aa423a8cba91571cc408e85ff11562e6c08b80670cca022436287cd0eb222cc45acc7d197630d45cc48b3823a17fc4558b9b00ce022436487ab0f0e1cc408b86650cc6199c5e9853111660c245318a9714cd22ce643847519011cc608e80f90e6205bc0b688b317b91cc608e85ff11562e6c08b8067011222d436287cd0eb21cc46618471197a271e1d184368e6304742ff88ab1736019c04486c90f561cc436287cd0dee1b5c45a809304ee015c08b88d7061204fc00782110452304246bc5ff11ae321a45ac40b1156047408b806701f2022436387bb0e9e22d45cc89c7116722cc65049c78cca198c5ee84c711b32c4c1fa85c5162d22d60338093023a09dc02b8c13153e0472459c05705c2452c017811e915704742ff811700ce11e423984770d52173465d8c81199e09ac37dc0890d8a1f3436b86f70eb22e1a354c16f02e2330a2e6c11d0bfe045c03385cd01121994331866714ba2cec59b820d067e31f2112c0f90cc609e4333836f070a42c460d411d823a199c13c80f90cc60dbc1c28c6501f2198c08e82790cce0dbc1c290b103ee306c1128c40823b047465f811701f2199433186a908b2150c22c86650df632d4676846b08ce2dcc45946fb88b22ea2354c6a9023a28d408b86650cc6199c04c80a508e2296c6278c6f19b215fc5a28a61168e16bc19c88d915360a7411146a9823a31bc08e89c7172e0a5408b86650cc6199c45583e920261bec45a830914c61aa453348b599c2016408b80f90cca198c33f88b5188a029c13a8c84988b030c6188151184d1bee0b780670112) (q (ReplayFast.packedGroup 6 0x199c52d8471180a33640a685af005e089c64242258422020c002866319ca30146378ce10afe425c33f8be5098e2caa041c0a5013e0264108800501f21994333833f044a04741fc85ff179a14fc04143f9800a0cfc112811d04220a541fc4225814a0264002812101f22e3c87a8471044a16bc66743f9816e1164052809901f219943338083212e053401780c701ae089c0f18433202644b46358be1177201a416581230e19078e22c80050242078c03480890d8e1eec36883f90b5e31b45f1843d17750fe65f68bc9087a31da0f1c459014a02640f18c5d17aa01ac165808921a64492041c0b708b2029404c8005024219943338c01181a404c8a08c0301061bac111806b17e22ddc1148089007643cc03b433f814a027c04c821101f21994333833f029a00bc0f683478cce029404c866501f20534017822701ae031c84b80050242184c30382f907f211c41a3817317da2f8c2d78bd4868f2f3405b8459000a048421a841900d2022436387bb0da20d1c2bf8bed179210f61659122886b02dc22c80a50132198c0698cdd18da078c5f18bbb034e01a421a43f9a12e184c30382f90cce029404c866501f20534017822701ae031c05b8459000a04741fc8005023a2f343318ced190e31cc5f48bc700d215fc0d384358596048c3508a1e87f32f3405b83f9083201a435a4419991615fc62e43f9979a02dc1fc80690d310fe63318c8b18ba2f5433f82cb143d0cfe20580b708b200140908c0d04e60cfc2ff90cf228211c420c433f800a30340908bf307f24504238833e87f30014414433f800a30345f9857f04e602dc22c8663023a302433f88d30d31084600280f9087a2ea410882cf000a03e433286630cce026422c847308f2047421a83f9180a22bc66c9097029a01ac5f280c7098e2c5c527833f0a6110d60028479023a11dc22c809f01320b3c13d80f90cca199c1128c0100d209ac84b814d01122f8406380d70d8e2ee43dd81230da2043421a82cb18d50fe60028479023a11cc22c809904220b3c13d80f90cca198c33383f903c6300c66d806904d6425c0a68be3018e131c58b8a4f0a630cf488843f987f2027c04c827b01f2199433385310a7f44540a6453187f217fc0028479023a11641678bf504d6045a1fcc00508f20474239845901320b3c13d80f90cca199c2988c6d03c6300c66d826f00d20fe2298c00508f2047422c809904f603e433286670a62425c0a6802f044e14fc135826f18b914fe1d1806b08160b3c06980890d8e1eec2ed874f17d60fc2298c00508f2047422c82cf17e609bc069857d0e95084600280f9042210f684c8bfc84230b3c1088ba88833047485b42cf800a03e405b9099180908460028479023a11dc2398459013e0264108826b00d203e4332866701121b1c3dd86d1059e10d420c8c05115e425c0a68be5018e035c2638c2b177d10d600280f90cca199c6009097029a2f8401780c701ae2ee4091810d058a452a20cc00501f2199433381171806336c84b814d17c6031c06b84c718562eea167c21100d209ac0028479023a116404486c50f9a1a6c23b8473013210d420c8c6f059e336221ac069000a048407c86650cce30046358ccf029a069c21a80c701ae005401c8bb88833001423c811d08e6116404c80f90cca199c08b8c0319b631b41fcd097029a2f8c06382cb16d5084600280f9042217fc84c8bf4868342f4358414b800a03e4332866717fa31f4037814a84232ea41a0827b000a0264239847908ee084411281e3023a09bc1674341815602dc61842cf80d6116400280890d8e1eec3a78117180a22bc603909707ee2f92112c00501f219943338c0102963202108c00501f219943338bf3029631720f1c00501f219943338c031906052e874814c823b05cc0bb8be9212e302208bc06b0d69034e03586a51759001600280b5016e3254069800501660892069c005016e02ac05a8c95197e30c41848005022e1994333805d120d001616780d3000a03e4332811d19a2404c66c846521f104760698459174a0014231846919b23084670411b99a2404c66c40d3823a17840a580d3000a03e43318667050e0dcc08d826103c60b140338c6f05d22e945f286cb115e033c0b68b6a83c707ec069411b81a6001464280710682046a0a5c2cf000a078c03380d3023a052c2ff89d101121b143e686f70dae172465f8005022e019c33286670612213c09f800f01960844114822d04562efc5c98c53174a013c049807e868f445c63b42cf823a17820f1c16f197d052e0698005023707ec63740d3800a047464a4005800a1174230845b07f2078c4ed40d18cca4392002c11d0bc2001407c86630cce0344143837301a62e9416d88aa81a7047406982cf1911034e648847719110346002811d022e019c08d80d10bfe2e944e8847908e611dc3548ccf19761bec64040d1800a046c07c86650cc60b3c2e6800502361064002811b0b86047408b80670cca1964331866704ca022436287cd0dae17942c4814b0612298c533813f01a60344530854b0c5a1604505879c8297001408d814b059f11dc63a411b8b86047408b80670cca19643318667191e32440b7901308ee1bb46498ba518f21a143778a6314ce02242d88a610d8a179431687cd0b12160436b879d027e1f4c06980d10f69001608e85e1068e198c63f8347174a) (ReplayFast.packedGroup 6 0x1ae4352847e9157061c13c838505ba0da208ec05502392136061884c909f062c1b4484d87121dca414c2510cf51f7e1b882b120191f560c587d48fb70e7c1f847d9875a0f9a173c2ed05ce186a3ebc47504211f561438fec8fa711d41fe47d1874e1f3623a90008f970aa418547c38a5612d23ddc03303ad1ee615e906d0e720de23dbc42320011a467ff86908f6b094c33d47b3a21a1f3a3d8c61d0cf51ebe37285fa8f271e4c1b447ad874e08423d5c02503a11ea6295867a8f4706bc0ec47a188ee1e7e1d390008f2b1a4c3874793850e15d23c6c6e70cdd1e2e346828706e11e260c391188f0f15b40e94783874e0f9a1d6c3ad0756186a3bdc1710dd51dce0be81948ed30af43afc2d10eb31c6c387475781aa0462329c42507f90bde093865285df0bbc30682f681070194041474f8cb6421a3a5c62b228d034e23180d28e9301a489e4745816e2f2a3a0c45f08fd11960358a96827309bc09c43f788ca0fda39fc65b21f51cd632d8fd68e67013c80747318cce4062396cfcb154d1c8e0b38c168e3311745c0471180ca1c8a385c661226d1c1e32d90588e07199c80b45bb8cba16ea2dbc65d0b6d16e632e85b88b6b19742da45b38cba16ca282c65f0a0913fe32f84fe80ef019403b421380d2084a09fc067027d10e60358438886f01ac21b421780d2085a340c65b0d010c2e330830a8a07197c28145018cbe1402187c661061d0c36330830c8d07196c34146878cb61a1a37dc7c30f6d1bde3e1879e8ddf1f0c3c946998fa61a62376c7d30e051b863e986e08d1f1eec34746eb8f962752339c7cb0ce51ba63e587568dcf1d0439f46e58e821cb236bc7410e311b563a0870a8da71d0437346d18f1a1e0a366c78d0ee51b2e3c686e48d931ec43d446c78f621e82362c7b10f291a4e3ef86928d871f7c3d146b58e6a1eba354c7350f151a9639a87688d471cd43a446a18f121eb234fc7ab0ef51a163e686848d3b1f343a2466f8fb619ba34dc7d90cdd1a663e8866e8d2f1f5c33746958faa19ba2fdc7b90bf51a4e3d985fa802b1a8c00a46918d3e0052347c69d00291a1634d80148ce71a5c00a4659861205bc13583428cab09fc1a782268ca7033c861465180ae452a2ffc0712055173603890268b97013c80a45718c3e15c20f9c05703e507be02b81ee83e3015c0f8422780e2089a10fc071043d08860388220844701c411145c98cc61a522d8c6630d210c9633383248aeb198c34745738cc61a4a29fc61d0ca112d631084b48a2f199428b45198cca146228dc6650a3514563328514823f015408f407f80da01fa08cc055023114c630f85748a3b187c2b944bb8c4212ea25bc621096d12ce31084b28973188425c44fd8c3a194a27bc61d0ca90cae333832a864f199c19343238cce0c8a222c06f1fa1051e0378146828b01bc0a2443d8cca14721fdc05907f50ff602c83fc886b0ebc7fc441980ae3f321ffc055214d0fa638a83478f621c1a19fc33104a90b3e0bd9118852b0a540a8814f1a0d0a5669881531b3d089602480f6842301641ff41ed82fe15020f5d0030a81078e3c48732829b19e41c9414b8e6a1d7a0a4c1c71fb504861428958823b05ec053411ba25e085a08bc0711fb903e627e84f71fbd0346050914481131b240444083970601da002c0f92132020c06880f90cc6199c141837305b600145fd40d1867e046c041800501f2184c30386630cce09e41b78373070a45ac17a4083800a020c19f8bfc8107020c08b80d10bc211cc5d240d18106199408b90130866047463a80d0823b020c08b811d0cca01cc07c86130c0e198c333811b212e053417c8031088a0d1c2388be518de339467082cb0cfe131c501411d800a03e42398c59006242140a44117822e020c2f04117822e2e94041833f023700140a441178106001407c86650cce026404f80a508b211e423b82cf023a046c84b814d005e031c06b82270242045c6488ccf17c22ee4035812301121b1c3dd86d103f604340f58c6a822f020c33380a50132199407c811b029a00bc04f81ed022d048688589d118f1045e0418a3112aa116404186ef000a11e408e82cf022d046e0028479023a0b3c23b845917ee300c6028c0104ca045a041c005024203e433286670422020c5fe916f173201bc0a6914f0062035c5da8123023601a413685af197a404c2228cbb08b211c41678cbf1986102c0ba90948237020c0a5827518f9020e10880f90ce2199404181e30bfe426408d8073088a1b4c62441e38106001407c86650cce078c1128073202611146008031029908960f18211010603e484c800501f2300408d80591755078e04180f90cca198c2a18211052a020c00280f90cca198c08e81e3086601cc2228031073a0ea48428bff181a302487e840708d619fc1f988d30e9e1eec36382cf0111078e07c81e32132089219fc0f92131078e1088005023a0a5407c9099016e0fa45148005181a2fcc601857f01a5046e0028bde8107084400281210cca020c19f811d03c617fc5e684190d9a32142d7811a8833027c2ff8225212e1994333809901f2053401780c7067e11648a582c5059e33845f28c85098e0fe60349110844b001460241e3800a020c19f811d014a026410880f90cca199c14a8225180a425c0a6802f018e035c1139107059e078a19fc0a50132001409080f90cca))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3a609c32d1825349e07680f5125d347e02b89590056029a3bec7bf0f2215720aec77d02b9345e333832d0cf533be313864099db13943564ceb878232be2a4855c8bd717ac2f68cae99d318f41aa857299cb05f46154ce38c4a19021eec78f0d8616ca1e6c3cd07ba00d2670c5c1038a0a3c11f4cdd86760dea66dcf69080e3dd266cc1e71e21335e01b808290a72f9c169c2d310a533562b6845081df03bc65a4cd18466354a667c1c50ac933361d18c3c9997042c7174c9b805607ca41dc5a509f9207e04c809500e601bc30586390a8210f23d9c5a509d10b4e41d88b305a6147c29488a70276231415785bf0f65207629d85c890330f5c81143878b860cd42d842d3993620641c382d29037365c3f5cd7f02a233fa1c3c819070e326c41a881f00de1fac09d8df902162072169c7eb055e00a400c807100de206c07e80f1057e1c3c38d82d31039332615f86d70f921912663c5c30b613316036801900e200ac661c1d704b532fe036807104b132f62af8cbb8d8a1c525f3c33117cd32e615380ed057d32de15382be99631a848b84ca5a062456a648cd8f02a233da5f2c1c91fb522765f2866e90fb187c33d484b8f7e41b48ad47b384161eca413c5490abd20160388c91100a05440a98d92900b3244036807119f6053c69347f1890a12721c3c097005607cc64d8827070e201407687f0900b20d4014801901ee022c04a80ed0fe6201409d887d1096065c64a487d80de37dc0f3881290970b2c0fb870a85a70abc1694387904e20d4014801901ee025c01581f3193620ec1c38cb70fe520d6039806f0a4e32921c3c83b0052006407b8097005607cc64d806d00de0e1c425810b1ad232e40fd83911ad90e1e41d8029003203dc64d806d00e201bc1c3810b1139209e44b887d104e1fc441882a9057e1c5c3668525196a20d21c3ccbb19720e1c6b8489781da03d43ff487d912e00a400c80f7193601c403787ff10920abc15f870f0e3621f4169c637021632ec169489790a600a400c80f7012e00ac0f98c9b1962225a65ccd6519e205446b34897996e0abc038806f057e1c3c65c8cbb02160b2c44b813b1af532ee6b583091ac932e6157871b221a0c3409d88970c6e412a65bc2af00de201415f813b0e1e35946bd910d05960c32658c07300de14a428c851b0a5a12044058cb1113932d624184d3093932c629286370216134c07784cb20721272657c49d19570afc653c6d70ee93296245851a9943006401581d0993b01b4038825a99370254014811e992b01b40378e431af6055468a47b38cc21ecc1874c938d921ca2648c06d00e201bc68b8e4502aa35f2647c25b191b006401581d68d4f1a9c3214be780da01c45f34c8b8cc21a62640cc811b32054c69546a78d4e1f22644c03700c2457c38846ab8d561272643c155029e347a5edcbdb0d29321633c839a990734ec0a88e549903053c0a88d0098fb054c69a4c7b84fa06c44ac4237a0da1a6411b82c298f3196c2df85c5211131de886830a98eb06dc0dc861a98e706a44ac47b7874e1eda637c57f07e931b60678c9898d708147884c69816a02dc7664c6783060c7c0a24c618c5a1a0a62ec0c302fa029a62dc0c302fe029a62ccf6308263de2629c47707f9313e0d5821e989b1ce439d906d0f823e323eec7dd0f7931167ec86428ac715242b14c419856029c037900c86830d041f84c359a1604ac678477f8efe140200ac14b002930c617e84f6985f013c07e4c2d84f20a8a2e8c5af0ba130ae038827f014d309e14181f2984703240678cf2984315b40eb429b85360cc460ec07b04b1306e0c080dd023d04460b390d90221305e0c1831f04fe0da260ad0310e75304e1a582b1064530462a3855e820312f424e40fb8202006c07d47858f0a1b4c5e54c0d8c2a408a605c48b0d59302613f8370980f122c2594c058b3e14fa601c6ef0f4d300629f86090ae12ffe293848b09692ff62de8ba88a0b14bc2824bfb891612e25fbc5a120452fd624583df097116de2df87cf0d8616da5f9c6970d9216e2380c6c30e012fc61ef851c97df1c9c5f6d03122d12fae2fc82be97d3134483b4be58da6057a5f1c6cb0d352f861ed902297bf154c01a4bdd8b8617725edc76f09392f5e312864497ab154c2a8803497a7122c28a4b89852e2e225e8c32f0cf52e4e2908b92979b175c0534815902a0dea5e5c0f502bd2f26189867a978f1b2434b4bbfa21e19025ddc29d0bc12ee6154830e976b139481d4bab835608825d4c06b00d22e5a5d2c1c504792e6e3e087a69733443c32247818f021f043224b978a9216e25c9c4850a052e3e03680bf014d2e1e00d81d0970719e42274b818a52146a5bfc3a7084240021a4c30906912dde132837722e2078c1a14b73807a101c1f98341868201825b5cb6b1e9210547a14b6b880e10347a34b47830203740a24b2b8a22111258bc61b035e00d42a881d8962705cc165810c953f05e40a24a9b8162010c03b4a97828a26ec072851494cf061c08c4a5d8062084252dc5550c35293e0618194946b18f42ba4a3187660ec430d411b80d209ac184811a94571ebc1854a29871e19ea501c5d50ae9276e13c80c307120a8a4eac0492021274606183890335272622f86ea92ab030486548e580aa061c05348d9805e03da46bc38b0cf5234e1629118916b106c457c06108ff) (ReplayFast.packedGroup 6 0x3a3c2058e8c9c5f1efc8368cb69c5338a420d841d1f6138a67d3841f1f5536166c28d9d02a234123a8c75121da3ffc8778009021d389e2a485bd0abd389633d838b060938662038fa09c0f41b41614dfd9c4e049c7454d2f880e3d8268ecd1d1c96054c6974d1d82aa053c68e4df9889a20a2667c6250d0131b612882a293831a342ee495792ae10da450c3a3086d21d60b68c6c90d71efc41ed06d057920060e3915a8fdb4584323410790021fb4083883d0816193c02c80571e0e167c7e68fd090c31c4c8b4483da10a041e04d8107011a201c0ce87ed00ae20ac41e8127024621ac27288611ff212bc43a82c320da1ce41be8289040a37e2435c83d100e048c093809b020e02340ce8023002e03f47fc483d9056026c083808d100e06743f6805700aa20f470281ff1bf920f602b80550046005c438812d09ca03f4419cd7703fe35a2415c05f100d1fde31c84fc820f041c40347e9807a01841e3869d0d651ece2e08cce87370cc414e839a820f1fb4083864f10021ecc3f4840b0826016402a8e291eba048c2578dda8fd31fb43d984e510e11ece08387b30fd9079620584131eb9041e3f6880100ae01540118017101a1fdc272882b01fa07943f48205020e386a3f4c05700aa1fa46b48e0f025a0e446fe47e980ae049c0918ff9072236fa0f2c80d0fda1fdc27288011056008c00b80fd00aa07fc0fd81071c4a35dc1c8812d1c09041e011801701fa01640f28107024637ba0f2c0570246372a083c45d1066042c08481070fd220f40f281e107de02dc02d8c3c905713f470c9027205622f42be8f84901b18ec17d84fc8fef017c41580551dfa015c7ec8e111c3608141018e0f1382381a3f6c05900aa38bc825905920be1fb4217853f0fee20ac70c886b021638f23f6d04b0fda1fdc2cf88a08fdb416482f8e2f0b4622843f6880c914341647178057002e009483b81d7210622848408eb8a10707dc0fd908307223b3a82cd0871c5e0bf482c5087a09638bc31d853f210e16943fb5087813602340ce8017004a22840fb8fcb210542162d28870a09738bc40090851c3214fc02c8057002e0094205904b1e41421602c840b1f5d412e2cf81f703ae3b9a3dcc2a70f713a062608e0696e70e7c5b94e2f80b2412c2d2842e980b3acc1008efa913f1e5415e487799760af2400ce2f10ee20047408e19002e009444f81f70a7e3f2c776489f980a2032400ce2f1c3221dc6028801013602340ce8e2f10ee005c01281d7113e3a040fb908380aa38340938e76a0fb07ec0978daa9d03386481d904a913f005c01281d71142227c0e388b69143015c02a8e17024e3a02400ce2f1c32228443b805700aa005c01282fb0a7e41f44008e170b3e075c4068eb9024e3a04840c39104023bfa406c057002e00940eb880d038e3ae244fc05700aa4202400c05900ae015400b80252096168c0eb8801113e20340e38e0709823aca44fc017004a075c02b8055106e22dc08581c71c0d200600b802503ae015c02a8801113e071c840c12b1c0d41f645082fb1021412e403889909ae21c270cc09f0136386271cc0f717fd38be43b8fbd00aa38bc71c4811906e079c45e47ed90221fb2717c059113213047d448a190ee412c02a805900ae3dfc7b88e2f1e1e1034260886b207618ec419c8a103ce20ca825c09f0136412a83bc09f0136015482c812b209638ba82cc09f01363dfc825c4f71c3318e42a04877813e026c43b85411c313aae7558127025a35ba755cd97024637fa089c1e9214a044a71fc6652099386640390590c9e412c02b80551d5638fc70c5059900e01548258e939c5e049c7494eab824e3aaa71fc05503fe38fa825c09b011a065a81cce2f02463782815c05700aa008c00b8e19024603f46e4502780b23dc2810c63b09f93f5e333832f0a3e19ea79dc3791e4f1b9c3f34eb7a0da0afa6b9c127025a35ca43bcf3b0c9e3adc81082fb10ee409a77ec10b10d538560cb839690ef015c02a805f105621dc0f38f271c2a08140938efd07223f5a813c0570fee1fb48138f271023079c4085021a042218c0c88806a04f016402b840f03fe3c7a810c09b011a06747eb4eb79e76193c2728eb69d57015c741ce8303fe3aaa80cc2410545405e1a7900f865a0e5a7fcc0571b4a07fc6c84dd79bae07fc6df4fed994e45a27f2c05700aa0d7c15882f89d6f026c0468023002e3adc17d819d01fa3f5c43f8055100e03c40938d729faf015c73f81ff1d493ade75b85e51383005c01289c105f93ade02b8fd7040607fc75b4fd780ae3c9c0fb8ef09e7718e427e85a50c7213f42cf809b011a01647b68f3b033a3f5c40887f707da200279dc0571e16005c01281fb03ee3cec76b829d03a93f760fd81f71d893f660f388769faf015471581271d1d21d60de81c70a6221d27e8c05903ee3b527e6c017004a075a7e5c59f03ad30e635b8751081630e41f841bb8c2a18640dd4f69844e08847a3c2b11e870cbc1924ecd83020462202c39f080a0fc2743c01f004e00b40198f91096d391623b90009bf33a1c0fd8e849b3f028c049819c9b33024c048868d0bb1364e31e85b09aff1444840475d8872173c350875c9afb13ec09f4d71817e01fa6b5c3b70c35359600e80f69aa709a40f44d3b84261bfc35a85ce996332c42e74d3587ca013c28e4d318d2e1b242d94d2b8d86)) (q (ReplayFast.packedGroup 6 0x1ebe10485730aea0cd42e18af314921f2c39486c90b76152c578477187da1602393c59f0ae1091e2dc85290a2e180c393824714ad1dae2a585c50b75126e0d5851c848f452c29485170c2a182c30184810cca10cc104867b0ae615d412383350b861ebc28e857107760f5c2c4859f14a6126c26884cf1595126e24d87710ed61b34364910d0f8e16ec3e585e90a96190453b4a5394a603d424f4a538ee21dac364910d0b761f2c2a58a548f5f43fc529865d14d21ebc5a64a5394a62c8c3e5854b19251ebe15487cb0a9618cc3d74b258b4a1792393c5b9229614a4393851694db03d48a347278e4e180c52bc5290cca44ba04ec09d00691c9e30a860b0c0612043934a2b81ea2fa2393c5290cca082433d8573048e0cd4393851d0ae2167c1dd8b1d01ea2fa424f8a7b0ed60aa463b47278e4e29b45aa8a2b169d1c9e5928a5701ea1984154830b0e4e1b94818876f0cde0b048a6c55b093d28ae33082a90c66151c515514b8a52145c301866517a1451e5978b6d17d318a45f4514587b2115a717ce2f1f9d41c615380f520e23f3a8a1c3e3227b073c28e51378b420f5c2164de59bb2379433f8de0a22b1f045b25107a0620afa5dec08d00f62ef2633c6fb0f4d2ece0bc80a6974f06f41614b478d321efc5b2474b8cba43fc34a8bf315de40c42fb8ba68b73441c0998529088219940398bb3168e444c88a8c67221616e430f867b0662090c1238cd70e9643ca5d3c0f5057d1d2e10484330b9215cc31c85c30c1218f428e857107760f5c2c4913d05fe1d2c5dc87270e521dbc36485bb0a962bc458d901f158d1d2e75589088b7301cc220911318ce14a433284330e96115c1dd91152216445c104822921e6090c33d8ba7024a349c2de85490b721e9c3778bc5838e158a3a5d1150866082409980730882444c63391370a5219942b985fd0c7a2f1433d82430e954506562913f8b222d323a5c5e50b1244f487f8a6916a228343a58aa0a27b29b45ad8aa50e96284289bc0730882444c633910f0cca14a430e912f8cf6090c89751319d56247c26789349bd72d3c5648b1d01ea0f042678deaa25f11048794bb38a5219941048433065e19ec30f8bb3225b2bbc87f8af29767087418f8143065e441c2948441088601cc1148457225a44245d98034974f2e9c5b7512d8c3e04cc00b8057113a442c07a8ba697e719745f9512986721c2a671c65b0d321efc671512581ea0b0a891c4a12243329c1614869905621a288ec2810bbd2f1614e8bc4a22f06c413e8226840f079c1034bc586622f1288ac01d0036089c0508144a22702440478227005e0512887c6390ae5442e06b80fe8e970cdc3a54cd782f2066a5e2c25d0356075a5dec03508ae2ece029829f04b92e9e5e28bbd17662e9c22f80b102ee09bc66b51078a52110403d91069927324c2dd510984360504053489d916e230443f85bd0cba2272883c24b048a19940398c6721f343e433d4c6784fe319c0c18023014d43fe32e85bd21fd44065f5849ca1ff15245f9489d81ea227287ec65b0c4a2e6287dd10f0c8d43e62fe90f58ae643ce10a85e0a1830a042f0475d88ce1d7208dc16f02351d2e330874aa17f02dc85f477d8b161df261cc0b7187133662c98cd8869309ac1a440d3816e034a825c61721810106020904a9afb05c46be4ceb8b7a33aa637c46b18dd317613c8c5c8a0b1224282474984d61d223a0c0bb0e8111962318464a1e309b489450938366424a0eac05303a910de22d8436a1d3061484b45638b7a158a766c0dd1d991c1e19d87068f17062c3c5471181561c42381c32d0e0535fe0c28d7e9753061459548b9a1d20194034882311722ea446150eb875212e2874c823039222e2873c5170c324032872c06700d22ee2871c4790502029a765c1f703f63b2a870c57f117d437e23a8b7ea06740cc15f50db8c1a0c8a86cc7c10c852ea611e87011751435615882f0a1a70d546c950d1866a364a867c58f038a170460850c584ee07c2861c02f0036075a860c32506560cbc2ff4c6d818231b22d6c1f1050a16b2849c2d903dd393e0d481ee9be7186417a4d53a1260182690c1a71aa531f66908c7d1c9d25064a98d27128214bc6f94f8588163e9a398d00d04821cc2714cf851c5135fe0728d7ea17f106c23d41d5848215b40d581d4a0eb122c28b4ec98a4641d24cec625133a1a0221bc3a1086d0dce1b98371065a40322e6c1b10b99301660281fb1d9128d61b78a3506d142ee026807ea173019c067816d187942d626984d915e942ce1cf845d00862a6c04186bf021243b41f85005a00a06523bec6270a8e1df432150b190fe134444c4fdf854e3f7a857c0050cf542a629584b8a14f0e142f24fd58d023f543225099a0d6191a84bc513028d42560b380b9193142460e8851ca103174c1c29080a113125430d4d2182aa053c69050878c16186417c49c782ea271a842c1e51ed93e9e7d38413082e3eaa7d3cf93083a3e5a7cacf95083610547c94f959f2a104c7d350838a52114a764c1f71d911eae00b87aaa10319f41b85077a046416630a84b8a09708cc03b502b8f8a191a813c6d705853f966ed840b1bb93f6683886429fa3102c7bc4fcd88363db27c2c40d0816103c7df45658b8207241618cbb0ac91f763ee8b649dfb18e429f4e8ba20632da725c63d1fc91fc629087f09c7b) (q (ReplayFast.packedGroup 6 0x28d43e382090866298c5208a4b161204ec5dc872b0da24362520c7c7146a298c1048a4114e92a7619c8b65207a1f2a53ac43301ea2cfc242865f14fa29ec5398a9d0f7e2d942c58a74953b41b43b68699229a4492520c20908662a7424280f514822cfe09d8b9320862ee2520ca4114e52a7685785dc948316242d28a751482071c2a383c10ac2127c366879694c708245318ae9167e2d2c07a8a9d169245942c58b44953b0aa415f870f221a1f2c19a8339067a2a745038331053a0bec1c94a35a15e172413f82270066315c0518bbb146942be239828121f11f1e3e390af014a09d487950af8c3e089c01981b90356315c28e8473088e178412190aea25b315c1db83a920451f1e3e3822704fe0a042e447c78cc6187c01981b90356315c28e8473088e1f1a88ec2752239445613a90c0a1f3089c0198c56a1b3141456f47e3a22a1f8a829c4db159141462688b1ca03f0a9c3ca8cb69f970cec65b8fc5a0a61a0a7dac18101ba051a78ac6451bd71efc836876d220137962fc849c9b5f329c24e4d818bee0b0424f81bd0776147266dc86b0c8d1c4e3898cb695bb196c5a34a778f7e190a536d0d90f4d28ae29783ed1f6926763d387eba0620b0a3a5c5c519b51cb638782bc831b091c10484330caa0634051843f08e629dc33a84470bc2177414482410b1229b456e874b0a3a16842a2861709ce1fac396894114562bd45718ab115e22b6c2e2852f09aa2672515cc770c4a2d943df87bd0f921db43d287770dce1dac2dd837916362b1c33f8483099e132480f84031f7925065158af68e5b1cb45538aa915322a544a08aa28fd7239419a8f43028e035c182812515e637943f5474b9b021d2c87f8aef21fe2ccc5a98b51090a03d45b287bf0f9241b438f87a50dce0afc27f83790bee19fc2dd4d8195e62d6c5a78b5d16ca03d4672c1c71997381c3df49418a5e250256ec2890412280c2e486090c460cd428e8add21fe2bbc5a8905116312b7655283790e761f043218b5a94db028c239821d0436404c10484330b4a167c2aa8c7b19b2339466590ff15de082487f8a6d0c92193c6c090d516322ccc5a68b53141a14bc56e4a6d958a2c645998b4d14da2d4a672caf309d233926c0c66706360dc430d82f501c21252672cdeb169e2b2458e80e9038e0f04267912299b318e45014a7788e61784333832f0f6208242198cd910fa43fc53b8aee99b3091422b8667065e21f41dd8af3169e2cdc07a8485038e448424f4c8194aa280a63bcacb16722c7c5ab8a6d899e14bc2e28fc494572cec5af8a2b164125062e2899c91cb2bcc3f58b3716b62c7429787dc8fd72d2c2428a6c831b091c32a8667041201cc2198c57004e00c400f83b5076e0ea407f8941031a0a241228241171214747e5867511ca31dc19a831b06c60d7430d82ff0c4632043a590ff15de283407a87eb1b0132065528b5d06f21cec39b87c11fa61a0c82a85c30bba1624321918098ef315c018801f01fe087410d820908663d0c7b4860d0ae6320417f874b21fe31dc5774c81843a086c7b48dae91cb315c1d483b7048214740138073053e0914018801f01fe0ed410d8667041210cc78a8c8106363394472861b042a17742d2864b0c92336487f8eab128933666f58af29903315c018801f01fe087410d820908663da46d78cd9041210cc0cc8c809b0332dc60a837c9903332c87f8b53141a03d419d8c811b0136be5528af3169e2d7450880f5038e0cec6d74f158c723c527e5cc570752091422b418d9282091c62b83b7076a063430f85e121e63c54306868b1e853c563338f14831b08741238c57003e075c0c64f158c360c6c2b94add86763c52529c66706c6295a0c6c433048e195462b80270062007c07f89410cce0cbc10e8a5304ba112c039821b00f6029c197825d00f601d4104818d031e33947a182a515ba44b2515c48514552b7607a903302c1063610e821b04122b740c6835d03e60bfc7e5912ca1eb02f485b4fcb81ea37446e081f51b592b7610e832f0436199c10481871ed2295c17f912d15ba1d2c87f8c7796a6283407a833b1bb12b765a780f5038e36b2529c7b1089609747e585e49283091c62b803107520edc1da86550cce10cc0998321063e051c0c0817918ee0914120851d1282147410484570cea186c5298add19b343fc5774add94a6082487f8a7796662d4424280f517d22c620a4c5990291294e579862314a629dc10a85dc94ef162459b8a7716b5294e2e4863d218a176c17f8b55142233645ad494198ae00c400f80ff07520edc1da820908661874887861b0c7608542ee85a50c92192c4a08af321fe294c5728aff13e62b7449749419bd644c487f8eab128224da665d0ff154131de1238c570062051c0bc81810642007c07f83a9076e0ed432a821d065e199c63b825d1996187c811859f0c3643cc31e82ff21ea3aac49650f59d5624d44a59051890628aa3a5c74b0b7a2a8281fceab1229332e62b8c93803e075a63bc31f065e199c22590f896472f2c36f904117262cca56ec52f199529de5c9903f0c85295e2b98a558bfa19ea32ac21d065e0a743d78c57006229542f08a570caa085252bc29d1e86183487a4a55863e051c0bc83968f5f11cc2f045b9977241448ad42478a5216e428b86030c16452c12384330f5e295a529d0ff15b91f1e2f082430cf5) (ReplayFast.packedGroup 6 0x170c14485b30e0208fa4bbc73f12ee03d42928b4f135607242e081d305861b5c33780fb174546362e690d4a31740c43b78de59bca0b028a9ccab01dd25de32e873f01ea1494219915312ee462c2de86950d2e40c43648bbd12d303d465b85bd12d229b44b1518b92ee197407a85250866269c2df86950d2e40c43649189996e286c5368a1692ef25dc32e85250b7a1a5481880f5038e0b0a4bbc65d01ea1494294918912ee16fc34a903103860b0a8c4c2b10866269c8c1c65d0a4a16fc33786d30d2a40c407a82c3057e17dc5f98209045e08ac5e58fe102660cd419551538cba03d4292915322df16f434a90310f821dbc2acc2c3057e17e42f6849f0ab2190a8acc65d01ea149450689a7196e16fc7fd515381ea149459f8f14a2a3187468b514389b63f3a898c6390ae9442e0e4863522a5442631a858b22710f762e183dca0a303d429290508a1b0cb4286489d8c4e2272873c2a70579414e8298f149ad70ed46b55027a04e19ba86dc6970d9229b2848c59f0bb925de3338977136a0cb43d84bbd83920b0a435c033003e21aa441c0a50126220a536c54b0b8a16ca4dec6030cf5224e14485e491130cb4158834b0649220e15187ae90d70edc1d49090905b03d478a473f8cce10cc197818d0cda147c3d8873f0f02295c5298bd10c0617f430f85170aea0c7c2e1886b0a4a220c4468893105a22242a4862b0b1629b42d9473f8882110c0c6851f1282199c19787b10cda1cfc87381410a4a0cbc0398af710fe2bcc57a862522de330c5c482b715de09541918549037a21ac4de8fda8e7f42640c6851f0e7e199c19787b115e91cfe84c8073031a147c1978941088608745de866b043a086c104844108862504039843315ee21fc5798625014e00d4884873f0a2e0d74240861513e2450c1538aef0a92319c59e50998a4a06325cbc2a7172d41468288f14a07f162c6774f158bd63c527e4c1bd0a611c4e19d87129b4f06f412a4d8d876e155263bc33506f12e5e0de82bc964f36346d381511a2128ae07a8bf30bea2e5a4a0c4930286145a472c1c718211436333834f14ae15cc28687038c1a1c0a44ec58b0c851f7e38b86d70d9a19bc2f8849e8f030d7c3a7c63d0ae51d2e2418bda8e7f145c30c8f42831b0cbc0c6889d230e1cfc86d844b088e096412d8289037a073c3a5833511ca028c3a7878106c6060c0c38c57201a00c41db82a501fe408c2c4859f0b42176c17f903f0fbe1ee463b89f891cb0634197889d230e1cfc86d84470896096412d81cf0e960cd40e681bd052e0a7c144861f004e404c3338073164e21ac0cd843f0bba00d42c4859f0b4215a415c8329088a442c06e861b1f920dc416f88e5213225045788ae3156228ac56d509989ce03d48988dde9f930cd41af82ff207e1ee45098c779f9242623a5c1bd20260c8c1938b23054a185c15882b922b2442c81181470b12167c2d085db03020bfc3ef8af30e9625023efc4e70fbe25048988cdb18ed436e8c1873e90d701cc239828718391f7e5ad8b5d10d62d923a5cab10e962bc239fc18d113a461c013832f00e61cfc225825904b60a5c86190db22a21f7c051818318ae406c64947df828e1f7a8a8c323064e0adc8a881d6a1b70cbc5918363164e051c501860d20192c8e86d85728f0305e40be83268e9f0ac41ae83228e7f1cfc197818d0e9e060c3c0474f865e1d3c191473f865e063439f8781a01a1d3e3028bd08e7f199c19787b1031a22748c3813322a2051c01882b918ae0c8c64083350e9e2bcc5718aef15ea2bdc56d85bd0a5e1cfa3a7c02f031a10cc3c0865d0e9e462414481d704b601d47f085bd16451d3e54c8a9515422aa4297862f0e9d1e063c0905116b51d3e2de874ea313430c12a5187865e199c14e825504b21ebc22587b518ae181401883290646060c0a3489d8a5222748c1c61f17a145fe415887099872e248b781cd04a922760c68529065e439c099917f198601d444e4cc3802e00946615181838e45da8bfc073031a1104294832f21ce05040a18443171245bc12a81ad164e0c8a8bbc65d0a9216f48bacffd0abd45ce153886a964f2e245938c1ca2df2e2401a807d04b134c632e85490b7a34c260ecb89183a029a3c2c06700ca22b44478785172545560479154a2db45a415f82a7139945ae0c88944a2cf332c32251658a5618845e8c66717a128ae2e28a2aa2c741bc32350eb80e600d407b90eaa2c32b148afc4e1128945760518370a2b305e40cd9155828e024c0188c568f032d6c58e8b3716ba18a43c08504a2a3006c00f914f828e45360518c56a2970cc43d85147897244be06b80f6a1f314ac1ea903d01ae12e286cc665208714ac3108bd090f720ac43d4879905621e281ec52b07aa03dc25c4d81828608742959109006a01ec1f0845697db0cbc10d8667004e280c2b98c5706360d8c1da83b70752186c620867500f6115a5cbc65d0d2a2fcc818876f0a8a36025a5c18306dd2d1607482be813f0a9c1604027804e027a59fc4d116312cf62de8b9694eb04cc5c94a63860a30fa520c63106761a0a3e3c031003e03f204fc09f18ad091e1db8c56831b091c0c687c6946b19742a58627141629da3e3c20908661f1c52090ff15de1f1c51a8a410866082487f8a630866082487f8b3f14d1298e104843315ca297c5a180f5167a1dac5f687a69483)))) (q (q (ReplayFast.packedGroup 6 0x1714380473b8dde1cea4fec549231d270e02983e692d3171431686808b6f14bc58c440587ba16dc84c840510d6315c23990910bba168429280f520a62d6a202d0990b6e10124b1c0330441101607a852516ba258c5a742ab8b82072434a8db51b6636c46dc90310ede117c1e182c10bf20ab4155849d0d0a12f43a6840492c7196c4d581c9111b1704813473f8b4a195a2dbc65d0a4a0f74219818d138616dc39f886b18ae11cc8488b5f233a26b239fc5250866223439f8d310392170c1b691768e7f10cc44685bf0a4a19743e786c30d2a40c407a8b510e7e4622446c9a70866149487f8209182619742de87cf0d861a5481889688b6f03d432e8525086616dc4358c5708e617742c485a1111a258c2df87cf1f921b0c26d8a6d158d258e8d2897e911b03d432e8525135e16fc34a8a2b20621f041048cb71826287c44689ea8b6f03d432e8525086629d44b185bf0d2a40c465b8bbd13fa170c2db8209182628324fec36d13f9258e07a865d0a4a269c2de90ff1a621a5410485c52062304c65b896294eb03d432e8525135e16fc34a87cf2062410465b8bbd14362d0c53a8888938714940c683dd0fbe14940c689c301ea19742928433152216f469886950b8a40c45de89a8952319742198ade93872a44292818d16a614942198d310b860db432e85bd0d2a1bbc8bb8ceb0392261482b89c2956b07248bb4a918a4a063407a83dd08662ad4548847318ae21ac5a9865d0a4a2b7e4d385bf0f9e1b0c5368b4c95230f7429280f5031a2ad43ef8a90956b19748b74a918a4a17742c48b5313fb269c2df8b3f19c527de435859f18ae279623985dc911b136c67747df90d6220c62b473f8562304c1a5863b05f61734178450d8c760bec17843dd80e61cfc221852912820f743c0850d10d2170c3ef8daf162e27944c8888d15222c044fb8ab515be0a9c4fe9183160d27f62c884d50386336a4f2c78113ca262c4fe8af0a307167c8878bdf0bca0cd40de82890f7127f62df84330a9616cc3d3903113eb070c87349ed87da164426a89fc93cb10cc4ae89f513da27942df854b0c660fb42d987a70dee16542c04daf87ba1f7c3c0873f1b5e264457d8b0113ee450e0e490e720a3460c38a4daf8a5221a42e187810cce10cc32e8daf221e1ec4189851709024144153919f0b7e1c0457c854b2285467e32e898d131e16f42a491438c6a467a828c43312ba1c044f94daf88662bf45cd4be982820d8c28b860b0ae52bf62df870115f22fa457e47018b7e15240e485b318061c025f4c54b0b661e9c3e0889d15dd2e6e4c68993131e16f42a4889d173616ca4bdc9f912ba27cc4fa858b0b7e15240e486271fb51f7e1ee852912821cfc03987df162e25ec3c08be901ea14948288a2115aa2cb42678dae93fb468c322497b8a5221a42e1878108662fa44bd85bf01ea149432e866f0d2a1a5c36b876f0d9232dc2d985f50a9612744fe84d114392fa607a85250cce187c33d859f221e3bf418984cd0a2e18542b89023037a0eec891497b81ea14948d38cb70e2e1b5c36687c912f6120c5f4849d099e260a4bdc99f228625ea8d3c0f50a4a259c4ad91a589b63c528d1c7c50d8e16023efc3dd0e7e10cc28691a30f022d3c3ef8aa5221e0cd44d581c91422407e14787b8937326e44b285470c6a407a3efc0f50a4a26ac2e081c920a22da45108cb70e2a1c5c36b87df0d8a1b3433783bb078230442f88ad50b1212742668430a34714a443485c30f02257a8cfcc670b65456615386350d25257e2928d3122b121a633385c90aea182c2fe8bc90a2d1dc62a585c50ee10f764af852907ba187c68b80730e7e250458b919f15162bcc4c58af700e6110c2df859f10d22f7c0de90910bca170c144917d0fce29048cc89f0a33f14a41ee861f1a2e257c54583dd12be2bdc57a873f13162bcc039873f0a52250458b8443086616fc8cf886917be06f42f2828922fa1f245b291a18b3a2ac28bec6e70daa1b5c1be917d047d2f7e298857107c62f7a8cfc6250b12190c3df87a5232b29b4578497792ee1e628c7c1c70abd0f764af85290e7e10cc1ee8af6a2fb055416143dd87ba45f28c1c6c5219d0f763368af315de262c0e491830a921c041ee85dca30715242c4855f231e2bc28becaf30cb641a42df86970d8a1b245368af903921c02834c98d1a6217144c74fcb99760b0a367c6cf0bc92f6e8be85e4962f14a43338b1692ef1b9c41f495f8e7e14a44bb85250c3e345c219895f1552196c4ba8aa50b7e1a5c3648a6d1545257e07a86670e7e14a48ca8073128225dc58b85250866460c32d895f233e167c7e5919917b6279c26789fa97b746645ed4fcb8c620cec65b8fcb20da170c39c90690bbd2f6e4fd8a11090616fc5ed519f8cb610cc5ad919d8b7e1a5c364919b94da2d5a4afc9ad12fe257c267899892bf03d429291991332257c6d7c4831b5e32da8c1c0f50a4a2d744d7865d0b7e19bc36b8cb7142a0ac48c151998b3e18ec8cbc4e90a7d3f2632d866f0d36338c36b86cd0b12127425085f907763f24160519581ea01cc333873f0a5225044bb8b170a4a3c548c9c4d109b62aea58bc3d70b42408c30b913700b2187c1eb85a108ae408c29886150c12012c58b519181863f9c151518f8f1e1b0c5365173a2e63f3a380c5490b7a158c2af83bb0b12115c2ee85e500ea) (q (ReplayFast.packedGroup 6 0x442c59a41498a5618845e8814907ba10cc69885c30cba16f434a87c120f50f762198d310b8626bc1b68ab4829315242de8523167618940a441cb80ea0634310852b17a2063480981cb0fbe27dc32e86950f820f741ea842d08561624266864687bb197434a87c1169a2b1431385910c85072e29187df166501d60c686210a4e345c03a415f854e03b4819815e838318bc2a485c514da0fb42c687a70dee160203ac18d0916149c28b897b0882110c03a81c1128201cc0e5887b1309072e1ee8527086619744d685bf178e072a1eec48b0a4e145c4bd84410886250403989ed0a4e0f7c24584b90cda03a421989ad038626740e5cb570a9616cc32a83dc80eb07040c6848b0a4e145c4a08073086601d422184411456149c1ef848b097203a425984cd0cda145c310894312c626a43df86450c4a072a4d4d06d0f4a0b0c53a8a6d038626a253ac1c3135d28ae245852712f627b68bf89848cab170c43440758382063432a865d0d361b2c1ef848b0a4e12e40748517026601d24c2c141065e360466148b997321a542f6910680eb057c03a84568cab063424585270a2e25ec0e083df097203a425984cd0c4219544a188b912c7199c5e48572928718243118bf10c8a06f466548b98b7e26bc31286450f7e41b415f89a912fe17dc2e289ed1331072e3138b588383063432a81c111722d444d68aa70392072c39c883f0392055c0ac82c30e2a0d1c67048b9831a19540e088b9135a07242de85270916197434a90310dde258a45cc1c116a10ef62a589ec83830ef40e08aa0877b29d40e0c655130a0634245852708660c1c28b866d12f60ef425983bb17fe03a42b181c9038215764bf84d513310ef626681c1917207040e481cb0f7e191c81f8597158d072e293848b145507062a48527091625fc2cb86470f7e1e4483687a50abe157459e85b30382072c1dd83bd04da12e44a180e90df20afc156868e94eb06342938655130a122c28b897b134e2b148af81c3227e19b432387c9051e45f22b1cfcb0ac528ae3c8906d12c7158c4b182c2930b19540c6848b0a4e145c4bd848b0a4e197421989fd0d2a40c43e086ef145634c42e18869130a133425983bb195e158c2cb81c912fd261687e8f8d0c8e07242cb89849457197434a87c10916149c28b813314ea03a425a84cd17323f3c51586270f02285a53ac65d0d361b2c34a903102be0b0c15f89a70bee08bc5f94a2ba1fa2d4a4fec5bd13ef16fc4d349f38f7e03b4370815a92f70f5487c89738972012422b4963877603a425c4655a1b206321eed19b16bd0ede293848b0557014c02784b8831b0aac57983dd031a28ac4fb8a2b031a0aac1ee83b712c60cb433387b10a3e10cc4bd85dd0b1219544b985bf20d10ede515818d05560f7458a888318ae0ed41db8207086627f42e189f3221e0cd432e8d31151a26342df828f1fc127ce6988aff151a2be44f9898d067631e24fec88314a6415c53a8433162a41a42df89fc94eb2bb457f8995160a2ae40e485230b1a45da515ca75031927f64b989fd15f2166c55949fd8cba436a4b9c65d0caa436c4b9498f95de433c4c5497395f22ad44c7495d8b8a29b484f8c608cab2bfc55a8994840f187433382b10c76186a0c6c2ab07ba06344b189730c3e345c28f8655088e21ac62b80a508e61ebc2ee82890b12126c609895d040e2bd24aec1c31315081e32e82070b7e1a544f8903121cd081e4ca895d040e263a24dc49b044125ce0c682ab15ea0f744b1897312f711cc62b80310bb20cb4050834d0502051c193497387ba195415585e10bba0a642c48b150cba25ec4b9862b0c861efc3c889fd0b7e1a624fec98d13b316f44fe497b98262224110802f0066453a32ac655230d25ce4f98ab512b9063615583dd031a25ec5498b1705561e044ec8a8f0a9618ac54685bd0b1628ac5f2897292f706341ee8b17031a0aac1ee8a2b15ea1e044bd84330c562a442e18b9b15be2bf258ac52315c52b7e28f8d3115dd2a462e48a53066a11cc3d785dd051216243c2d06b0c850636155878515ea2a4431282ab07ba404c219818d0cda2bc453687a70f822d9432285890b22133456f8ab0831b19741558433031a262c2df87cf0d864652548c2ab15ed26e62e191348f0b0aac1ee878513722bd2503c2b1065526e6571852313711ee619d87b8937316f432e86950f822bdc2cc8b6492bf16f46228cae8f0b0aac577440589122b82155c3dd080a258c58b895f080a258c3c083dd202610cc58a910f19b20cd462b8a91006600c400f839d075228ac3c281d901fe2d3c5528a91140e197c24280f5055626e2503c9a5140e072480f4b1587ba10143c0895f14562a445a78b1516d228845a489bf0a8e18d432f84850b823f7a58ac3dd080a257c5158b4f0f022c5259fc60d06552c565488b3716aa26ac508865f0b8244224b1c3dd1456258a52bc4831629257e20283dd12be295c58bca2b0fbd295e30f8d170a3e0f740c6896292bf0f742028a2b12c6220c3c0843314a6170c4af4a5398ae0ea4019802700e617242ba836106c6183411080a722aa178480680c10cf2115a515c3dd004e199c039832f14562f446408a5714a617f41b08bed1839258e196834f0b922c8c23985d712c6315a580c0f10939126e2a9849a95bf0f5c2144a918a422cda53ac61d17a228ae28f818c8e03) (ReplayFast.packedGroup 6 0x428605090a0a2df024c151516790d6315a5ccc617035a2e628afc20b0b712e1e0178b86a2ab0ea401a4e039c06368c0938d74a2a7079c578514f853a0972701c123025a380a8a3c2b9023d442e13f8226842716bc1094a6785ea299c17847df8fbe2ce21dcc6190c2e0ee2884c28312b129fe2638874944b29fc19b8a24a067030486e4aeb86720dea52bc443089d10162028a5715d5278e81989e2a20f0ce44e250ff8b262b4a7eecfdd1b6143f60e1915aa1f30bd4875c0e10c35437686d85e09fab0acc7ea50db812243727eec2011fb93f5615a8034946718947ea49e394660cf44f150d99e1a07dc76c4f3f9e7e07ec788509996be426457b509f954e2a2c26d8a82a133136c5664911866e244283dcadb0a5e2b8a835c93f20d314bc49a4fdd9fba3be2829c2bb075940fe02880fca0670cec19c89d2a057036406d861aa053038417c501f856a0bc27efc17d06dd3f2610281ff1df13e3615482a713953cee2c988bc999f0fb47b84a8d860a2a323f1c7e3199d38e623a842e9c43262c26884df11c513fe0e484fe9b6b0244047837087730ee44d74db38a9216ca6d8ceb103f63b126d3c52f1b4d36be13c83709b4f12248144d9d85fa13f260ecc1d047d36361b085d70b61101624284049b032c6426c8944831b06342af4d3187aa113a677c4d9129933ae1e784b899b7336c2af4ce3821637fa670c5c10b7a26fa05ec0bd08f9336e362902a998717042de89908be7137c268893489970afc2f984ca913f0a9c44f477f8c5e1224297877f20a932ae8878bc90a7532062748efc98f30bf43fb46fb854e18dc37d4c6189ca14fa622c1231c411fae2a485b4847b07243f5823c904f071c4134c1d8daa1e62413d0e71976209a604c1c917e721dc4134bed8a9626c25f5cc15057d2f6e0f385829793411c23c910e978f11c429d4bc5946208425dec0f119552e6e02480fc9733408c02981d092e7199c4b94b45968a2aec269891e96d30294140881c96bb03848bd4b45899e137449a4b4385b60c8a59eca530a352cd68068c0906492c5e017803309292c16078915295ff024c2a04985869e261257ec5d50bb91d0e0d5899c8ce719cc3a183c695f3197c32e8b3695db175429d4adf854e18ac1684ab5851e0de2559c9f109b6279a549c9af06452a46549919315212a4e56d8af509aa2ac2548cacb099e2c7a547c0f11bbd2a3608c82ee94eb11c4239913094a711c42a04a2b864a0c9c03889ae93fb01bc038832693ef11e47f549ed93da13642708aba93db247c26a8934935f0adc15c8034930b0c9c19280710c1a2612381c70312b926a632f865d1691267613a8220930b0d3c81b8327050216c24bdc6290c5627ea4bac0a50a7525ce19189638bfe186a4aec34f0ae514065f5850090f712042fc887a9287182c252853e92833cec34148b983860af2441c52f199d21ee5a284b890f306bc0e847eb8fd61c12434c2b106be0c923bcc2b106be0c8a112c73906f9058611281608ddf304c1a5918c8da708cc16145f3a0da1de22f6c8b90bce17cc66444ff96ca072e7ed87bf0bee20f20c6c5ed10ed01d66658646804f063403a802682932c7426c894880eb072c0c685270916145c03a814907ba149c24585170cce1ec4189910f0c422f446768aa516ba2d3c4d58ac9039213fc508833b203d13fe0e485c1040e1514147859b22fa1e642af42258dc61b4c818866f0be60afa0e5c18d0a4e122c28b814100ea1884039844112f621e40e5886912c62f442eb80a7044a122c293851712f61bbc1dd84fe8e0332ec60844ff96b62d3c5aa84ff13551bbe22b80c10ac7169c2f242258c4618241ef851d097212cc0de80e9099a158a0e5c075031a122c2938517128208940e544ff8b821df20e5c48b0a4e25ec43c8441088601cc5ae8b5b169e2b2431285970c861efc83684ff097212cc07484cd039513fe31286430f7e1e44220844300e60eec22484ff16a919560e390e689ff151c3be85610b8206f427f89aa839705040e582c3065e2e246c08da6844b122c29383df0972089422b4563a2ce2d6a0e5cb5b169e072c4d544ff865e360412d4075831a01d401341b5891213fa013c0270c4214ac2b18c57006600c400f83b521d501d603a818d0c42122c2938517036a18e44b145639a2e2f4444141b5831a149c03a848b0a2e18845e8814913fa063403a848b0a4e145c32a83e1088225040da81c10c9238e20e0cbdb0bb906d60c68075091633b4333852712820f7428b86210cf60c5c0a4865507c21bbc1dd831317a20504219861b1b1a06d42458ced0a4e046417c8563038221ec4ba8701154521ee19d895d128e1c4e07681910e25158e4a689af01da07242b146ef886a2b1458c8b4d07da38e455084af0332251407681911b391956293848b12e6451a0e0ca0f13f607044f341498a4e122c2cf83df0a620edc8a34075831a052403a865522ca1bdc1ee84331a62170c377848d18ae029404982a30bc11bbe21986f71a62170c2de865d0d2a1bbc43d83bb178921ee29584b908ae25542f04655831a459432a47df8a5e2c7a37bc523167119560c683dd029201d43ef8b508c8b4034192827f044105260c6814907bb18842958d16839718940e491668293063429581cb0a9216f403a862102921e045e883dd086634c42e1888314a50f7629189a3140a))) (q (ReplayFast.packedGroup 6 0x44f28fcc553039a2fc28fbc40b189547d63108cd381ea23d241ec40b19a517de41e85f70ac147ce2898feaa3e319d422b51ef8c56440c87347bb80a61eec1f351ed838e070c4d351eb8bee0af28f4c61f0c42071c57751d781da475a8f3c0f51561479603d825ca3c702dc1a048158c5620528f0c0f515e9477e26d8aee8f07187c3108782a3bb028c7f751db89be251a8ecced10bb9475e31091d581ea24a28e9d1a30a754746835894ca39f0aa48e6c20b061d2f6e31a8bdaa3973adc8e4d0c50bbd471e0bc86f08e0705fc0bc8702a38b0c845d489729fc319847f051c3838a389a8e0c36702310ed61da850f18ad46fe17882f5030e43e408c51bd869e0e4a8ddc40d1dc946ae09d870a831b071c0c64f5386020e6a780c52b07be12ca768c479235535060c28d409d773aec0fd81f71da13aee75d82011e0113fe31285c109fd391e31086650a4e19ea6d1c051096534666d18e471a31392606b80db0a2d368e0aa8d18955705540a78d14945f3d4c2be8f0293bf2aac517833d13bd366e0b480bb0591364614082269b1746a42b94d2d8a5612ea66ecf2719b9346e68d8153029e34b268dcd1b02aa3922694cd2919f1360e6858d8b02a2368a6bdcd8302a2366a694cd7b02a2364268ccd29029e3462723c1531c8d326e64d80a6a37300ec03051b78262049c716487f826221fa8dac1f112b20b8c83c51b3a05603da858cc75043d41d62798146a0a70e0433d4ca384ca328a7fcc03700c10c36157830c9f9306140a24fc7831244627abc0330062414a351c6a30d813cfe0f880a122313cee23783af04211a4655481911299043e348810e9d6f0a140f841cb81e23ada0c6c1cb0bd206320e5c1cb0c85392e07a85251e29385622d847c83b3014c0ec4e138eb2439a087c2d105aa05cc0874e0d8a56115a6b6c6c70fc934c62e18bba98ef1b5c8ad4be58a461a625e2c5490d8a1b245f2855e955b0cc45564a7780a6355a466cfc91e7d015602a8a2b01ba00d2463c57f0af63dca460d07903dd22f68498211178a00cc17181ee916f0e0c33d4837825a049c6b645878b0e20dc16a48998a4e41d243fc1271c1921c678682cb1ead218e38e8851a0da32e241bc4c50d2520ce7c08f6f0afa3c32415c5290a2d204638181470a522042410c0f5196d20462fe8d16900f0aa418646f587b62fda083c5250941026e33082a90d250236836866105521a4c34c851f10f5015e21384b8802f026c046805700aa008c00b86f5118e20ac43885a5020e203431d8bb5100e067443f80fd01e23fe40938d6900aa07fc6bb4107906e1bd4463882b10e22264083805900ae0154403810b10662ed44088821097a384a419c6f5118e20ac4388899106e201c08585a500ae0154011801710fe03f4078883290431bd4463805700aa2044708864d1c2d1aae35586408deb22f43138f3b105621c453b85a1116e208469888630c861efc3e2906d0dea42c470a82890bb6214441b81c71f8d214631386430f921b9c3df87a5105621c42d088b718ee23344288e4b0f09214639a833506722144158832304121fac4604e159c2a1782725c3351c96214419c8d931199392e72588cd0b8a230270ac82b10e229dc2d088b710423cec45e86270c861efc8368e1521630cbc40088509c2b170c85888c09a63208479d809b011a0a741988d310b8646cc4668735066a38528d9ca771a62170c4108331053a22f441588710b4222dc2a386271e76026c04688c121621e742c1881106aa3852858c5bd0f221e946088be597ca1faa698cbbb10412f960de820904a9208645e882b10e229dc2d088b70a8e189c79d88210b822f9253bc8bd0c4e3cec6988a76a0b30a742f24c7798ee364a80ec29d0bbd34c641588711a62416445b4d31913220ac43888bd0c7e42c480e83d51a6142c6415887100b210b283ec10b1c3540763b6882b10e20eec3be866d203a0f5443f505980b244da6d9d0590a3934c685888c6995f1a2410a434982de0d2261cc5bd1b651fae2de87ea980f14ac6984b778cc621f258ac525162902be2de8cae808302bc0204a7d8cb629f243ac527180d03e632f80f88e4705a45bb46d383ee41f21a0c413007a018211bc1271872102c7ff87230022000c1a0423580ce21d2112c6d30cd208d411b82248da71a6434a873920621b4c1be4bbd81de0aa45de51b181ea45a240ac8150c8546be331867a999303b46644bcd8baa2f328d6c4410a2946ae13d8c5aa3530d641ab80a697d72fac57551a79bbe048c71651a580da01cc22a4f838b8a3e0a8d1c06f00e6146a8cfc4fb1141467616f861aa33715441e99022813b025c04e51958c2e1824179486d89b213844365193867223c2559cab31425463e4ac82ee9fcf154c0e68570955f02447f34a25944a2aba8c6c1f71e053bd677a81f71e55462612d825d052e089a59ac17d16693f1619c8fc522b534ae172861a8477082c11d4a858b262a1255fc593157d16d610590fd1a5616d28aac2a923113cbe1ef845694fb198432e8a7c9e5b0f4c24684b89d8701bc038900c99a33cb46688ebe9ab3436c2f14d5780e645526a0c18b064908be6a08f2f1ab208bc7674d419a8208ac1198d569a8335041168ec2a3130ce418651878116025c151518384ea088a8b7c0a522dd2a360178a8c8617082c185517f80a6408a8bec593158d) (q (ReplayFast.packedGroup 6 0x8a40128c51184a21744628c891721009646a80e70c420a7453188db004a307c5c58155185e2eda012c61d053a22ec30f805303ae009431080e7053a08a44628c2f19122dbc01c80610d721a9445a814f16e92e5616290f0916b1d0423e8b9508b2061445a4b27853a236a46ac8d514c70a7412788db8c3a298a46ac3bb23e12316310812d185e22c245dc305183122d630f8677053e2e24146806d191d039e073862101f5039e0118029005e17f4302861d0c060a7c14b829d060a22c446288d501ce2f6445a80a703060bcc64f81f323ea0b2c63148b5918a0a7430e83050c3e430c61f8ca9016e22d445d82031965235630e829d060a22c406e88db02f6235246dcbf9029e306246ac29d053e0652462c29d0c3a0c14458829f024604b45ec8ff1183122ee30f861d0b4d22d601d8459080222ba458c61d060a2eba44fc0b7116922568eb861f0c3a47a426881c716a1224623b8210911741fc23e488798f644cc12d4783809a1e0a437c6750c3e1884029845307520f9a2e8c26d0ba121b664c8751002300441f8485790923b740fb8f10909307fc1018eb0908f0ca40c18322908b464c47948379732074a418c20303fe39c240bc3390676272a169cdd705a607ec6e5481381c60512106c20d1d75203e4ac82f8900b0cec88347ff83220df23fdc18b0a8107661f3803303b11fd6315889e8ab303d42ac45ed80e601c40378327065619e430c851a852b31f46c14021852a00840398c070b571494440402190e60a543fa8021005200642cb85ab01fa202c45d45ab80da01bc31f85250b5620d444b87ff10da13b46c145ab8a46229a14ac02100e60a542d5880b180e203c2cb87fa8b570a5400c802901ee1fd42d588c501da17b401045aba3fe008214ac295004216ac41b858b1026137c44545ab80de1fd40368019005203f444b8d83004218fc2754295908a00843fa8019005203f444b8589052a224426f8816852b0a544028099012e01b4037865d0b5e16ac34d8b27209e1a5436685f905520a9c81882c3037a14c42ec83bb093e21249088830908b00843fa8897108a3c544484845803200a407e88970bdb0a5440285ab0bd90a56039806d00de0a546c3484381da17b241bc80f09be221a405c52b07be46923fac0950116065a383ccdd0e0d00860108099005a08423b4c07300da0f5c22845438cf2114a1fbc26b0e190b4e0ff82051b7d08ee198832d05a5083e1548bea820b16242078fa6804302540368029003201bc082823b03fe083c1fb8cbf149e03dc2a18021112e34a2010c1ff004218ec2c4823b041e0fdc65f8095149e006401480f70a7e00ac038806d04b6075c2a18c9510ae211c037883509ca347409d840f10dd150e04b802b12b10fde11d83f6841f080c10280210c7608ec04b808b003201c4015806f0b1213f42a18769054607441078e531d7a0b6c1848ec68ed318ec2c484fd040a07fc04a808b032a1da412687f5040a006401480f7101606440768d948feb02540458195003200a407b806d00de1fd40768d291b2a0b8441b4769812a022c0ca8019005203dc101806d00de1da43fa80ed103f32446bc47f39a4639040a98d8e8ed3080c00c802901ee202c318c19101da363a2a1c203040a0254045802900320fdc69288450fe603dc0ca819101da36541268d8e87ef025c0158959041d0b4604c8095106a14ea010c02104760bf2107c0970116006401582a3041d008601080950132022c04b8c9b00e600a403785890fee13f440f811f0a8617640ff8f0f1c223c2472c8f071e2615e41fb423b8b1220344298021012a026404580970b12203464d801900e200ac037920b069e0dcc30684fd070a4854107c1d1041b07fc10282031d5d04de2318ccc820b080c10281ff012e022c00c8071005601bc082885f026e08345038d250546074475782db1d8908360ff8203020a217c09b8099012e0254010808b0b12326c17f88cd05a20a8a09bc06f1112482c1a78843066a236c15386310ed1041646a8203040a07fc04b802b12b2041209ac5bf047632943824105826a04dc082806d005201c40378e571a8e3ab40a98cc11b7904de039806d005201bc75a8d511cba054c6608dc4826b01b4014806f1a9e396c75981531982370a082c5ab1b0a01b4037840f020a352468a8309027635344588385106a219c44a85251fc104161d18463041e082c106809500c600a403780ab006e04d404180770d7e446c3478ff9020a04646fb4135826a04dc61e4d8580e601b4031807100de3c246a58e591e0e3bdc0558037026a04dc23183a3041a083c61e485785623b0a423c8570b2a44dc4234d2580e201bc158832891a3054c69242d180da01c442188d105fe18d40f38d85054e4834197833504b60b440de8e129b0b025c04a8369005607cc421886710be234419b8a2e9a3b34746c2521580da01c41978258a427025c04a82d306d14846038806f241f0d7c5034957895e0f9a1fbc3a308c613ec4ab83f6a41701c4037920aa41b01c4037832f064d482e1968326a41319e41eb85a108ae14c442085e4999716640e38ccb16c9481e01980310575481627788749b6714ac1ef8db2904f16f441352038a4a29227e4c03109222e047e48514a40319b40c6c599031947fe2668d2d07aa27b28fec32f23f6087454951fb806a050c515513d87ca) (ReplayFast.packedGroup 6 0x33ec4698d209723287c01887d71a0a3f1c36c8cf90afe03746798067010a05bc8b886f3066a00bc1628d211ed233ea53cc2271e86088236cca790db12e2e18382268e63044488c46d9805e07ca042c25f010a09be017895883473d0c2e6832a810b097c0118029005e044467c826304d233f467d808517120882042ccf904d233ec12f802f044e09c468884731a0e11dc68283a308f23434011826919f6098c67e826f1a0202140638031003600a418389af063e0c446798d7d0db21cc467b81a300761a3a5b9c17713be0b74680478382ea05c45c8476388be02dc37587610e89084e2308d07042616bc1d08782887300cc1088f3b11220fec22c8d071a2210e467c81b119f616bc3b184231a060e843c187448ec706a467b82031a1d10e622c8439182d10ee0b58c1e8873108c68183a10e8a1d8c0fb843b19ee10e40d58b138b5e33ea2e9c3710cfa174a45ec173016e049c5898b730d62446c864810d001222f4688847d1a0a117450dcbeb14352dce05b8b7116de0d0468183ad00c2100420583fb1a092c4e01d8ca4917b118413990ee8ea334040b98cf102de2e2a236c11102310fd61cf845d016e2dcc1f98127214633fc6788c951f8e3b3467c82dd19e609c468080671b350bde15a80e11a55084e05b8e151a0d062e059813100c106060c0817702d6340467a8b850222293a0c0c40b016e11ac136806901120b247ff90a3030215fc67c90c5058a325467884c7002226820c0c06904da11ac05b91710de60b24851840b02220fd46788c9519f22e5488c416398f6256467d81a104da084a09cc75107e104460888d0902723414051841b082622f468541119a1202dc09c8d05022233e40b1846108be116c6888d0d1a0e06240c5818502fe0ebc6788d0119e633d4165812705ee07fc7ff8d0f0d6e273c1a08d0282c7308c67a8d09016e044467c816300ce00040048cf30302060c6788d01024e354c5894163822233e460b81631a22044467c81fb191d058e68480b7027234140888cf902c6028c236827121de446c1a087b71a05308e68480b7022233e40b1817b02f205f46788cf318463404033826f05961c340fd81ff08da30d667e8bb71a1d305e0ff8d0e827334240888cf902c604e46788187030206240bd8d0119e6343467a826f00ce02ec2058c1e8fb7100c3ed41399a1211740888cf902c604e467a80bb182e131c686818b030a34046798c2304de0b2c03381270e19305e684813919ea2c9e05d845d046d04e6684845d022233e40bc817f02fa33cc6868d01016e131c09c48bd96fe340a329cc75044d0446050811108da344463986528223058c0508c7318f607c467b865319f60b145ec8d1100d209b46788cff05b604446848cf5188e02dc0bc8c230e19194e67b82030402305a236c46d1a1630d4098817b19e911b6329846d19e9194e050812719e233fc32988bd19f1194e0518a1f1936343c0938cf119fe193c6548d050166058c0c38d0104e60604679806721de43b432984ef0802109c59383f29953109427746538afe194a236ca1f1936343c0bd817902fe05f46788cf31a1a34042368cf90d5e028c09c84c70ca7194c6824c9b99fe02840ff8cf908da33c445ec2e1193511b60938cf508da1abe05b8d0887eb131c1fa446d82fa3404139817f1a1a19fc236817919e6019c0b180a1011242ac0f88c7b058a0d2467d41118142044416281f0822332a468780b31a02028c5b88b6f0d5e33dc1008cfd19fe176c6888111117a3412088c16304e611ac08884c71a1a06146798c2300ce1c32088c11100d2286a654cca9040a33f2654c203194b44cc67b4c9f858a07ca64dc1f3005e45ea64ac277226607c45ec8cf69923030c08e4c8f8bb633f260bcc1719f9044e184813e801f05cc165800b21de4444893800f03d1002e004800b022532260fd8cf898fb037c8754c4788b611746838f3b1a0930f61c2878a984b049c5bc4c1f88be42da60cc18b0d1a150260bc5db1a1d2fe60b482650dd52fae034826b21dd2f660fb8cff05c233e25dbc5db1a212e466788b8b9d9a33ca5c2c38519fd2de608f8cf096eb11846884b27873e340a53cc2e119fd298e1368d3a876b11c41da4a2d85b633fa512c2c519f6305c6794a1f88c2342250dcc7b19f5278e22e8d0893bf058c88c480797de201a4e7c4231c89246e5e685e09223101c2058f9c9037346440d490193be29e419b8a1e91c3277c19d8339139d236e4228911123521164228900918b3a440958dfe9177278c51248b19f9e286a44ac9dd067a28b2437c12b025e04c46b34847865e211a41ec0ed01ea238223ec477024200cc10840258c3a0a74182802487ef01a41fb40e7907a337a012c47d004a039c310829d173622c444a8cad0c3a1884275447d8c3a188414f829d060a11f407d88b088fb2e140aa81531832335c5fc402594c62c9c4378a63053a22ec4628a63164e187c646802501ce19d414f8297053a08a422b80b70c3a188464487110d820c1481f88b10d4a048c23e8bd908b20472462c29d118923560558c88918b18741828ca8917718741828b84916b0e8470a85af0f071d8c21d8438804b0a5c14e8025016602ac607885d16f1009646a8025080222d41278c4718a21e0c8fb48b5880219d44378c510816114c21a8c4a90df100433a886f08ad00960738297053a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x322213ec0b519f21b64682808504f609d46888cfb0afe01a484d8d20816b002c686826f04fa33ec1428d1100d2021413b8cfd016a017467882831a0205cc164814b06120294088853a8613038467986d91a0a13cc28984651a0d0b3623c868d03d9085e23891f2801700bc0058cf9042e0a0c64f800b19f2085c02e8cf102ea1b6468284c701c233cc04280c70d5e44440348cfb063e445a10bcd010db23414063805d19e2085c4d090d7001633e40ba86af1435085e0058cf9058a00bc0f7400b80ba33c400582cb059a3402005c6d91a0a085c688857f00ba33c40ba84c7010a031c357800b22210b360fd8cfd0db2341410b8d110afe0b342968111058a33fc1c2837122620c0a166c6d91a0a017467880c704ea09e467d8d0105960dcc4d0421783f633f402e8cf102ea1b6468284c7010a031c088827b0d5e04fc8888217059633d44e88d00827f03846798031005e01a40358cfb027e341a10bc6af00ba33c40ba86d91a0a131c04280c7024e326209fc473044e050c62b40e181c211ac688821719f20174678816d00ce1b646828085018e008c014811104f61abc09f80a7018633d4684812708ba33fc53f870d1a1a0b141658c3d1a0104fe2358d1100ba33c40b680670db23414042845908e611e41648d071a1a3424851813e81c311ac688805d19e205b403386d91a0a021467e80b506120b2485180e108e611e46838d0d1a1204fe1d184c708160fc2070c6d91a0a0174678811108d6344467e80e1027e085c67c82cb1a02306468684c70052008c05380b502da0214033830905921aa401890db0cfa14cc27984fb05990c2602e8cf1042e33e409f82cb1a0233f4070846b1a221b6468280230052044422c8469014e3664686413f8db234144f18cfd027e340405a846b1a220174678816d00ce1b646828085018e44442638d0d03c711e460c413f81c202d401783430cb2078c5c58cfa81c302d42358d11042e33e402e8cf102da1b6468280c70062029414382811a0233ec165830901c2196409f8463069111ae10b8cf902de11ac10b8cf900ba33c413c8d0105961abc379446b8d5e085c67c816f00ba33c410b8cf90de633fc1658d010db23414235816d010a019c8b886a10dba15fc08890808de71b64682846b00ba33c40b6808500ce0b2485191710de6085c67c857f018e1b6c38646dd8db23414235821719f215fc02e8cf102da019c04280c7058a1abc8b882c90e1a1bcc85186db83d2004c02f83f2842f00bc10b80b516f633f210bc343005e09bc13e828304ee33ec6808cfd042e19621a1c6d91845078e02e8cf100ce05b4042917103c61c8c36d83428cb30174678806702da02148b881e30612196439186db86ea066467a46d980ba33c4042803114ba116423a846f1a1a341c684817500d602dc16486a507f6100470a4373a14a348210bc2c503dd038636e81e30dfa069c1658749051e196202ec0e100ba34441428cf904f605be0fd8cfc8227067467a405d842e03840b78cfd04ee33e406e8cf304f2340413a8cfb0612037c195811300ce021450f885906e634142bf805d12190dce07080a514b9085e06e8cf301c205bc67e82791a0209d467d830904ee33e40d38113014a0214063803121ee431c10b813f0b5e0d2627982cd98ae341a0b7c1fb19f233fc17087308227038405280dd19e6008c014816502de33d46808c5d01f30a0c6448cfc81c300a401181110226029c05480f91a021b6467c80dd19e6019c042803103fe343c0708d052002100421184251a063424685803d03f633fc67e82dd070a31746da8cf502ca062c3b186b11a1a1bac3468b7481c300a401181110226029c05480f91a021b6467c80dd19e6019c04280c700620384688857f03f611ac67e8c5d19ea34240b28cff0112034c45586db1a0e0c1c09f84f318ad038601486d919f2044c0ff8d0f0046044405380f91a022dc45b782cd19f6176406f80e1006200bc345861b044e08842aa8311053e15a412e42cd8062037406f80e1022600a40118111014e311c05480f91a0233cc033808504120b343468d0d02e20b240a5919f1056341a166c11106e60b7467f411381f2340436c8cf901ba037c04986af022607ec67e8cff11560e1419482a2823711c4683411381f234040898cff05ba277a089c11308e200bc0138226822703746798067010a116436c8cf901121b6c0898d1121de43b4063802f1a0e089c1838d7d1a1a11d46828d090afe2eb2089c0c7005e11e42398d0d1a0e2e2c6be40f981ba33cc06f80c7005e0cd44698c170db603e423c84731722343207ccc170db60374679816f066a037c0638031005e323c07c8d0714f23fdc67d84f3022503e601888d3191e1abc06e8cf300ce02140b786d919f2037c0708c4722e21bf460b90ab0db60cd4063802f16e22dbc53c85d919f619f434481a706120d243a4861b023604fc16682c70a8a16fc07c4c8f81ba33cc01880df01c2305c36d8335018e00bc686882b1723341c6be8309172120ae4158c56988f2244611c9e31a09305e35780dd19e605bc033808501122e566238d0891a71abc4694b9194f233ea469cd1101ba33cc033808502de1b6467c8a1f0592052c8b886f300622e4468688d30afe15ec6828d0f1e760fec68384231a1213ec21b8d0291a70cd436c8cf901be0374017811114f2) (ReplayFast.packedGroup 6 0x185c30482f080bb03ec755405b81ae051a02cc0b901c1008e42288db06760cf4481400f81762722005c451202614a422b4009809a355a003ca911bbd000e001800719f2098c13881ff1869001e00180071a02099402c4003972a008c0018cf9000f28b4005809103e1000e011800f19e2002c054809303f607fc0fb8cfd1a1e33dc67f80c3070a342467a812702ce002437590ef0d6243b41a0805b1a06001c001870d03ce1c640424009801e33c400580c319ea059c093806900ce2894004405b801602a4049834100c2340c20d840b1a162dfc6824023801e33c400580a9012634040b9802319fa030c6848cf5024e016c67c82cb03fe07dc687808719ed016e011805999fa01740054023804608040fd805919ee06a467c4059801602440fd81f319f1008e02c8cf900160244684805b004633f202dc00b0186016a02cc2c5001e33c46808173001602a4049805903ee07fc0fd8cf71a1e33f4684808780121bac38686b100060d040308d03081602163db8d048013002c684800f19e202a4034800919f604340ea8fff1a061adc1a04059801e33c4005812719ea030c0b7400b801632240058059050a44d202cc00b004731cc1008cf6801733f40118d09001633e413b80848017342467e802300b2044409c800b08c2116c6888d0704f601cc053400b99fa03e46878bb719fa02240698cfb04d2342405b808700d243bc8938d21058a04e401180590016044408d8d0700e6029c13c81131a01046e67e808901a633ec1348d09016e046c043c13901a633ec0d38cff19fa008c02c808901f2343c08880870ea209e41c280a70bb60a8c0398d110452341c2d78a628273034c67d826919fe342405b8cfd0046022422c847508de11dc6868d071a22046c5b9817519e1046e2d780691961034e67f81f719ee342405b8cfd0046016407c8d0f02220a3406981d508ea11bc23b8391070a340c6868d071a2233d4680841300d609c40b48c1e804734140448d09016e102c22e80230236341a089c2cb16f1008e011811100e6312467c8d0503ee33dc089829d0f5640ba089c0f91a1e176c6888d0903ee33dc5b88b6f022619ec12681d30ada115a089c1f719ee034c67d81811a1a102c0448111088e340c1fa811281a709d480c40239a0a022407c8d0f027219e401185db1a223424069888719f1046e7f18bac81a708a422c81f719ee090467d8181034e046a02dc05b19e9008e07c80891a1e176c6888d09081602dc8b78459001604440698cf9226633dc67f8391070a33d4680802302d210646128cfb2372446c5f540d3881611641388cff07220e1467a8d0102d2034c68384711a1a1d0433f84f90ecd04e66828b7116de04f409c916e827b08a407c808908b2343c5b88b6f0bb63444684867b0486093467d8cf7034a060408dca631a1a16bc08d413991ae33fa044cd09011204e467c813d04ea0a8c12081f719ed04f605b80f91a1e176c688813919f215fc682813d086a341c67d813f211e340a09fc467082622d209ec401027233e407c8d0f0bb6344413884231a12340c09e811100b20a3467d8f3b04263422044c13919f203e468781110bb60a6414e8d111a1209c42bf8d0500b2022420084231a0604f414680a719f601cc109413d88ea11bc6868d0700d604fa044c0b70222287c1ba813d086a11d46838d0d00d62e14680867f02ee022416490ab0d6a0d142e88307230633ea09fc4231a061e0c3b1413d80b2029c01690008273342407c8d0f18f633ec08885db1a2209b403482771a3e04e4682913319ee00ec4ac81a108b2002c05b81811a1a11c468383a3027e45bc114888702c60cbc37c86ff21ee0514347814b10b233cc09e8464827f44cc67b803b04ee25640d090c518f62dc45b78c1317b233c467f90b9236a35fc679413984ee02146844129a0f2256207cc1ff0406329467c40e184ce43ba05ac45d02ce04a420484c1016a003443640b5825210240b384c10271021621c895880bb43140618cf51a12016e67f8023858a0b8416d82e305b233c445e8d0080270e9c4e7400f88da002e36c8d0513c634240078d11016a33e40058d0d004600a40098cf51da205ba009c6af00261b64682805d046e33c2007c6af00261b64682805d19e23424007823719e9003e02d800b1a1a008c1848cfd1a12004c02e8cf1016a33e435780850db234142bf800f1a0200a462d8389081611c48b78c6f03ee341c3a98cf70d42090458985ce80b7004c05a8cf90db2341402e8cf1010a1abc02d8d110afe003c680827901f1016e00980b519f201746788085018e0a1c1408d0119f605cc16583f880271abc02e8cf1016a33e40058d0d01c233cc01180290026059c0b98cf51a02016c0fd8cfd18b60e246cf405b812202940f6835719ad004e05a8cf900b63404009827902dd004e009813f06863442009c0b519f2004c67f82c500b634040058d0d010a044416486b503ce07ec67e8c3d070a174c68840138db2341402e8cf1010a031c009405b8db2341402e8cf1016a33e404280c70596004e13e80131a2204fc42c870d03d20fbc05a8cf9018e078402d868483d301746788085018e1c34877912721da02d467c86d90db63412009c0b519f21b6468280850afe0d0c87790ed224e07a400983f3081634221a1c6d91a0a02d48708cf884fb09f467e8309816a)) (q (ReplayFast.packedGroup 6 0x2ac45628a3b1576120c22c4861832203b44304cad8a4a326455d80f50e952c0654b85188e5b071c2a382a722b21cb222cc2a919322b1c55d88010dae1162290d05110011216290848501e20b045804ca98b82063213fc2271b2209fc2d849818b8216f44c04ca7905a2b52652cfa51f3613ec7354c9f8a522f4264dc5670c352fd62938bf4993319745644c9585421782647c01700da2e6c01a8f91079f0f3c2f94c7d98fa0462355c39f078903f624b80fc8be3179c2f886aa821b18ac0864c899de607dc7944c6f86020e62635c0ed1fb131866d481fb1b5531266df81f71b55311e2d287f68997042c15384ca988b0d5417c4bfb8a4e2fea61ecc451ba530d60fb8e0e906320c473c81f71d092c161538b04984b06f42234a9f854e2a7a611c547046d21c64388e2c983f12bc81f454f9daa15fc76f454d8a9a153a088c78f0f32443436a86d702212d8630d832121611286196834f13fa1282568cc1f16c2166c5684c1f8b2a163c5674c1d9f0a38647d5497784fe25da60bcec50c9e3b3a604cfc70f12443a601c3df0a5641da5f9c5a318c12f863048be08eb31d6416a41a98aa606a42b8481f815e300c61c47f38fe6207a5f5cbeb02a605446d04beb8006053c6994bb380de2eca3f9c7f302aa053c6894107820e03d4160477f82761dfa5f4c32f064505de7c884b8829705dc0a544bf898212fc7a54be38cca186c5ecc493092200d25bdcb7b0242178a1fbc17307ed2f4e617903f0a392f2e29280f5204d2f1e03890e28ef7019c3bd431d83060c7440945618a8e071c2b045b78b6e2d4a425c84b0c812ede31087a8975b0d3c5d2c32d06452e5689582f89723009c46248c79f0e231c7884b8b88f217825c2cfd523392de62d88ed10ae52dd61b58f5496e701a413090ee8e9327b456543cd8b421d247f383cc96e3170414781c504f92dbe22990bb089d2da667089b50b7e2d8a380c1c71002163c3804b45849a1792589c48f01ed15862c7856096233c0430a8bf095d7163c4554a258a7e13345124aa5994e1fc20f4c67903d12a7e3158fd89513148c56042138426178253fc805148929e631385930c85075622b81d508a5020e058808294c70c147484a5d81da2422482c0ed1209295e4ac8c7b04ee095a3a4c749204529361318fd88e932f540e78530850704fc1418748945b03d452646df81da03d4495408388b6020a280c52302b61b8c36f903120821402512cfed0fe1277e07689de861b0cdc1864a1f9b4a048c7024a1b902640d40a24a0b8552280e0e388aa93c7149454549df8322083a492c9210b7a24924e8caef0b7a2bca4e7c55b00e92726182853293432a940c88948930b053c57542c1994e0b024bbc60d0c0a184c30c86528993122429784c892af27f481b46a98c5a1aa205ac0bb016924c62218fc8922318ec79f490d88c202f2422c0a11089240e2928bca914307ec635460188c6228216cc60105b11f6e22e87da91b714ac67540ab81563fe2469c29d067d23162938bd2917b100c85948b5856a43e2455c5bd17e5221e3178da690db16fc60448598b822e9211ec5c1047921161ab8b688fbf14a452b47ab8662453a3c9c32d13091e0e29b8be88efb01e48a24767874e0ec425c416f8a2605ba3b1c04f20b91d4e2898ff68ea30a045d547498c1637ca3a0cf95081a244216cc6090c2e183c16c4731850607c2391d09d04b919ce676860b1769153e2a3854f0ce51c662cf880c8e1b109472246ff8a6a280a218c4310f5a10ba0f5c17f03d51bf64bb90ce8df318bc19c81f91e4e4152379d0590c9e0e6a36ec59503ce3c8a36dc5dd08f207021dbc3b70f4504f6198813c8db31e443b6855f0cda32d2083c0f5020d1ad63be83bb113a1efc04687bc8d5f0ac40718a9e8d53152c2e285828d4318f417891c105e91a3e1eb8bf68cb347642f245fb968a2ac449684d715b517ce29584b287eb12bc1fa45ef80a2255a2e9d207146117467e58c108b9f118487a45af824217822c5c4af01f512b625680fa8a670bcc17a8283025113e673e81271c210fe61fc857289bf18ac89c44a1869e0fe44ae4473838e11aa238c32d237911be33082af141511ae34b866f0d8a1b5c235446d8b8207243c8906d08d747ac2af44679b7639e40aa8d4285973ac476982cb1c1511960d28555205a359222cc5470c6617ea223c3d70a6110e62c5862722090fe61ca83931da216c20eac47103a90fd602887c707cd0fbe518900087d300bc0198bdf07cd0ea607a80ed12610dce22b852918ae11421a4c7930ae50d1619b833d151104de03581368687022c04a819a8683085463f832286130cc472342e397c63b2216cca3107f50b2634881991d210af63ef8b5e846f071c11b82c2854718e42d34287850e08040fb8e7a850f39cc0fd8e7084fb30742af42758a561ec2138c34f179109b62f78fda84c718a43138b10846f32ec2b0421384ae097433c832f215e114a0f4c45708a607561d48c56834b00c400f80f682ef42d40bb84df15b506068ed8af082ef42d458f414b8296252a0b7c185178d058e8d3812b025e35ba0a5c5f3125904fe305861905e504f614e8392827318ec08dcecd05e5044e8db88c482230aa42de81c9239e082c5d28153058104361538cc881f33fb425040e184720fa415e40d387aa34b2044cffb13e9021e2928af4810b) (q (ReplayFast.packedGroup 6 0x18fc0cf8d050b12154c5bd86170c2a187c4e44c458b1200842b8855316f6185c31e8a3706aa33a417c8b95022a34024e4c63d0cc631144e44d238b121794420837286cb0d942eb8d929a430f7c8114d158b1214c2214d0130851343e06d903e9a1b02941084bc581422eaa55fc95904ee09521bfc37f0cf5183e2c4919b0c3e008481186150c1e18245e244d1a34216742688abe9a134474110419f833e248e4918d04946701fc4208d58924716242ee81c108ee44da485c8910bb9213689b804b001520b60c8894687cb0d4c06a80f7009e0f922c8c0210b1216448118053199a34b417c45918c2e242a1f2c0210b1214c42b883e517a90fa630b8d14833f27b467f863f033e0c142c48d05181a348a1a9cddf025a3a42174c5930b3a248a0cfcd0d0b12341467f8c0d13da21341748d21033e423c0028c0d0c3e17942ee8e2911ae170c294882d1465067e60689ed0a62408c2a9835303a2407455690db033d0d4e07d8ecd0036012c08c817b05290ba62c48d0519fe30344268d1106a60ba42b589ed000a00841e883e3199a3b3430f80fb1a5a2e1c8df81190c160bb405181891a123dfc33c85171bbe20b42c883a885d3008468285891a220d4c1e883e3199a30342b883e90c12343c17488569a1f0bc4695895886a714c481185531a1e02141a98b87023130361ef8c0d1e01213668689ed19fe341430f8589109a03ec00285e50bba0e4446b85c31c0614a48e88a329a5b06a4090901d03a134ae09082990bbd242e2a98d0f05f1213668880210b1203ec69583d107c6333455c86090ae22e1c0e8890b0352304c1778353028a1794420884d052934ae29890231732182455c4d2381f6377c2c983a89a4316248534d1f86e627942284d19804216245efc53107a22f7a68acb990ae134462c4905895730bd455c82f29a1f048489985de9a1b167487f4ab983524422416cb150c7e2a44138882d157124be4978b188b2f165c89f4d0b98f631cc12a4d0987260e541778299192125f6330897c9a0b16646824d07827e04a22dbc5b71665119623291b29a0b164c5a64d038b324502680ccbf0bc92bfe0478afe99ff18fc2774cfd8c421994245861a99f72e242f24cf586ca029a677c35b06ba029a664c541030a146a658c1271c55068e29490830a2a01e45ec411b8562435408d81a2989b00948504c159b4612d25e2c763097129fe6778b20947f10cc60343b789160eda51bcce908f2434a3bfc5230efd24be26c84d1125d289e8ad8c1503f127ae76682f8876f188433283b693af31341bc497d8cba29ca4bac0d505e920161a980a68583120c07a82c109391596291897c8a1b149455845038c222eda1a2c5bd17890b4610488d284e32b042978aba82ef05dc4eb8177068a289a0bbca7f066e20144f5414d8cc605dc31085030c7225d413882fb06aa33a4869880d09422f2416885d70bb60e640a6817f1fd62e3c245893106e60f8466681290a1909c60bb850312ea15941968e470c7209c4490c34f12ba15647f58185155a1e4a2b2c1770a0625d431c86210cc6214c51f81d31242122c37f89c5197e23047ee81770a0625d44908ac5147e18e442986ff138a32fc24585270bca16243278564924328fc5628cb1124125d6281863902ee28dc6c6897506be1e0456782b106be18e431086631956122c103902d02320be48da82f2959f0ac40c4818503460be255ec2b1065e2fa47a18e4718f6298e7da82f892eb140c6048a8303320bf44ba4a3f946e45940bb4a37958a28ec1548ac70b1e33d24e2c537221e060c44c4921924227124c0c53b0691248664c8a37147228fc244872c8a072b2c2818921065a298a490c921159e2af44c04acf831a248255ec66302ee249c2814a3d8cc6249e1988bb6924328f455e8629055224845678cc8924b198c8214503924a140c4934a6394c605da35ac5470c4e1ad2492c503124224940c64a638cc62eda281ca83032206643a484ef14c505760ae850299f3082c3f54ce38f1e1b0c3f54975923e2aec4f3819119c50da64ba836890ff21fc73b812b1bf533de1aa921319bd27de2b989f70b612b3e567892109b22af267aca031591159625a84b301d225fc1dd8564899718dc2654cada40e0fba2acc34f15da25720bbc1771561116665d856082ef17ec2ac861d08b22b140bb852917a22604656417782ee33ce2de8ac882ef149464c86950ede2b048f387f0802f005c0bb4bc7802e2f1a5d9c01717652f8e00b8be297b3005c5ec44a1802e12823b1c0170ec52de600b8b78879b005c1e64b85802e2e121fcc01707f1196600b865887d3005c1f44009802e002253bc01714ed246e00b891a99e3005c8fe4ced802e47ea5eac01717a933ae00b91dc99c3005c6c54a93802e2a4a66fc01723512f3600b8bcc99bb005c76843b9802e0ee266bc0171aad333600b8fd4935f005c4d74a2b802e28aa5efc01717bd0a3600b828c98b7005c62d4c2b802e30aa620c0171881317600b8c5c9713005c5c44b8f802e2e3a3eac0170fa932fe00b902e996b005c7f740a7802e029a01ac017006932ce00b8f908ab32b142ac8ca7a4022b2a2acca91159615642de8ca695db2bb42d8455999321a6434a87bf20621dbc2ac4bcb8b822f2a63bd12101dd2f2e0e48bca8abf151c0e3855f18ee1e62658cac9158e25fc08890ce88b3) (ReplayFast.packedGroup 6 0x102c7c54a658cbe19845324b3d967a145a681cd03083d1e863d08e289a57101c7724d159a763452681cd0307cd287e752840b1d3d049e50f812d024e35da20fcd65083e34aa6b2cd2b082a106c7d04d5980620f9a6abcf4f08163d22695cd2b0826105c7df4d5388ee15d2699c5530a3923463f981f711a131ae71d84131c652ae655c8d328e9331ac3a44d4f8be6202c6594d4d99b60e62635c9ed18d5115629584549a5b14e46964d499e1a04ac7084d479a8e15ec2be8f749a8f3c1c2bc8f129a77106c20a8f1a9a673f447b74d2f9e0e102c7854d2d84e23dfa695cfa3083a3e72328c651184e0e5a694cd2903ee07ec7674d299dfe080475c4d239dda102c7734c3d9a4607ec61e4d239b8e048c70b4d199daa102c76b4d159e3a104c79241d98ada0762687c40d08363c7a682cf2108163c92681c3a71c512dae5b581fb19ef3c742038f2099b7024405081968e8709043a1427184e22b3260ec039006e000a082c105183927864f0841d08263d9a0f2d08503ca34ba635c94b09ae2c7a55cc40d1f9927fe3e98c53226127ee88482f493c33df420b8f6093bb36cc40583df0a563cb422b804b002e47e403f809318ae409211fc66d107e0a3c11f43bd8c520ef24c2d155130a45a24ecc2850b61264607a89908beb1494579449f8bea127a4bbc5bf21f5243e2a585c517b523f63068d9112ee16c247ac5231665205631586430f7e41b465b80e91a0a47ba186c337061a053c40a48f38d8e16123efcf3b08550ade19782b7043a4034423805a8607006c08f4045808a0c0c3ef88ff09b227fa3efc3030fbe2522181c30311f2011418184d913f523c6315859d0c8521ee2918b0c90a3149449643038fbe18ac02284d10c861efc8368303104224b2181c52b06051f7e31584d1054e31aa181c62b0c861efc83687910cba133465b80e9097627b455c83db1b01043e0e6851c808b1344022810f11fe27644f0410f808a134431586410f7e41b4086810f13ea23b2087c045021a2464268862b0c821ef438d87bf20da0c0c4878337021d0c0e19784d10c5619043df906d0c7e0c0c022810d1232439c0de87c90dce26840cc8cf6874b190442887be837f0f443ef404589a2197402283a511e6191c3df87c90dda1b9c0df88dd0b7e0a3c41f90fb047f05640e1823e837f134402283a50c8e1efc83681bf11f6187c72588f50a560f7c43d88fd146a0aa45e888f0874b13441d289d98c8e1f2437387ff01da080403a43a5808a27720dfc5490b7a071c66d410f8c56439c3c281f515bd01164ec84d1008903367fb8026808b18ac32087bd0e361f1436387bf20da197415390e7196e01140df8d030752152c0f3915905aa161406683a5098a32e40874d05837a36ca489c0f501da244a681d06d1007439c6768cb6821f200c0874cf786fa0a240fa8255083239f2678c4ef1621111e2d0844693b3134467889d90c5619043df906d21ce1f243738ceb04020df2678c4d10c5619043df906d13b232e448b49d989a218ac32087bf0f222762676c1bd01d236ca675d16b15410ec61fd83b109652b3e1ae8ace95a30d3c67b45e79a062b42264c62f099109b62f3826c955716845554cc38952343a5f0c5a317c124c629489309733024c5cc4a8f8aa22a3a4bbc31b12ed236e24688da97f30c7c8e2413985f604e2171c66105c509f62e0827c8b9f099c2e748bd816222f2136c66904d902e605c8bf8801f05ac00745ed8bda33b202ac9fd00a931069068cf0973302646754a9393fa2a4a55cc5bd015e2ae41dd851f09752e5607688fa95f7052c7c0436186c60d846204ab992f644e21cad1190f1205ec1ca49538a4a2bc219dc95311f60cec48b4aab87b614c21e5c0f7006a0f2c00b41878312061c2b94a178c56189c50b4a33828228cc28c86191a8128ce0a0851a92472e2412088469203009c28c48e191c22402468cd291556234472144d1924616242688d0514332bf422383d70d1e1794420855106e51e0e29487829247248c26849c9809628ca4b2c52513e125864e489610b7a25924e4c5bf0b8228624c6ca5109b22422307ccc3131a16fc57d459d8f7e41b44fa45918a4a2bba214c3d5180e302c21444d18b3a45f21f2ccdf18fd0db612785e285d31894341419f89a234140cf83db0b120db48cd88910859067e268819f0c7a198c682861f0c7e00842c48b9507ca3f9c0e7919b199a00d4659861b16f615ac4e480d517f60ba21f2cb95033e3414268863d0b122e1c5cc860f05d3067c68282e909a216248cd863d0c7e13bc4f68591060a06641f28ab88b230db42ea863d06aa33a4804859099fb0f7c298460f8a4e33f42b5860e972b134468283df1a292afe44887d70ae92a3e1e89022950b31ec55f49d78c7a2e5467444d19a0a275c1eb8a8f1a0a067c68c84d093af34140cf8d23151d1346010819f1a0a13440de863d0cc6187c31f85891a4615ac029908f07a2333430d8d2b066a179414484e71c52275c5424d2b8c7a16246c98573076a34ac24a802f16f640a2695c0210b1214dc5e685e50182420a691c5892046154457e8d229a3318f451b835519d200842c48d1900a60f4482c8ccd1a5a2e1c5ca4d198b12408c2a88d22951f34142c48447151d31160c482f8951f18fc2738d05033e31142c484d1234215c468c8d2b01aa0ba41828a8e9a57)))) (q (q (ReplayFast.packedGroup 6 0x33f42b8860910ae465c1824dbb9b7607dc6e5401580d6005278ecb8117b306ec5ec422598ae113a0b0c22502c13bfe3328e378a5221f224fc6cd093d02ee13080ba85330a648604e35a22e0d942f88a3719d209fc0ed82f9031206ac5568b8f0f5534ee693859923c11e863d0841e9a1f343c69d4285850a31ca6f7cc530e812afe55f8d2898d710046f7908f07f600c48bd8c6a9bdf38d4167879b1d3e04b46f74e359c6e193c71a48d9803a236250fceff143d3c5678a840b081a3a8278ace9b08363a7277fc40f083a3a6a687c41b081a3e22682cd0f1a093bee2798538800f13c40034d5f9dbe3d041198d5e9ddb014c22849b5838e26d2772c4ef0dea13aa4dac1c31369191601880330c893b860cc8d968eb30a9c0f3875913e916d62df85b49dbb0a747674ed1851e348a5a1c155107d27ae1588b4313d51f9e2cf832f1fce1f9a767c59f0bc91f9e2cf863b16f627aa372c6e50fcd13fe0cf84fe9d0314a43d84d23838604d256bc35f0b612616691841b23751b9637386d70dca2612522d15b14892b4e3218b6515a52a1e5438ac315ae290c09d912895a7189c5694e7f839e073401a4e2385fa18ec1824c1d983a018270fc9af0655382619988370655380e701820503f63c8a701cf4d03fe3bea6b4c59f038132b632785e4905b20b45514c3580a601348c4426d833e09b2485c90b08592d1e2688b46900339142ee445988b220024e3ccad20011d560c48c7c8e8b116c3a2440388061d52008d0c9217a131c2348011138d02ce01e806123c602cc73f44bf9ea212fc71184bd1c3d2afe61a8c05040207ec74046d382fa05fc887412b825e1b4c0958d6890df21bc7014a3194622afa61acc05098230d47044ec985a604bc61e4d778832431412b4b35966a3d0a6acc01b1ab119166bb81470c89380613c90469b431cc475b90469a3b36840918e00950706445414beb97d6102c68e47678ece0fea6aece650816398a6adcd5b081635724bac1a501ee33344ba4ec78fa6314c2ba42b5856a40d272bd103058539363058e5680af015c25a4d89833e1cd2083c1071101321e272905e97d72fac7268beb190e3622762d1090242411a75ecc7b22120c8a75dcfe7006a073c5ef410f8aa6043a673c615227a32ca141c6650a52452a09fc283027d2f566738bbe909b0f5c223868f170e21345ea4eb383860b02757c6290c4e2c6a756c2d9211e408a74bc959162e04a23e5c3d107c633323c7d1c304161e3c671910d0b8643443e54e858cee2ea483c4e7b8a522c02062c07b018939e619883f89cef14944c54d078c76187468382ee9ce707ec6d44767834a1d9a738c02f0566346a735cc7d205a046209cc2b1069604e44444e5d834a236a72dca370a7633a272bc6150c3246fa6f9cecd1be630ba088c1c90221392e5c782589c873b842058ee29c7718f471d4c2f8a4e30ba720c52b089d30be2458b3c823718f41af811a903f430c617436f88660eec40f413f86de04fa71dc35f21a92c4e3568b1301a5340e29a91ac94ab13c468146078c0e2952649c033192538e60e48d4e942318fc2d345998b32284270cc8d31c321eaa508ca11031b16f40c64a119c7228443df4e3992f6190a508d06d0caa28421a2c331053a0d12719c3351c5b0c0409e4d4f8a46268a647c031028d04460888e2698ef1efc3e4906d0e4a1b9c4c24bf3928a32e450648fd81e231da335c3df1a9d17c60db88fc891b19ac2f84115856a04521e7c48d079d2f865f08bf29437001450d4bf986322fe20d1c08b03450576291815c96c30124647443ba2ae2d8205dc0bb0875275e1aa89d6858314941604e2b89b637a270cc34f04362ab43818b8f0baa2eea1a2cbbb0b860d122f4cd410a8109b613685e9227135ae9038d6a9c2f01bc03985189c27402c5e349eb856227ac1924e0fa0162f32330c6610cba292a706c4830135381607d865d024a2f0a390c0a50e4137fe8158bd297172e2c2a04dfba03e44ac1774df78a723dfc7b78f79081609c26f9c189113137ae2d08a9087f30d5431e83f89bd303d42f58deb0c81375e4fa906f14f11e562a587949b8b3b641008f3c9b7f458c410495b9042256a531ca631e852d0e63d8b429b7b46347694dab8b4214c208ac63d0229369e082842d0299369658b90789b4714a48d744d989b226b267ac36719e904561b3811505f1338e6718e26908f211c0a34a5b83ce23e21d1c1af14b500561d180150c010abe15791cc97eb198c63a827e965303a44cc4a1d8f1244640bd8aac93bb277450086331439277631a8637165126665fa89dc89b3239c26c89989b37168450c4d7b99b60e5a483c65f0cc2241a581cd830a390b8e29182e295c338e42184ab795c22c0c1f68ab69a3718f4179912b0ae5000e68d8d7b000527660f98c2713b13656330865d14f5076e08b81db0b61362e88f8d879f8e15ca6c2c9bb030606142b9424788ae012403f844f0126091a6c1c3ad21112bee2758afa9aff01cc0458b6e8bd317a48ba4d7d8a8e160a44ac52515ed1f7e3ef844e902f06440ad4337866e205c44a4d7987aa38326bbc0a1044235da1b8c32306e235de19181832019359e05281f295533a5c0968de894e3314c2ee48c5918a474250ac4d71edd2796052915c89bf137c506433794e22aa419b8a14905710f44f2882a9acb06445534d3b9f1e) (q (ReplayFast.packedGroup 6 0x108c01d86b90d4a02e478481670892352a0b3c15503b102e6785845b02e901662608b268013014c73e81651c22059c04180011e1602a486f8f0708ba1434060804d1df2064c88d8b731dee06dc02c806b00ce3c2472c80e3001101660298e7d21be3c1c28680c11df2059470881671e161174041804d0326446c05c8f0300b2078c789419380023f7401d81ad184102e60298e7d21be3c1c28680c11df23c2c22e808310a202e43588fdd0076109c2b6814d15fd059600080df2255020e02980010c2e18340478c6318ca31f427c40538002185c3068093011e318c63280831e0a014c63e8e111a92048c0f68dc1095e13ac27484270fed014e0418f050116024c0488c5b1df2023c5c78d4b10a202ac35986bd0002183430c80910116318c63288d5008208a411680b51d623bdc72c81ad00a61e8c10f8153135e0f4c3e38dc08107022c049809118b63be40478b8f1a960004306861910a202a46318c6502ca396404188d502a608a41198dc11d62036402787630f460e742ab87e88107059472c808f0122024c5c78d4b1e1601940458c5b1df2000430b860d10a2318c6328c7d1c22048c0b68dc10b9e3c4c1668f0304ca020c11985cb1d61020e7858c6500021834047861718c631f47088037117a020c783818b9e763c220b2c08f0122024c5c78d4b1e16022c62d8ef9016a1c4435d86e9201605bc05ec4f3017902d600086170c1a18640488c63045208b405a40bd886e3c2205ac43b1ded00ee42880ab0d81003e0988193031500061d78f05017a3c342388d4b017e39f40988f0b01823be400788510152023c0458c6318ca11ec783845d04fa3c4c133890d016a227c3b08e11000200e401d80b90dd644646e08eb11e06059406a82ed1cb20eb43b1851100b509f6785847b1e0e11742388d4b017a3c3405f8e7d01823be40078851012611fc0c5800104fa3064781427d817209f223fcf0b08fe11ee1d78f0508e2352c0608093074e400421188cc875f02f478684711a9602fc73e81311e16003c42885f501661ae435287451e120ebc3eb4471817a3c34047847b0116024c007809108e239f462d8ef910a2254c46a447b9a9204bc2af4471806e02f4786800f10a2062c35c86a510a23c2c054808f02aa11ec6e0845b10d907664278dc0817b07646a580bd1e0e003c04980910116143473e8c5b1fba39f4785845d10a202a4445808b0126024462d8ef90e2208a41168ef70332313c23881ec8a1b352c286875b201613cc04781550c0222520ecc0bd001e214405480c1017e3be42d585f51e0a01343bd8fdd00c2081401c8f111b82109c257807b03b11dee78580bd08ff3c1c22e8851015211fa2facf0710a202a401e80610d621ae488d86a51e1602fc73e80c11df2117442880a91c2a3c240b78e5900ce059405c80591e06366478945ab8bea39f205ec00f0b5602f4360cd4b0182233205ec8511e1602a43608ef9018602f479d87519c2a3c2205ece7d017a1d92360c00f114216ae21287d28a1b063c05ec851011e446c2d5400f801e02f46a580c11df2099c1308f131dee01ec3a88fdc817b3c3c785845f10a2143435f86c122361a9405e8ef9018639f4055877b025a3702286cf0f001e259477c80c31cfa22e4286496585161c4245ccf0b08be2144054847f0ef7214404780ab0eae13e20bac8511e1602a423d400f9e163c3c22f81751a96030405f8ef9017a39f4785845f10a202a43b0800f0ef6259427c400f8eca1d8488d800f0002018205ec851017a3c2a0bacf0b1e1e117c42880a900ca22e47088175216d22e67858f0f08be02a445c877b12cb3b3472c4953845208cc1168eb117563bda45cc8511e1602a483348519e16024c20088511e1a10442048f050f3e3c1a44acdc110db213c78448519a5e024c4288b7f1e0921462098f0a909f054472c80d7212d1cee3a88ef68beb13e409691851b8116ae05584f9025a157a2c8c1511cb1157e3ab8dc08a1b05546e043ff9cfa13e409683ff1b810df631c9131109e16c213ec761217d07d639d90ce82af1b4c0ce40878a3e2c5433280870b22214443e408782ae16640438953162a199428f87b10cda07d473b832f0e02480a0fac15712ca0a9c4a985f50b1e21b20abcb1503ea1644332851f02ae1ec4900808683eb2c54332851f10fa055e4a981570b12067c043863b0a7e13a42c792090b21055e4a9827d1cee0df4319832f2406157c2c892090a1a17d41f6854b02ae456c38a86d70d8e1f242c08a790b864244043415792a6157c2c885f50a9609f473b837d241214341f681570c6606f40fa89e30b0a021c36387c514f1157e4a9827d1cee0cbc901866d0abd0df62928ada82af09f473b832f240622e444a91690b561b9c0ab837c8b5716ac0e38591037a09f473b89530f9229e404389e3a412278a44ac5ab038e16440de827d1cee0cbc90188b912a61b5c83687c90e7229e40fc8087112a366c4f1c59f1b9516ae13e8e77065e480c45c8953162a19b48ad8a270e2a1b5c83688950d8a1f2439c863d182229e41bc8591010e0cd45e485730a6e16ac2cf8cfa84fb22e44a9828f038621442c885470b1e433c13e87990dae278c1614851a412143402f885093c71b9c5a148b993c60cc41969203055239dc4a988b90e2a1b5c36287c9219e29e42c88719010d372e7f38b7b20b2) (ReplayFast.packedGroup 6 0x2244c5832f0ef208741af863d0562274430f8bd11b2614a40908a6281fb02ec524808913162bcc57a819f010e18945b28add0f8a1ef44e886c71fa62bc42e289691b120cd47a380891316220456d907b0ee2050c1e68ab0817702ec5458af315ea067c04380fd15ee2b7454e85a901bd03f607e80bb15162bd40cf8d9315e20cd431391350f0903f605d8a8b15e6197457a819f010e170c05c80df15ee2bcc4e88af11b362ac41de8ada81bf0ce46c440bb95ea02ec524888902660d2c044898b066204f4556892d031e037c0978af681bf067c04389f316c902ee57a819f0112262c18380c715ee02ec5b240c7853a0cc41aa8a3719d218f41b28aad02fe38d472540bb8f7e41b48b480ed125902e689c862915b5022604380b915de17040e2808915ea09b42cc40898172031c5458229011227c409c8a4915e243f465d898e811302e457780891562166c0e285c113ea1c543628c1115e1022605c8aef0b8203f457b865b018e2a2c04385a5101a02244f840b9818e2a2c05d871913e202e457840bb81fa2bdc0438af501be067c05d8adc81bf037c57a40fd95e603f457a84d1038604241548d2311560a245778af10c4e152c42585b50b8637ac2ef410981fa2bd42688af30cba031c545888114920cb41a78af10a9604244f883f9025f18f44f5410995ea2bc431381c313ea454c3ac87f50e2a2b6c36384c50b0903f657980c7151608a431c81c301ee16242cf8aef104e27c417d86ef0f1e292207bc0bd1901037e4f88dd715e1031e57985bf0cba021c147892d0f1a1ffa05ecaf1017a2bbc2d28a18817b311c2d280c7017a2a2a063c92d15b618e440689f11b1636842c7915320f902f657985bd017a1c0452440bd86ea155c31c892d0b4a18743318d9d0b1e1e0456780fb033239ac09340bb8b7e2bca05ccadb0c6e1d64085892c816b306c7e38b5d0a2d02ce32d80870aae274423940b18846423a055c1c311d1022e5538b5b135a3b4453740839ca207ec72940619b5a08046e8405996ae0ea40c08dde80a728bc7ac4009801200ec200803d1b8200e478580b700c21ae435280010ea100ee78580011e12014c01d8f0480a7423c023cd2f007a370401c80011e123c1c23180091e1602dc457403b8012020a008ccc90a71000678580011e763c1a000c00900023c148f186b90d4a02dc00084031e090006000803d1b8200242248d4b01163c1c78580b102aa054c73e8e591a5e3074358803b1c220044055403b81ba44ea000c00100b23c3a000c03b1a96011c22580531cb200f46e0800118c631940a78e7d02fe4012023c03b1a96112478280011e1601fc01e8dc11e1a126402384110012012c75891e30d661a740e383c880a701640b78f0e807700f46e08053007a370401d80590157085c78740599e1a00f46e0803900120164785408b884210d2041d1e3173a1d12021c479014d00f607d80091e1600f478680430836247a021c03d1e1a3c2c1ea8f0501163c1c0218082811700248f186b90d4a1d140c54083807a0f5478284011e1a3c2c24b800923c61adc34f84e280ef3cec603405988be227a021c4bd09823c3c8c28e10807b3c2c24b84af1e0a104c004803d23c61acc34e86ab078a3c1c1d0818a80130024785403781f603dc06d84b28013002473e8001032e05ec708817d033200dc0918dc1027a452201bc0431c2200dc7828d490246162c6e04043801239f48668dc11a963b3401d404181aa307a01bc4131a960eec0208043001239f401b80b100b208a44458a9a80b3002473e9191071e318c63286f1238e05ec72c8d4902a63704256867a808701cc22840419a963be402087471df2352c02180418d7e1d943888041121a08a41168eb10e763c4a021cef9008601940048e7d21da22841028fdd040201646e0804f00ee020c78390cd1c223524212808b0b9e314c789408b82122aea041cdc101fa1aaa03bcdc10062031c06a80d71c22352472c816d0b9e3c4c3868f07073e11741f986ab0fb60f1c319854d1afa1b643ce4059801239f409781231e1a384402c8f07084a44ec01883fa80b30e7c1e38557218644ea01bc46108be3c4c66e8f0e8013063c27c80091a963b342c84009831e04b46e089d509f10006045808f0002183401b8e7d08e2352c004812d07fe37040248974801311c46a580c11df2002478780371cfa3c2c42880771dee01641248fdc80ef01a405d405988e2352c0608ef900123c3c01b8e7d02d63c2c22f80010c2e183430c80a90122318c0db821f08760c6c72c8f0300ce0ddc651405382aa39f201bc093011e02445c780c31a963be40298dc1006e02d401dc1531cb100de01d86bf011e02440498b8f1a9600dc05480768077014c6e0808f0122024c5c78d4b0002214488d80ab024600ec7084053811e02440498b8f1a9600dc06180010c1a18644288f0b0116318c63280d900a601640d68763073a23340eb81d10aae15b41148f0515361a8c1e3405981863f72029c0c3009e3f7201dc0df2275002601d8d4b00a639f40048e59029e37040249015000100260048f0510a2014c04180b30d621ba40008f0b011e038c0a390e9017900ee0048f0510a2014c04180b30d621ba473e80011e16023c0a881671cb23c24071814709e610da004c0531cfa3c2c049808f0106059470880091e1a016478383a72002))) (q (ReplayFast.packedGroup 6 0xea026c045142500e6294800f0c3e345c0098045088e1994480804d05fe2d5c04b86150c12154401c88c10f9a02fc00440978a52187c68b8045120201345ab82ff088e15c428e83d107c61f3405b80bf007610640f88731012e387a05fc1f70a9d02de75b85db1fb90136294861f1a2e1c9c84880398f16412a009c529001e187c68b8447004a004c01c83df009a020c71d8051a3320c12026c00f00720f8c0df85291166004c15886650c3e345c0128441004e1d4c22483b5009a07046b485670c3602dc0f182df0bc200244ed81f700a102de70f82150bc226748508a8c809b0ac41af863d0b62258c70f4039801e06fc29488b30cca21f40128b830a3a34cc22b8441004e1d4c3048acf007202448198221241d00e667780a7209613d450340138a52003c332802518f6004c01c804d0f02020a026c5290c3e2ea4026809116dd01362948665025218f40414039804a14a4503835f0105004e63d861f10d6009c3a983b5016d003e332800f0026110c0138753076a00e402685ad016f281c1ad81d0809b00948f6804c8157071c0e189b6809b14a400780130886009c3a983b501560134503835f167901466418e74809b03ac294800f0026009c22187530072345c012804d08ae02dc3c58e1f00a202fc32c87f2817f176c05f40b78a5203ac22b800f0026009c22187530072345c02280ab0882009402685e10bba02dc06780c30f6e03cc0b484270bde1fca0b4cfe92232044c4a540f385fe415c32789850299033e0538c2d167e363205bc5e10a52003c009802708861d4c01c8d17004a02dc6da8c2c816f14a407584570156003c009802708861d4c01c8d17004a01341958e1f0572014408f82fd0596395476b8ed31d7e3b7c7058dad019e02dc230812307ed03ae055800f0026009c2218753004a03cc07581690bc20304181807e82d314a401c8d170f16451c19540f38026003c01384430ea61104012804d140e0d7c8198cee81d700940078013015614a401384430ea600e468b804d01d603046168955196a0cac2c482a5032a0bf41658eab11fe22ac47d40eb801e004c294802708861d4c01c8d17017f0bf47ee40ab8a52003c009802708861d4c01c8d170882009405087832142077a009c025002601362948d7e802b071c0554013801e0094294866516de02440d880130b5a25640d9877906be18f43a78e850655004e012800f0cca14a42298b6f017e03040d890170bc2113c2f280130b1201341dd84f31e3a050c0d18ba90d121a340b48677062e0eb430d80350a8a06841438c0519d6071c11b80f301d600547658eb4834714a40d141b18a52009404141a38a2a06ec0d1419383f630ca0b4c67b0c0a0c8a041c45320662dba01cc6770c0a4032007c169065a0c4418a8677001e020c01383b5007200942e684410cca064c0d881b7133a428463a82a30a8106de3328441076a17340d885e10bfe186c1518214836314a46bc85a500ae4614182895505de36c402289b4832705a4196800f004e009422081930a6e4284879419382d20cb433b800f0106009c1da80250886110488a80710cca088400e802f18ea32bc07f80a70a52178462d80c108ae0f9c82b85410c7a0bfc40d4169801e14a40418665004a1ec433d81690f2621a417f91ed187d05a63328529001e19ec013844102d106062928de882d318142f440838a26009a01cc025001e34240dc81b7004e0ed401c86650bba1a3434483250cee186a01cc00f08820702007d0830a5200945b7800f0a52199433d83191702122c2498b9b004a124403880c1017e01e401a81b123da020c143814f18c1003e84186030c422e040a18b9b004a0c7c2948b6f089e024405480c1017e01e42f28621044200cc1f38401084e47b46218ba1181e30ec62a803902d20ddc00740258a5219941978193030228cc33d802503b2097412a807b178e17820ecc1810a520cbc332867b10fa064c0ec8249210507660128605065e331412c8be900f61f542f041d185d604a20c0c193065e14a433285130882074433d832f0c0a00946a08f43201a30ac03d818083a3064c22184410a2601cc197802f00360ae42f68d41201a30ac5c4807b04ba14a4332887d2185064e01385290cca0cbc4de85148317052c6ef4181865e096412e8457043a29da0bac1bd19c505b63c48d8682d713444af4167809244ba0b2c1e7001105465fb842d0766242a07bcdb903ee3722059d16f21420a32044c0b30112292449680bd10c22a2a059c0f7017602cc2cf8aee81ef022452480bd15160ce457b80f701750226044898b01662bbc05d812f02a20cd43f3415181662bbc05d812f0112262c3f3812f06be2bcc5788af70c5a02f405d80b315de167c54585c51126250205ec0b315de04bc38c80ba8167054405d80bd15ee02cc2c78af082a32ac42cd81c7010e45dc579412f925a04bc56d413b8832431412a412f95e227c4153863522a6042c43182d482130bec07ec63b107502ee05d8af509a202e44f8862b0c861f143638af715e6243c57840bb95ea02e44f8862b0112262c07e8aef0c3e02ec52484d123de3a2c32181bd0f7e1c941868a8b200e14a4571813b05a22ee207ecaf50172166205dc0b913e22bd405d81bd23de164c57840bb81722bd4044898b1c32011205ccaf5010e067c579865d0176292407e8af70172) (q (ReplayFast.packedGroup 6 0xf4e67b8415081a3c621e3c3fb07fa00cc6b3409f8cae167c82f8a0f0416195c2c48b4d038e027c38a86c51c4e2d5201ec03d078b07dc76d420b878a082c1d443c589ee03a41e3420b89ee03a430587c301ea0f1427b860d1fd2417c1e981e7001210643988e4f03de43141c98ba5003a0e641988a2d1ae22654668820b16110f4e07a83c509ee183482f81651d6e10643988e4f03de43141c98ba5003a0e641988d71024a17147ad8d5f067a25aa1c9c731218a0e4a1e4d05f03ce002472790c51b890f1607484f70c161f0c1e243c78c161f0a1e2d05f075f03b466942b79c9e0fec14e8b6a837331745bc4151837a111a0a4c1c31335036e06d82b71b0227b41ed81118b42054206dc1490b7a18fc2cc83af01b6134456e8a7f0c7a0f1426c8111131a0d7c90881b8878b0ecc505898c876718f4197886906be1de43c081851c2616c21d7c4cd0c7e0adc6058748856f18fc0a540db810e147c26684d1075e21ec31484d515121ab41ea80d301b603a43218fd90f7e0aa4836810b058606f422b8b1116c223d415b8e38875f133431f87491816021a1d3d16902150e963b4884c874331241008e7284f709ec700439f92aa17921cec63913010e1e22691ae86ef176c823827906f90d6e8ad810a866f2a3c649432b854e1d7c65b431f8a7e388c32b4319833e190a18bc5470caa071c2c78cbc862b39741ef80cd1c810236645808d010d07d60fa8ab48627155c0e381d31dd50c4607a830d838e0b0c11b849f0e2d05660ac8b70861716f45a3430786620c0e0028bb685db1e440e385f685d7182440c42e98b3e300a171c1d923310b562cf8cfd180641645c38cc085a32a9465b42cd9c9e35da026c62700990b2e2948d02858f25ec4ee42b98c3e2c0a151c63f0b4e4162143c9b906f109f62e28fc480a708cc13e82fd1fce07bc004804504da195c3fb84fd0c1a18243939023037a0a1c0b48053066e0a365f481fd848217920b4c36b13ca0cbc1a08ec302d1014e0048f5900a6283c5ac8aa303fa1ee2143c4211d5909f6119859f05fe167c2d68009008a09b650981e716ad09265db8088846741642cf824914262d5c0f383010465099e2b6844d0f5509960438e2b0111092631f830120b234442d082330492283c56389470c5613841d2424994b616840f3805f13cd08ce09e8731001108b614e8b24843f0bec73c4115879a045467d421d8bc2364c1b38b88842f0d7c1588973165621a20a9c1c90416456c2dc8715068e054c42c41ed8c3e401a0efccf9070e0c2a0e8c12705ba2aa2097ca8f1d75042e53581d1025e042c48441d183da07445378a5103be242410e81dc83a329ac31381d1042e06f4223821d838e29a210bc19f0c861efc83681ed224a02220f6c1d1039629bc52e81ed14d2339444e8a6a83db07440e58a6f033e2aac53581bd0c4e395a0e5c63b1769063e0e38e06825f04bc0228a6e825f29bc2c989cb025e23c44b6412f94de272c0f3862b0b261a9c7198ade8217272c0f386351f1a294408582d50e3a072c0978909139629ac10e8a69043e294408581e70b1e07b410b818f203a287475b8e1a83db294453589cb14760fb40f6421f8b4a074210eca6b1396167c5f08a3b1d5a29441f691cb0db9085e5f08a6913962ed42d28a6b0c72079c2c7833706d63c5c4888e3083db135c0858c6b1ee6423c4f041df8b3e242452881d117c230940eec089010e23f20ecc59f07ae05420e8ca3b00be24220c7d14312d9058618289fa82b7139459c84e5015e05840c786f702b5063e0c78d65036e3d4a0adc65f0d2a40c434d86cb01da0b8c0ad8cb914de04cc19788691425058627280af03a2359437b8b39154e26b432f80ed02c107461ee84e50dee29943e786950d862d5c5ad903109ca299405781d90a96170c86981dd03a2122437d8a1283a313940e88a0083bb32e450441d98a9628fc2d941d1997202ba0ddc0951cb6214a0dcc781159e383c2d841b786622f9c1fc863d06aa27ac06340af89ca02bc4a540cd80020332057c0af128a251c37a86090c2e151449a8629099a134432087bd1fa61f1436389491b3625342e286a912d206dc39a8581098623e41638a34836f19f42e286a912d21cd40ee906b066a37cc17c40af928e252426889350c52133432087bf0f22389c057855b0b321e9451f8a6d187225342e1863d15ae1ad448441b388ea354a01bc4cd181a2c441ef8569097634d401b41b18baa2f3429b8ce082370c1408d41a3859e1e241cb41a18b8a243c6b68a4082ef479c1d483ed23a905a649185de81e737a448e40eba2fe15c206fc2b114c5033e4358ff6816f290c56a8983012f152c2da4083800a21f2026c62d0c662cc201dcd5b1aba054c7f2403983e231ec5034025948646ac5614013950e2b4c3df87bd20da3f4c52282e9110605dc54080df1471003e6a388c6800300942948665001e074c43e8001004e240428a8313010500062948665001e00940e9887d00022e0c2b68b8d0bc900062948665001e00940e9887d0c3e345c846807308821d4c1da80130ad2167c00082b10c3618f457f8541178a00e2000c0451c9e0bfc5ab804d03ce0002009c0131c1227043fd403999de281a009c1ab1a11003e294800f0c3e345c0098039028600ea041c60b0ae6020a01dc04500de2f7c2cf8b5705fe111c02681e70b5a) (ReplayFast.packedGroup 6 0x576872885a81c3018c26880b381b6191a031c0b300c62192059c0b302ba208a059c1c3051e02cc0328069047207e40c880e10fdd07e61a3873d107d02ce0e180b282bf416c0fc40b382be05740e988c90c761874033806b00ca01a445f80b31a7234fc6898c7b1a6e087c6a2857f0af634f46a185a50869087e08b8bf9004d02ce0ae81d3119218ec031806b00d2087c11e8ec118f63ad40598eca843f23240ae8063176a40ec2d2839f0332133410f86310ff908f60328069089210d416987f9158a03b411e415f82be23241448ece82bf2324033806500d208e4382870920621b2c161890301d20ba404440e1854e0194034828f038603820aec15f114a018c432806700d6019444d848902ba0644404415f878e057c002806700ca042c19783cf0e2e1b2c4818248879f0f3c65b43c7878e233c0af88c90c3a042c41c832f17a20f4e43485090f01057e0af83cf81da20221e3c8c3079e0f1c872810a878f01ac03483c6879f0cbc46480051d010a0e31d89ea81670304059421f8a4a087c37190310ede03d4880421f80ce0194481415f97de4392031c2831192229444d806300ce01ac034815f0272042c87285b90e56070c36888230a0a087c467415f90122294291806700ca057c41c43c98bb60e621e3c7290d921dac45f428391920f1c1418822878f00dc26681c3078e019c0328087011203d4481918b0dc50f1e03380690a4e45442dc810a87430fac3ae434d869a336c807435186a220121cdc529200d0e5e1ac829d12350e4e0898ab9123d0e166b98d1c867b2a4c647832686572e7c12e42eb8482442c6bd822685570aac0eb42d39c86104c69542b7a3c2365a105cd65129506ce4ac8c731a6506b66ab8201130902de05b8b568357166449741a3975e2ec433d404382fe010a0b6cfb103fe3c8207bc1ad0356211c80d403d9752305489784b4806f00dc2d29057085e11dc218403781ee0cf4175803720be17ec0b6803d034636dc1d783a923ce0fb40f38ee7078e3ae20d1c1c3107a08046e9403d867a03dc17585fb02da068c82f803d218a00141c2838b0f62176c29490470a720caa0d1c03d000a0e441c5905f0a7e3bf430490c51dea068c4378fc71d020caa0d1c91f0b361654393894e82db00f482f81d3170e45ec0b6839110de247c2cf817c82db42340e983fb20be393c5c3917b0b3e06ca07bc33d05d6417c19880f7045a05b419b83fb1c9e0a740d181b39c060b4c764817682db167c07b82eb045a0cf482f90c322f6324c4e185fb0416393c15b813b987a247a07bc331193a0e4c3388283067a0bac82f861d01ee3f1c29c8ff5201614f409d829d006e0e5c55f81b319bd04ee6d2865081ef0cc401e905f01ee300432585a30bf605b409d832b9912474402f827082db00dc01e905f02da443c4ff8da1070a2afa07bd05f074203dc693839b0b1e0ea207bc6390662417c1e4832b038e43142db80f6874300f482f853f0b120f3c8879131070a3adc1cd83a0879f162482f839b0792071c2db80f7040243146ea43c9806e36e46db91d109a602f21cdcd27075e209c0924393800a452a19fc61d0cc618e4518433d81f60bae17588d9067a19ac0278b10867b0bac46c905f0f3614ac33983cf0e660cfc19e88df229621fc0e1805f12fd0cf617587330ce60cf41838014867f00dc01e905f0722336c80181f320022afa19ec91f11b20cf42478cc316c2261421a8450867b00f42958005006e417c3cd861d0be6423c46b81ef157d0bae1ee852b097612d44a185890c22452c1ef83bb20be00f45ae848117fe0bac1c6886f0216241c00a915b0e2a1b1419e89450e5a1ecc475433d91f61ecc46e42eb8a56140c25a412b810e2c1404440918b1e174201bc03705d600dc048822d03a5024682f803d006e024419e839307220cfc339812a867f306c3cd88d0867b3adc82b4091806e417c175833d083207bc72781f1218a0074048833f00fd0bae2d182eb0a7d0cf619e884107272c9401b433d806e0cf409580d300922c4a095c03d20be03ec09588f7127224dc49481e7038e03d46d4412b90de0e44095433da0be18748bd9119003600c404780a300fe08440028331034637e4215432b8742106412a420b853a074a01bc03d20be2aec58d820b11ee18d40f3839306560cf401b908f1a2900de82f803d041623dc58d863503ce0e4c195833d157600dc1e9433d866a23dc6d08419212624f45d2833c806f082c82f88f7072632dc38a86c70d8a2c6c0f38abb0b2a0eec2b08937006e368449e890f127500de55d839b006e10346e1403781f612c401b439b9b8e0f7c07d43939636417c10588f703ce03a407a892907260fec8478e868727417c01e88f7157634146d0841921261cc449e8ba51a1e0cf619e810a8417017c55d412b825634a20a4c1c7029105f6714908f083d027e39881f1218a353201ec17d09ee182c32b8fe920be16942cf809f0bf612dc25988750e66069433c853907f60e4c01e8ab904e1027e04f86570b3e16940be820b1fd2071c62c8d2d1bbe3b6443a881e813f195c2cf905f141a195c2d2817d013e13dc305905f03ce0f2400485fb072619e4259417d8cae167c1ed85a5158a423c7f4809f07e604f41cd817d032e436c5dd43f387e6017c49b43f383a60fb450a80151da90f6e04f85470776082c32b8589046d))))) (q (q (q (ReplayFast.packedGroup 6 0x24c1b2863d0cc6187c2ed8cbf0ade15d429d81bf21060dcc1da8c9a805700ac0148ca112b2275c8c38d2883770e9431e80b707d215b430f8619078e012c846804f04922a441fc866306ca04a40dd80f301260dca1f4c249074a2a441fc86190c2e198c30f863d06ca04a41f481bb80de01cc6508b811a5206ec8c340f386ca029c48d8a3722dd013e05b858907f218f41d28ec704922a441b280870cc6187c04a83671b261d3c29b817f03123a5c17c908707fe15b4027874107e621bc07943ff8c2e0fa63e5851c816f18f40d483e9016e08361b38c450e9d02de1d283f90bba170c0d48249152208345c387a1016e134477a420d841a06a412483050d422bec41b8848841b2bf468081a900523284106857087f318f4908878106be2b3c6c98bcd0002402a0d4c1a916f50fde12483a509cd083630b89d704190fce2e18741016d0e161c2841d024d0926067866307be2edc720824906650fae31c863d05fe393c1e7c26d0011033e1ef80cf10ea366c1e783db8b3e13ba1e7c61f019e2fec2458d210a621824027c04f078d033e06785d522ce4092067c5e10cc6033c2e48381176d033e0678e40878f198c43c4357814202941ab85d710390e7e18c87bf033e1a6456e865f16750c667578318873b187c6ff400d801a42521ccc00d216d0d3600686848527003414943479d56252a04ec09d12b10d06089894b033e036c7c0420da30e0832195c32f16ee0f4c1d940e181c22d5a189c61f0f510bae0db8e2c85a7070c8af42c196620b0458542258b8211aa001c5570006074c0e3867d000607742cd82d31a3208943278984844b089418942d38cfa077420089fe844b102c77840c5806e32b41cc40038c72000c01b829d06622f9c2f085d50bae089406285e512362e3c327829b0f560cac25082ea844b1b4c1ac8aac8007000c33e88a705a61b4c0ee84010cc61874112908f1bf217941888e3d0c9e3c52188c93f03222a62112c8a7062214ac16980a31cba0892188c67d010e07741a083c10b360c421a0c0870cfa0e7c0ee40038cfa229c16983470da6028c0ee8341069a021c1ce800307820e7e5748ae70b1a46021cec34d0f8e0dca1a6c4550697397462b43418cfa229c16983470da6077420086630aae423c1a08bb71ab240fc5f54347830606148874341914e0b4c05181e885a719f42ab81dd08020b4c2ea85dd0126246c6cf8cd908ea29d4331834108a2150c33e81dd0802198c2ab8bb71ab240fc0a38bea868318746fc87410643193c0f242d385a6031431c8d8d06ca0e72062cb89018a029a169cb890cc62abc5c781e9176e097464989c306e5089e3298b17044d0ade01b8c30847b0b0c33682d30e29077659d823d056e05340ee85890b4a2d245a086f72301077659d823d056e05340ee8b49168216f4190815b08510cf6381901686432d5c5a485bd1352021c34b82d38d8a0202105c1c715d5077631c8bb5010e2ccc5868089127e0774582820b0392281408583b313450ade56081d916710a662eb82970bbd08f6560823d1b36134459985990c7a0d541b2829906620a740638d0b01bd0a666548d4f23022692147c0c703a508f614c828f029a08f4599859906ca198c5db8c071af213440858c6d0f5e036c62b87ed01d2236a11ec4d1056e297c5308627038e08f215bc2a909a20b4c15b81c708722b9a174c2b713110b4e57282b781ea293214cc63f02360112147cd9b15810a1e59482c2847b190c3df906d22b6062c52341f986aa0bec0fc421f960a2812105cbbd161904ae49589ef02562b620fcc6390ae639c47628dfa831703d41618263220505be275818a82bb439c38a86d70d8a19bc608865d16c5044629a8537197d03860b28a0081a718ec1af8781159e32aa059c9bb028e006c19e40818b1e2392035c68f152101a6182806781f6066410582b680cb0f5c0884063815e034a006c8c300c6134400687a70f8202ca006c00d117e01ac034876b119d0036031800d06ea011407087bf0f921c943d286e7117e019c19a835f02ba0a1c0324067917e03843df87a500c600341ba80451b26170c461806580d601a410f400d81c221943df800d01021c940338309047a1e94376806500d22ff40b740678f4a1c9437081f917fa019c0328903111d07e600081f8847b0f740fc40818f7e1e9438f8725010207e45fe815c83f3439442a416f90b22092040c06700d6199c196808117fa22b45c98bb7111d0206196866700ce01ac4548b93176e2212006c1f9047a0cb43338bb70f7e003483686e1051e2e5c031861f1a2e1f1436384d10f5622fc2268bbb0a3a170c2a28bda801b187c68b816f049200342e6832d0cce1b840358065176e02046a888bf03ce0a3e0338065120620ba040c44d0532126a006c55701020034033806b00ca01a472f8d550002113479990331f6a3cc48658e1d08261fa40918dcc849321ac066416f80c618fc196866700d601a41a7879301b62edc6cd84e704922c8c0b78f3484930cb430f8d170f260004035806506422114322849b019a092211ec34b1112304c158832d0cce187c031863f00d6019468b82390b9a08f40008447176e3ed432282f9019a18242fd84f10a3a09262268d60847b304c3a1834d175508e61a582b1065a0a7455690030bc206dc1a041f983f2042a10fc54b0b7507e63df872521c9) (ReplayFast.packedGroup 6 0x2a4a041c0250106001c02a80eb0ae2004c4f28c7f066e035c6d785e281af02544d781688107020c00380552046004c33380250c3e0ac406f80d723360eac1d6820705ce0b7c27380e081af0d741588d25000e03ac2b8832f0cce009430f8e7f020e0ca407280dd01ae081c5c28143021e134406d8ee51f01050e14f90db06da0962083c00703fa15c2070c1990681037e158800700aa0a342b840838d1e0156003861701062fa40fe84470c2e020c5f4821b0aa2182430a80130cce001c012861f0252037c02a87e71b39037e01280450002037a02ac025065e3b0c0038fe7020e2d5c1fd832f00aa310417c82bd05fe03846678aca820f006c0974083804e004c012808313ca041c30f8bd1014a182430b8615065e199c0038fe70252050c18281611f6a40340fe8856828707640498609000e14fc30f8615014a04a40518025033a15448cc880109560414138891f15063a0a083c32f0c2e3b0c3048615000e3f9c0128e47087a050c76683cd23320582041c013000e0702009c32f000e020c08386170c123b0c57e80130ae60d8c67d4013865e004a083c007204600941958045010615c40d08afd06c60eec0de82991fce07cc19786670bca0a7c5c48361054a2edc0d481068343001c2b8802503420fac2b941a1865e27f400380eb0ae2402c0b68337145505b60c28cb48107187c64f406b84a6115a029c63d0419001e0358007037a014c18c87bf20da020c1ad411d99ce0682041c05300d60c643df906d000a001c0de85a10b3e0094197800106560ac408e80db010605b418984e682db14e40b682c301d20c141a991d082db0c147bf406b80a60014003856d039a16842cf802502da0cbc000832b05620c4c75e806b1522139c29c82bd1e5207ec7a8829710ba11420b6c10b0b3e0094553859f000e06f48ad870f05522d5c029856d0ad207340e785a10c3e2d6c2a581b3163e04ec319816d0136122459c41b38c5a09f20b6c529126248148d28ccd058218f45f1413b899a19ac548411d853e4372087c19b068d01ae00080cd004e10fc009cd410a75001e0098007065606ca003c0250b3e01ac0098045065e001c0878a8502d901ae0128013065e0164003851d0c2e020c2a880cd0c12043c542859f000216842c480df066a4094035830500d213c454882c906a641ac3ee406b800e14740098551019a409407d400787be01ac07d800680d70f7c009832f0b3e00942d0861f065604ec1c382ff059a2a4486c400780260cbc64e83e307a226bc1ef85670b3e009402c85a101060c1403584f1000e0d4c07a892c81070cbc5578d9f1766066c59a835d0649016614f91e48027168408e859f0026020c54884ef0242086401285db0aa600bc5e98305059205bc02c8f830249086612e82570cf208642f08b7d08a504762cf80130106168454884ef14ae009408e40838b42167c67840138b42167c009851d0c2a0b6404181a189de3c02041c013021e1684090859f010619e42948a8509ce1d041388a910a723222041c10f0b4200142cf81a109de2a4404141a18c3e20a2041c5af1a51004e2d081a100da0484002859f0b1200943e5856707be1134224808304a21784277908f1522170c0688b8b1602004c6fb861f05ca0bdc15c401384662aec0098271040212fa041c44d010506862cf8121004a011445d836b0342431417f8dbc834316b42cf8121004a01145ab85a10b1213bc0228b111a524264559909f03422d6a090c1210367167c09d8b11004a0114034413b8b420f6a090c5a10b3e13bc0908679036604ea119c305157106ce2cf85a116222a440d941d58a6e1d3a0d9c63d0dfe22cc10e85db1a52371463d82db04ae1d3c03d8537123504ee33c859f0b422c4454883650c7a001430f8e971a52176c12881d50ae904862cf85a116222a4431e8365004a001430f904d1d2e047618290d88027004c55d4025853a1784119905904720b44012829b00f642bc66a87aa804b187c19880050cf608cc5f390590b420c1c012829d0bc21c641a88267027a2ab40878cdb023a3fcc0908a911bde04ea012c29d0bc2170c11990590b4208e4113871905a20cc430f80a508ee0014183867b04ce043c0d98d9111a606f4012900309de2a44556874105ba04ea012c13d03ca0cd40128d8915990b461988efe827703ec09d42278c3e0e6c183861f06ae198c14e8be720b217842cf85d505d6337c1a7868b044e0a6a13cc0f505a106de0db802a844b072411241bf8b3e02da0ddc59f0fee02dc76e82fc835b31e417f40e185fe03820d4c4cd1dfa05b617f83ce816f092405b83a5190102de1d28249035a06a40158ead15762a44273816d016e0c047c040b7993213445ab898313d215f42bb8579038602da0d6c02b049210046408a9109ce0c047c084d10b2a2d5a07ccafd014e2f342ef82790b6102de31982a721ce1c5438786c70e36161a015c02b04920b8a027c0870112042c07880f880570fdc12486630c7a187c0dd80b7005615a430d908d170e12541b28c7313ae0fe41b9402b86ca09241d28a91037600ac02780b70c7a3b1c331861f037e0f1c67483551cb603ec1f485670c3631f428382f316ee0e3443781ad123d0fa60d98d28878f013c1b28249074a2a440dd802b0c7a02dc1fc81bf0cc6187c1e38e971a510f1e331861f06e70ccc82641bf81e6)) (q (ReplayFast.packedGroup 6 0x2dc2a589f50b12168438a8ab711e501ae065863916ae033c31e862301ae025405b85890b4201ac06c8a591576267c59687591a460b4c04b828b0522171c02f823481b30a9c6ca848301b225c453d879513e9036624181e701b2260c4df83ed0a9611bc3ce858481b30a9c759406b9402274c51080950a96259c035870f21f9035e31e8639142618e4067800104f22ce2065c63901962d42067c0db0c722a440658b510b4218f48e580b7004a06a2065c0890c722c7c24185570c7218f45098b57010e1cb40e3858f0cd2057204ec3210209015e02b8025013901d626880db00e902d65f8852b1b660f7c12340b38cbe2f92054c4db0301027626880db00ae092403a40998ae611e42d840638b32134450b8d810c821efc8368bf280af015c0318319018e01c63df906d00e1018e26880570b32285c04c8a3d23da018a04cc5990c7e06ac69d86410f7e41b48b64071a3da0d6a031c4d101b619043df906d0195015e038834f065a015c3c980630166051c01788450441018e02b807101b61e4c268832d0cfa018c20081dd0cbe198c0c28ce9176e166447a809c80e30d3c02b829d17763864556833d0baa3fac2ac90c31021018e15180630b3245840a68599142e165c4d38a0d0b3a1902031ca110c7e018c00f814d1cba2952031c14d142228dc800863f09de38a2030c6631ad6315a02bc63f00c2018c29b8071106a044404c8689179a17942d385270916188433180570efa119204cc06300e220d408885e080e3021c03185370a6a0004030852909a2036c03880cf0132434c04ec599142e02d45df409981ae19dc031852900c2000429a8537019e35fc088893106ea1a245e681e3022e02a43eb84d101b601c431f866301f613ac04c8e6b1b9e35d46e98de71be237b4135817308ba0a4c115809c81af018c2948061000214d429b80cf09a2036c038863f1b4603ec27580991781033e1988cc50c0e02b45e685d705361cbc02c40ad815a16c2065d15b22e62732056cc9519bd018e00080630a52401c70b86030bfa0b2c28b857319be444c14d40638a5202b403185c30b9215d464a860b05962b42056c00119d21664030897d09a2226428b80db015a02d626889611b7e183a031cce900021664030813301b6285c29484d10c821efc39280b512c247bc0c08a9f054e043430780e900c62b1406585bf04620c3c53940cb9366266c1de89b0816b134406d8a170c821efc3d2872512fa02b428a8a0d169e29a421982af17da16ca056c48b010e137a03ac181011101c632e8661024a1232030c0710c7e13ac0388061037a187c31f8529200e052c2688e05013201d204ec4d100e902662688087107a25dc092406180e2021c30f863f09a214a4803814b01f602641eb84f100c237d41d48125107a189c2df8bd480c302641f186630c3e4134294900700c2182c015809d1ae20e0c2b9850f2105027603885290cc6187c826863f029603ec68b809907ae13c4030860b0c32124c04e80ad06b20dfc0a2816f1d22053c733409d87160e0468d857304760442030c0990ace01c431f83d709e203ec294814b0cc6187c82682cb0f3e018431e80b5013a0e2c1c7811302de05dc7b7409d8c7e187c0388663209a14a40a5809907ae13c42b38061013a18f41f18d1701f6401c056838d1ae2336c111822f107a05ba056c63f18dd02761658529200e1a2c64a8ad080c301c431f809907ae13c430f8663209a03ec0a5861b00c20e0c18e8b8108920a52030c0710c7e02641eb84f10a52468c1f1861f1a2e24c466680b5200e17c4165879f0296198c82685730a6e204c5c08449060201841c7839280c303ec117883d00c1026630f852900e218fc0a5851d0c12154c27580990ae602740db8fc6813b02740db9178813b1474304855301f618fc8ca89d910e20ebc0b740998cc60d541bf9053184e3f72038c52703da033a01fc1d900e20b5401f4071807e01be2748036807f3b3c01f916f037e35a201fc03f00de001c30481d9232d01be0ec8007004a0c7c69084e880d718cc706403f800e001413a83df0a6214ac035402d80a2001c7f38025003200a40168099068602741088769019602b4010807300da00a400c807100de202c09d903f007d032e0038873083e02b640584e6807f3cac7d88d631e6e39bc7e18ea91f7637d4056803f04d2069c0b880cb026d025601282ff008a001c7f381ef079d014602880d90c3e38fc29c405180a2001c04a8b990a75025606c861f1b45014600380551fce2dec06c8b7700a2009404a80a30a6e014c896804501ba037c06b856b08a1035e0038fe716f6198c012861f20461eb41f5861b19ce366c06b40df800e093c2f240dd9fce14c4226918881b3001c06c85710c1219e430a86db15fa179414f825101ba14dc0f440dd95fa474c07c40d9800e2d1206bc1bb01b9014600386170ae22d1406b80e1000e18342ee81e31fce185c14c895900aa03ac012861f01be039406c8ccd1bf6466c02840d98c2e011417e82bb0376252c06c8ee502c503960038fe70532256457e8025022a31e41e68cfb008a0bfc06c817f068d038600380d715fa187c04a8da30a75037e30b860d0c261d5206bc5390c2638da02ac0550026000429c408384820dc202ac055000e15c4041833701ad037617f84e7152220cc5ab40d7865e001c075857103fa) (q (ReplayFast.packedGroup 6 0x293c6d383bb095e0e14085894508b2251a0d1c4010c9e31e431c8ec70c9e00fc33185e5071601242558da683432f242ea9044833b00fc5a64193899e02020c5c6e520a9060e1a7800107ba01ac04c8920830303d4403415f82be45520bbc02516ce16f432e80871ffa071c5b68d111c4d05ce7b28f5f09f639820b8c03f03a505ae3a0842b010105a61a6874c8037007400d801f021a0aec24a804681a7000406940c38c7e33c2030c0c300c1059e0618da282c7030c2e9415d8186085a0acc0c31461054606189c6829b030c726414581860ad20a1c0c31cd504a60618128827f030c74b413b81862fd209bc0c3074504ae0618d828243030c50d411d81860fba08dc0c31ead045e0618bf8822b030c45b411381862302088c0c30fb1043e06188b4820b030c46b40f3818641e2057c0c30f6901de0618a2880cb030c1d64063818606ba024c0c30cf5011e061861a802f19cc032801700c6005c03b83010b5a09b4023401781860f542958049234a35e472e81130fbe01dc2168589015e1394266807d089e001c0798cb3002e0f2c0eb80e902ce03540878305033200142998dfd0c7a04442208001185e0414050918e8223045429c8e93057a16dc4e78842821f030c1848bbb1a2e42bc46940f3809235e41ea852b0fbe02bc272807d089e00bc46c903d17f6184449388d9005e397418281991d56453408c4049822e0f546d580f317f635e433281670092422c61740498186012431e846481e739746bc8c0718ae024c86580c30a5635e46038e5d18ae024c051806d01e60f5408781130ce6046c25c860b0c22044408e85e120a63894179411d860a04fa08dc11b180e176c3d7834a82370f542169013180d045e1d281d2822b1bdc90088f4822718646668049215104162459063020a2264724814482230334603410f8eae046424784b8821b007400f855481b3278404040bd8a52000a02bc05701021344132405780ae02f406c852b1332432c79740d9808a015c05e824921b6325205ec0570c7e025202bc59900ae036450640578102015c2cc91df0179041e059800281bf030c68b40578b32458406f8b950b320434001916100ae041c3de8777128a2d4c4438b1881bf38bc06f410d8b32015c8b081070f7e41b408691691c5e00044e6410d8916149c0748cff0969041e5eb88b0817b283483880bc820b1fec0c1851681cf079404040dd844a151c06e40cf87820202046c0c317a1000e49f80cf0622000c59d808d020e041401f80ed041e2ccc08582b1038e0b0c38b906d0d961ce41bd883f066a268c7a180e70266205a001c08d007e000a083c08d007e041c001c0031665041e50280cf06222cec082871323a21c1a082c0cf153102360678a99019e2ce40228af9166e134418c808d167631dc0858105010e0224132830b031602040a88b32820b2cdc18a818d1665023601680cf008a0c643de87bf166e098c59980e10b7a05ac2a4808d021503ae124812119f902361dd808c81cf030c7eb40cf81ce033c59c831900ae2cec07589a309fe2ccc3df906d033e039404090fd04ca0f7408540eb81d6033c59c80251666015c59d91d101da332a075c0e7019e2ce402b8b3b033e34c43f140cf81d600dc06780e681d7039c64380ea80bf017c04040e781ce2ce408285991665041608280e71671041601284d1140a0a9c8f7881503860ba2073c0e701d7020402f893e81cf08b401b84e508020774266812b0dbe039c5868483140a132c49f40e78cfa196c043907b23a2087c4cb8bcb007e2c3a072c5a1088e0f5c54789c91a3d038631f811b01b2037e2cc8a0c81b30b1402240d781ea0222061c0c301ae1874310814b09d631c40fd8c9681af035c06c8401018619dc2f082850b5a31ec12a80df18a230ec6258c69186e30fc22e826105c20b6c5e78c4302e60e6206fc61f0c3a188406f40d78186178430f889108fa324c06b40d981b2030c2f08c530102187431084ed01cd037e03a89b481b31874310814a81af035c100819281af030c61d81f718bd030e06186751165030e2fe860501b2030c06f83910712035c17882f304ee09bc08c40c3818631340ca40d981c2188430e80d881c3188407d861d09d6052c614812d1781037e05180a10bfa18141c8838919220bcc06b40d980ea252a06bc6750c3e19dc30e862101f634ec0d14081958e020406b803f158a163c06b803f158a460456440818cda035c06c803f158a037c04081c70f321b5c48282c281bf035c01f8ac5055219b404081c710ed036606c851f01ae18745e880010ac903760ac86fc81b3035c01f8ac5219e1e6436b81c521fa0b0c48280d7007e2b1486787990daa1b9c28f80d722a208fc29180011501035e06b8ac501b2021c06e880b23f2047206ec0d7158a03640438acb01ba0c643df906d01be25fa06ec0d7158a036456584d113ce18ac32187bf20da200c04340d99596036406b8c9901ba0c643df8699159216fc4bf40df83860a1a06ecacb158a13444f3862b0c861efc83689f512b6439c65b8ced12f1036606b8ac5000e036406dc4ef1819036603a8aca81af2b2c64c859906321f046538cf30d29033e08484e8805b033c31f802b000e01440168afd0e9e0d9c67d406b80d618f4067c0570089032e2a3854b16c501ae065806b0c722d5c31e89f903ce188c04a8b071326) (ReplayFast.packedGroup 6 0x29e2f28d8d0066033433c832d0ade114a04cc63d06be1e046c98acf02ba19e42f280cb24220d9431e835f01321e0456780a7018200cc0668452819718f41af83650562256468482f91d9a281a057c4310f420202049c6630092024c806850b00fd02b604a80978006197c0dd802d01960b1c0da8c670fd5024e1b180a112ae0614591407f828e111407180ac80c306dc8bb403b80260cbc662401b80fe025c31c803b0cc600fc030801b0b4a02044ff81350cc603ca03fc0970c7201fc27e4063810200fc327810503c90186030803b012e18e403189f70da60da41a4406380fe025c31c84fd012636847f4803b007e198c7ee81d300c6129c2518d85015e206a031cc93218604dc03182ba812701841bb809680ff0bf4030c0970c7200dc03f8bb5010201840d184fc80c3025c31c807f176a27fc60488530076198c04980f706b232fc030811b070609d208dc0370c9e00fc3798c85089e04160e9808107ea3aac00a8d1881ef00dc3278639208e27dc1e44093806e193c31c8bb513fe020401f866301262f241cb81e503a612ac1fa8d19002a045475540f382360f9a03fc09700fe1694037407f812e00dc31c84fd007606844298d851b4200fc33185e520b206e4150810509d203cc226807f003e242a079c1d301f62342062c1d31b7647b40ff8da8815b40b402340798cc603cc4ec403b8a5204ec07b80970c721bfc01f88b3015a17842eb8da103a6058c0d8808f00762e3c03c80c517b2078c0908516807702b42f080970c7214a445981630362023c2f280370c9e05d4498803f0cc604f404084570bde059c090803a82cf122c274416382760ccc0b340ad8a5222cc04b86390dfe09ec0b185db015a0df20b1c0970a5218e4331816309f905d629480970cc62c946238163820a0bf209dc09702c6025c2948663229618e407b86ff007e22cc09d85d7032e05d4053834900f6114c22b8257076a430c0318a7682eb14a4331914b138a05d20cbc529116618e437f8b890bb627148cb417780c60aaa0bac2fd09d23fa20b1c5a520b231e209ec1631c8904ee04b8bbb0bc20a5c1be4135813a1d0207bc0970c7204ec24581db04fe0074248803f0a52059c121824b164a0f9c22b40d18392456c38a870f0d92443415481de812f16b404b802501870bfc0e28008812f06ec04a854b012e005c12485e7005a06dc0d78cbd01a1025e03580e50376152c0e185bf01ee030c04b89b9026903de0dd863513ea0c5c38a870f005a1b1c38d80b72092162419a8cc717b50346413915b018501a62c781ba80ab03b40df404d80d615ca021d165008500d61978055198a00048618c9301ee033401a807d1dd9010e034802580860a7401285628087010c04a404b8b1e11aa021c025005a0cc414e85e50bc216242e18043053605d402c4043853a178402180a30f5e11e402580011cf5012e02180a3053a178402583350baa009401685e50b120d142e1801703761f9402681b30d0e05da025c1971559010e14e85e1002e2f9c1f28aad00960a0410a804300d63382025c02506620a742f08be707ca04f455688d304b2012c6498a930602065c14780d082eb08240ba402d805a2d420bbc02d02ed032e01680ca838b00b41364069805a01a20e0c02d068d019e0168066837f00b44a5415b805a056a045c02d011506ee0168b56836f00b44da41b5805a10120d9c02d057906be0168b68835700b48f041a9805a1bda0cfc02d1195063e01688a2831b00b44334161805a2c7a075c02d154d039601689ac81b700b45af40c3805a274a05ac02d10bd02a62c68080812b00b45ad40758c7a0d7c3a78acf0562198c1978f43002602345d483d3028a051a038c0eb012a014400381cd039e0cdc4cc863d0e9e3334808816080af00b40158b68808b122c001402d80ea06340168071004a011418c87bf20da01d40388999016a03a45d3404580ae01d2016c02d00e2063c0cf863f0152001c06d819f021601c402283190f7e41b4268915b037a111c13280808153011418c80e50102030c05487bf20da46c404440a989a202a44b585bf1495030e02283190f7e41b44cc80e9058606f4061419f80e200b40cf8055008a0c643df876d01ca0004040800309b603d43f8419f80e20c54044418f805a011418c87bf031e0e7c34c800114f9063e038804506321efc836808713320c5407483a681b7005c06d4057802e015a0c6c071002e122c67f8f00829b14bc0a4402d805a01c603880750c7e2d3c58c8017010205345a6416f99ea0754053414d8b4e2f741de40b997f6000a038c071029a18fc0388305017239741fd808109de2ae2038c0b900e2155c15140b9802e166418c87bf031e18fc05c414d8b3218fc0a680b981ea02e20a6c0fb0c7e0c140b7407199520634038859906321efc83681c722b6381c4b783dd1321041e308814c81c3145400140b39132000a038c5570166166403883188167155c0708001020e067c001859906321efc05980170aba02042cc83190cda16f40d588ef0352238a0d5c3190f7e03b40c741a98f7a1ddc7e987bf0e3e220c29781a904e641ca083c0010b320c643df85c1020d067e2cc83190f7e067c000846d0006166418c87bf0eda388441e87f1199626520d4c489099241941d081b4834f068c887911f06ce1e040fc864f080218e4763803f195a)))) (q (q (ReplayFast.packedGroup 6 0x5840288007033e036c075810b025e0ce43bf8181017a006c0394025812a16fc01280e4808702542df804301c9029e70581231b5902760828ecd1035026e03e806502e502660338e9a812f01f40348f711cc613ec7b5407580c201d2049c06500d23d72045ce6d1f8213ec7dc407d80fa3dda040ced500d23b5a03fc07f1d360184752407f80d2018c74f407d9ef613ec732407b8032038203cc045003212d203ac0691ef901ce099800280e310041f8406d88120202035c407010101a6205808080cf1034040406588260202031c41d01010186207808080b7105404040598b2a020202bc59b0101015620b808080a71374040404f88360202026c3ed0101000e28b800280971464001403b8a36000a015c43d000500a60a080028043110c001401d8a6a000a00dc493000500662938002801b007461a400b982e3b546d68e0b1cea3b6c23480c9098e0032000c02100360004005802b0b4a18e4763802b007e002c2d280190052193c04081d323da346201ac64f01cd00a60158639004200a4618402b805600840148731018500ae00c800b0b1200ac2b9910f006a01aa015c02b00520084005803b0c72193c618403b8052008417f402b8032002c2c4802b00d618e401ac249006900ae01580210036198c2d8904b15da061c0bf804d009600ec1ce81c08097002c00c804a809b002c00c82490076012e2d289ff00c63fa201dc0190016162401ac095035200d2015c0290032198c0c2802b007601fc01f824900cd00ee015818500b63ed401486392016066c0e0402b80760614331807f0d1200aa01dc029004200fc17f402b804200a482382fe805300840c1801a80430064005802b005200840fc85a68043002c0108663009200a400c802b0666034c2d34029801616942c48019005600b40db81bb00ae30443cc86d70051008600c802b0016162428f80210b4a025401ac061005900a602a82c28043006431e8021001600ac2d38ec7010213a4255809c804318f47638019005602040e991ed1309006600c863d0c72010c00d40198032006c01d808d065e002c003866300022edc01085b10aea0d8c021807f0b4a178401a83630cc63b1c29d8a7500520ca412284511ab20444086812a80530cbc18d804b04b601f41dc40218016001c00c801b065e198c5db8001007602342e185db006a095410980590412113403e844b01e60ee41528ec70b4a02b200cc0290032013c37f800b000e00b403a804d0a52002c2c48021043a01ec2e1845706de114a027c019005206a4001800b000e00b42c4804e803301d400c8028809719e422687bb04b5006600580070b1200640858a0b1289006600585a50102001c0638ec70332162408582a90096014c00c8a031631014e5018cea8097282c0ce402980ea031c00580950b4a02047638199134225245aa8b1d0033135c1f680139d1a193c74e400b8bca002c001801300360a2400c803f005601441138afd0376025414f874f0a960cd467a818d016a063c1bc84890c66026c39b40198016000c009801b0c7a00a400c804b101a14fc266805301122d3c03280f1144a042a032c10b11d23b4448b405380a6042c5aa85211355014e0e3810b01120aa4068848511cd012e00c8029010e002c001865f0026006c0dd802d00ae06dc025401980160194009801b053e18f457e8019001600a41b28663027e2e2402982b3054a14fc27480c702ae01a4009824d03ae324c61a890a80d320c44d0882d041633aa00cc00b0052004c00d863d06ca198c09f8c8d003100a60148013003618f457e80c70126002c03281cb01023b1c50f89a1105a33ac2ca8a0b0215019600181bb005a02540d4858f009f16f432f8472805300a4016800b012a06dc0d4917700d200b2014c00b0026006c31e880d0a7e13f40e590a122de020429d81a68017004c00d83650c7a198c37f800b091620d4010808f005217940dc8cbf053e03041db812901960c1429f81cb028602047638da7095e0e1400a84670b3616544a74029906a006c01f802b044e01c2010c63d0dfe0d940b74019803200a407f8021112e36ea026c021016a0254505802c8017004c00d863d0bca0134015806d0dfe019429b85dd0132133407c80c10016369c1dd8087021647b4044804f2246239c4a481531289002e3d6800a80cb004c00d863d009a33a43a7807905b60b5c039833f00c901e627e808a80cb004c00d863d00da1d3c026802b1b4e074c19a81db0bba198c06582d700ca01e45ec882b0266042c8f6870a80f302641ec84e880e7004c00d8ce9011501362f2801300360134036c06d00e6420a026c29f0c7a1bfc67a81d51711004e03c808d007617742f285d517120d8c00985270a6e0132009c079007617742ea85e517120ecc1b1829f0b86004c1979059014e01ac07980e305fa0a940b684fd064e02541048096814f249403cc07900d618e412481af014e02dc0ad84ee816f01e40358b910d121772057c17d0101029e2ee80998baa02ba049c343037101e604c80930c3201e405380b7035a032a053c5e5069e1e4c4ae82a1241605b2049c66302b236340538d09175a17942b780b70cc6369c03280cd0aaa011c2a1809281e7038c6a08bcc81c715d42b983631799029e6c6809903e202dc053895d05fa032e0e98856814f27042d880a70066007419181171455) (q (ReplayFast.packedGroup 6 0x5ac04180ad0025000e0008002800b00fc0c889348007003c06180eb001e020427480c3000a0024001802f00660acc1fd8a6701ce12940944009810213a4002800f0046155c06180a1014a336c00d83fd01ce12942558177028602042ab800f01ce0fd412f80f1099a041475582970015000e0028035001e008c2ab80c312b200240eb801f05ea03b4158800d00060ff4049401f801e25640048107010213a400280230aae030c0a28ecd023244ac05180b307fa039c66b809680130204274801f07f60f8407340038102008c2ab83f5001e041c00480c301323aac076806f01960364001402380e6003c06180eb00be2512007c0810056008c167879b0156003c1d480f71b2d003e000802b004644648bd8031005e02840f980a3042202542ec800e8057008c0248023010200d460d8fc716ba024c02082cf0056112440d4003817a000a025c08b009500ae04b802a80930fec1fe80310146047a011c081015e02ac01181a5095e0fec073402380e60004057800501363aac02481bd03a6410c0858023014e1c2c6ec814f1d11012604080af016a002404d8eab00e6000405580051fba215c03785db017200640218049020a0cbc05380b0816b020404d8eab00e6000426680df0e6243140f88eb71c9e02d412f801b01e64724005c1c7001502be03980af013603ec06b8d9701ee03842c780951bc502be2748081810202bc01a40b1801236f405f80dc815f02c405740df83de07c40198d0c8163037c03480b1009e3dba06fc04f00ca3d8a04cc2f505de0ac406f406d814641d2033c067009e01b2033cf8900ce3e3a036c0691f15005603981d3000202dc00a806c800f013c034800680f701ec02780691f5d0156297807680270154009406b81323a8202ac05500d5004e7d080611f25001e00980068017002c00340fd8506001a006c00d0e4103e6006877281ef003441640f3801a0cea078d021000d03b6683800681d720ec00340e5801a244a071c00d134103860068cea81bf00347ef40dd801a2382011c00d0045036e006869081b300345a540d5976a001a069c943000d034610380068197003483140c9a076001a063c53f000d03163258006818718ec00340ab89ca001a053c00d06d5027e0068aa0813b00340ca408f801a2452042c00d1231020e327800680fb003417e403f801a2a5201ac007001a01f476b8085007e005c0e38ceb006901f6003800d010a000401f883b0b4a40840e9860d00fa0cbc36780830bc901f6006807d00462dd2042c0851ef2023c0338f6c811f02147bc805b211e3d82042c4e9001a066400680851eda01f47478935009a20b2042c007086a01f43e989ff118a3dea03ec00d011e0214098812d19623de46ee804101aa039c89584351d9a1d5c03e80a301661f1c8004085800e03f4042409b801a0662042c00d010a023e0cc8e8e810b04b4658879b1bb9010e3e8804281031cfc003407780be253202ec52b211e0ec2023c58f0cb6037201bc2b7000d00d600680fb1a4e3b82006c00d006a001c02382fb2189003600680350112001c023800d01f600dc327803f053a03d40624035800e00d4023c007001a00dc2748109001a011c1d483af013e0592023c00700ee017c02381090109011e00680fb0102376c03b80470002040c2638de103d60172042c00d01f6027c0048d6f072a45ec0fb8331170e36b2040c007006e003407d807700be10944068de3040a07fc6e890c5001101de003804700ee120c01b84cd001a021c24e87750dae0e9c09c882111f101de0068088808f001c0068047125201dc82c85a500bd01de0038047001a01dc07d8987038605c46d64077808e00340768928808f03d40038047001a03ec01f85a520b2074c0a48dac808f011c0034075819e0c32037cefb016e0f12023c06f001b001c0068005008e0e2c13a4047800e003401accad006d00360038037006a12ac272908f001a0c1c85d8449011e45440008aff152e025c012400d808e001c01b803509560cc401f829d0e46037c0064047808e001c01a803709ca423c03a8007006a00dc272908f007e074c00284ab095e1294324809d022601dc7ee4047800e00dc2728035101a02c4023803f03a600540404047800e203401a80b1006e07e431d84e5000a12ac25784a5007e027466d8129008e04540424047800e07ac0e9863b000a011c08786af2276029c0594035800e00d405c80ab006e193c27280011df6039c21a83fd07f6028c0189075013500d6003803709ca02ac0d283fb006902ae003803709ca030c32680d8814f029c81c814d0155030e003803709ca0c0c33c880d065a031c06180a3086a11d40128a970115031e0028151018702b4061806b1f41030e02a80c2815b018c056406b80d63eaa061c1ff0406081478d8ee3215a3d12045c08b0182018c02a8f9909f639a2060c06300aa3e7a045cca500ca022a056c06500d23e5a03ac075015a3dca05dc1c711f902de834894c816b3b4c1008f38815b018c7b6406d9dd23bcc0368eee812b1694003407b9f52019c7de4073807e001a028c10b13be2c82021c435004900b637c815f0a5a14bc09980b2804b011403d4007800e017c0df4007802e001a00dc0a120c1001e07d81ab010e001c275814b178602ec3a58160800f001c01685bd0129001e04480010086009404a85bf01ca) (ReplayFast.packedGroup 5 0x1600b8005000e29c2002c09b000e01fc00480011df601cc00b8007000a03dc0708055009a02a47d94009804a026c003800908ea007423c800f00fe001406d80f7009a00cc7db80631f59003e00380ab15c100260048019001e00ec00880210199003e008802900021502004c045000e182c0008efb018e128c055848f01a618640088667001e10d408e806d0095001e01180d501360024003800115fe00d400f80128013007c02e4007802200341588023002a236400380f9013a336c0bd880e800f0054074800d003e16240088009000e0eec254807301c203442a28236802b007c295801100f2009c01581791d9a00f4437801480570044006802706ba02841588023005605ec016402b803e14ac25d8011001a0ac4013835d1e861e1c85d802f00562342017c011001a0d7405082b1004600b601c82f8804f007c29584b5091e01e40008011023202744378efb002b023400a4013800e004c00240258022009c01240118002005c00680c3005e0064022809b021601dc01f80c700220024257802d0a5a010c01b89350082023a021cecd0312294c01d40418c5e042c19c818a805b030c0638009095e02cc0998ecd006e24d4047802d040244a2008c045003210d40088024807f01dc085802f008a006400f84b3008600d406580670672017c04740358032011400f8c15008201e2017c09b005e015405b8051007d00be0238efb1d4600bc0328e98805f011c77d8ea3005e007c0278ea6805f003403b810b0186031c257804900aa02dc01f8339005e015c01a40499df6423c024806100c63ea2024cfc100d23eca023cefb000a01540238049211e03dc02680591f6501260028efb0091011e0238049803e14ac3b38012808f011c0608fc0808f03040328fa4802311d421a8010808344bc059403780fe35cc0318126806700cc5ee8023003e00da01ac073163100ce5ee809500be1714019808511da01cc0238950806700cc2e28bdd0046007c2c4805f010a01cc4a880350cfe0ce408580e3056202347a18abd017a04cc0928500806b026c0718e9506f6016c176873880672f742e28033008214ac01a808d021500d65ee85c5066a02540398034808302542c48040806b017c042803512a10106039805f12a224cc0678125184500d60fa88ec80672f7404a85c50066017c0424033866a21844a44031858a0032001c0fd000500be0e8800280570b840014023818a000a00fc0830005006e061800c8027015403d400f885a0022003c00700d5003603e80028017002c07d81c3010e01cc04d822903a62e8c6c7888d01c1002e07283a900e6349c2c786fd0a8e05545b840098006))) (q (ReplayFast.packedGroup 3 0xc006400f801e03240c9893680070cd4001810a8017001c0058073134d002e002800a800f002407a8031002200040e380910026163c0e38e070a8e19a42de8c23000e0b0c1df83c30e1e1c5c3668015127a120c24e84cd0192030c51140158fc21e7431680330d02160400b80150906040200bc2ad090e1a4a008c0130036000400780108027071c11e40118022163c0e38e070a8e004c2b08e27077e0f0c2f582c30e2e1b34077849d090e2cbc00ac7e10f3a00cc34085810b0611a40f0816900e1004e3cb87990d9a1b5c6f240118b1e151c0678236801f1334064805280070cbc0014009800a0222003c05700e9) (q (ReplayFast.packedGroup 1 0x4039800716a5000e0028073011203d42928007000641b43b68821057e17e424e84cd0016030c007400b80e62832001c0330c5a1f8434183390016) (ReplayFast.packedGroup 0 0x458d894700e62d3400480bb000a021a000c001000e01cc04f40018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37400 : (runProg 6 (evenMask 217) (s37400,get4 s37400 0) p37400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h14 h20 h26 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h112 h115 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4014 u76 76) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z5479 u107 107),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1818,Z6268,Z1818,Z1818⟩,⟨(R u121 Z2951 121),(R Z7197 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4564 u48 48) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z5590,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,⟨(R Z3232 u64 64),Z7419,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4812 u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5779 u115 115) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2318,Z6892,Z2318,Z2318⟩,⟨Z3527,Z7586,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z742 71),(R Z5254 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1634,Z6056,Z1634,Z1634⟩,⟨Z2634,Z7059,Z2634,Z2634⟩,⟨Z3737,(R Z7764 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4226 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u117 117),(R Z5504 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1846,Z6324,Z1846,Z1846⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7244,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4602 u107 107) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1228 120),(R (R Z5632 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2162 u58 58),(R Z6536 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3326,(R Z7479 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z547,(R Z4843 u76 76),Z547,Z547⟩,⟨Z1490,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1490,Z1490⟩,⟨(R u62 Z2354 62),Z6928,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3579,Z7614,Z3579,Z3579⟩⟩,⟨⟨Z811,(R Z5284 u107 107),Z811,Z811⟩,⟨(R u1 Z1666 1),Z6114,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2704 120),(R Z7077 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3789,(R Z7810 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4356 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5528 u117 117),Z1103,Z1103⟩,⟨(R u102 Z1899 102),(R Z6364 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7293,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4658 u48 48) u112 112) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5680 u48 48) u112 112),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2198,Z6588,Z2198,Z2198⟩,⟨Z3380,Z7506,Z3380,Z3380⟩⟩,⟨⟨Z641,(R Z4877 u76 76),Z641,Z641⟩,⟨Z1569,Z5826,Z1569,Z1569⟩,⟨(R (R Z2452 u107 107) u112 112),Z6955,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3620,(R Z7696 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u26 Z873 26),(R Z5309 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1726,Z6154,Z1726,Z1726⟩,⟨(R u62 Z2790 62),(R Z7097 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3860,(R Z7846 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4422,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u7 Z1132 7),(R Z5561 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6408,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7354 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4774 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5759 u107 107),Z1375,Z1375⟩,⟨Z2262,(R Z6680 u104 104),Z2262,Z2262⟩,⟨Z3452,Z7539,Z3452,Z3452⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5216,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1594,(R Z5855 u115 115),Z1594,Z1594⟩,⟨(R Z2584 u58 58),Z7023,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3689,(R (R Z7743 u28 28) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z921 20),(R Z5439 u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u102 Z1756 102),Z6208,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7134 u28 28),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4023 u48 48) u76 76) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5486,Z1023,Z1023⟩,⟨Z1823,Z6284,Z1823,Z1823⟩,⟨(R u121 Z2955 121),Z7204,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4570 u115 115),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1182,Z5597,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6488,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3254,(R Z7444 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z500,(R (R (R Z4819 u48 48) u76 76) u112 112),Z500,Z500⟩,⟨Z1461,(R Z5785 u117 117),Z1461,Z1461⟩,⟨Z2325,(R Z6896 u104 104),Z2325,Z2325⟩,⟨Z3533,(R Z7591 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z749 71),Z5269,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z6068,Z1640,Z1640⟩,⟨Z2666,(R Z7063 u104 104),Z2666,Z2666⟩,⟨Z3756,(R Z7777 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4319,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5512 u107 107),Z1076,Z1076⟩,⟨(R Z1865 u104 104),Z6334,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z3021 57),(R Z7250 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4627,Z334,Z334⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5637 u48 48) u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2171,(R (R Z6550 u28 28) u104 104),Z2171,Z2171⟩,⟨Z3333,Z7484,Z3333,Z3333⟩⟩,⟨⟨Z553,(R (R Z4859 u76 76) u107 107),Z553,Z553⟩,⟨Z1498,(R (R Z5809 u107 107) u115 115),Z1498,Z1498⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6936 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3594,Z7627,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5293 u48 48) u112 112) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z6120,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2723,Z7082,Z2723,Z2723⟩,⟨Z3806,(R Z7824 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4384,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5544 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u102 Z1957 102),Z6372,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3105,Z7299,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4667 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R (R (R Z5689 u48 48) u112 112) u117 117),Z1353,Z1353⟩,⟨Z2210,Z6604,Z2210,Z2210⟩,⟨Z3386,Z7515,Z3386,Z3386⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1579,(R Z5833 u117 117),Z1579,Z1579⟩,⟨(R u57 Z2512 57),Z6960,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,Z7714,Z3641,Z3641⟩⟩,⟨⟨(R u26 Z882 26),Z5423,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1738 u38 38),Z6168,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2839,Z7104,Z2839,Z2839⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4474,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5566 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6420,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),(R Z7372 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z440,(R Z4778 u76 76),Z440,Z440⟩,⟨Z1384,(R Z5764 u117 117),Z1384,Z1384⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6700,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3469,Z7549,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),Z5221,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,(R (R Z5864 u115 115) u117 117),Z1600,Z1600⟩,⟨Z2590,Z7040,Z2590,Z2590⟩,⟨Z3696,(R Z7747 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z943 u3 3),Z5452,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1765,Z6224,Z1765,Z1765⟩,⟨(R u57 Z2939 57),Z7143,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4030 u76 76) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,(R (R (R Z5490 u48 48) u112 112) u117 117),Z1044,Z1044⟩,⟨Z1829,Z6296,Z1829,Z1829⟩,⟨(R u121 Z2959 121),(R Z7217 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4576 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1194 20),(R Z5613 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 Z2126 121),Z6508,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3259 u128 128),(R Z7449 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4825 u76 76),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1475,(R (R Z5791 u107 107) u115 115),Z1475,Z1475⟩,⟨Z2334,Z6900,Z2334,Z2334⟩,⟨Z3564,(R Z7595 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u14 Z770 14),(R Z5273 u117 117),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1649,(R Z6082 u104 104),Z1649,Z1649⟩,⟨Z2674,Z7069,Z2674,Z2674⟩,⟨Z3776,Z7795,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4332,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1083,(R Z5517 u117 117),Z1083,Z1083⟩,⟨(R (R Z1870 u68 68) u104 104),Z6348,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u57 Z3031 57),Z7263,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4644,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R (R Z5665 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,(R Z6560 u28 28),Z2180,Z2180⟩,⟨Z3351,(R Z7491 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4863 u76 76) u115 115),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u126 Z1541 126),(R Z5816 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u48 48),Z6940,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3610,Z7661,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z5298 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z6132 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,Z7087,Z2738,Z2738⟩,⟨Z3830,Z7828,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4394 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1116,Z1116⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6382 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z3118 u128 128),Z7307,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4704 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1363 u28 28),(R Z5700 u115 115),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R Z6636 u104 104),Z2245,Z2245⟩,⟨Z3425,Z7520,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4890 u76 76) u117 117),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1584,(R (R Z5841 u48 48) u112 112),Z1584,Z1584⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,Z7727,Z3647,Z3647⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5427 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1744 102),Z6180,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2849 u56 56),(R Z7118 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4486 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5571 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6434,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3198 126),Z7398,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4799 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1389,(R (R (R Z5769 u48 48) u112 112) u115 115),Z1389,Z1389⟩,⟨(R (R Z2294 u76 76) u112 112),Z6884,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3503,(R Z7559 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),Z5233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1604,Z6032,Z1604,Z1604⟩,⟨(R Z2608 u118 118),Z7044,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3712,(R Z7751 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R (R Z5466 u48 48) u112 112),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R Z1787 u3 3),Z6240,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u57 Z2943 57),(R Z7163 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4196,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1050,(R Z5495 u117 117),Z1050,Z1050⟩,⟨Z1835,(R Z6310 u28 28),Z1835,Z1835⟩,⟨(R u121 Z2963 121),Z7224,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1217 120),(R (R Z5625 u48 48) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2151,Z6520,Z2151,Z2151⟩,⟨Z3318,Z7465,Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4834 u76 76) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1481,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1481,Z1481⟩,⟨Z2345,(R Z6922 u28 28),Z2345,Z2345⟩,⟨Z3570,Z7605,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z5278 u48 48) u107 107) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R Z1657 u128 128),Z6100,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u20 Z2681 20),Z7073,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3783,(R Z7803 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4343 u48 48) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1097 u30 30),Z5524,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1894 u38 38),Z6356,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3045 121),(R Z7284 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4651 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5671,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z6572,Z2187,Z2187⟩,⟨Z3359,Z7497,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z4871 u76 76) u107 107) u115 115),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1557,(R (R Z5821 u48 48) u112 112),Z1557,Z1557⟩,⟨(R (R Z2448 u107 107) u112 112),Z6947,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3615,(R Z7688 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5303 u115 115) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z6144,Z1706,Z1706⟩,⟨Z2744,Z7092,Z2744,Z2744⟩,⟨Z3841,(R Z7835 u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4406 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5557 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,Z6396,Z1977,Z1977⟩,⟨Z3124,(R Z7322 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z421 65),(R Z4720 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R Z5753 u107 107),Z1369,Z1369⟩,⟨Z2252,(R Z6656 u104 104),Z2252,Z2252⟩,⟨Z3445,(R Z7527 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4900 u76 76) u117 117),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1589,(R (R (R Z5846 u48 48) u112 112) u115 115),Z1589,Z1589⟩,⟨Z2576,Z6988,Z2576,Z2576⟩,⟨Z3663,(R Z7739 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z915 u90 90),Z5433,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1751 102),(R Z6194 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2877 u115 115) u117 117),(R Z7128 u28 28),(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z4498 u117 117),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1163 71),(R Z5580 u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6452,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),Z7409,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4806 u48 48) u76 76) u112 112),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1393,(R Z5774 u115 115),Z1393,Z1393⟩,⟨Z2308,Z6888,Z2308,Z2308⟩,⟨Z3521,(R Z7578 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),Z5248,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6042,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z7054,Z2619,Z2619⟩,⟨Z3718,(R (R Z7759 u28 28) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u20 Z974 20),Z5471,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1813 u107 107),(R Z6254 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2947 57),(R Z7178 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4003 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4015 u76 76) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 (R u4 Z986 4) 20),(R Z5480 u107 107),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1819,Z6272,Z1819,Z1819⟩,⟨(R u121 Z2952 121),Z7198,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4566,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R (R Z5591 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z6472,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3233 u64 64),Z7420,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,(R Z4813 u76 76),Z493,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5781 u115 115),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2320,Z6893,Z2320,Z2320⟩,⟨Z3528,(R Z7588 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z745 71),Z5256,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1635,Z6060,Z1635,Z1635⟩,⟨Z2635,Z7060,Z2635,Z2635⟩,⟨Z3739,(R Z7765 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4227 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1073 u117 117),(R Z5505 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1847,Z6328,Z1847,Z1847⟩,⟨Z3018,Z7245,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4616 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5633 u48 48) u112 112) u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2163,(R Z6540 u28 28),Z2163,Z2163⟩,⟨Z3327,(R Z7480 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4844 u76 76) u115 115),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R (R Z5802 u107 107) u115 115),Z1495,Z1495⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6932,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3589,Z7616,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5285 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z6115,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2706,Z7078,Z2706,Z2706⟩,⟨Z3801,Z7813,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,Z5530,Z1104,Z1104⟩,⟨(R u102 Z1902 102),Z6366,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7294,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4659 u48 48) u112 112) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5685,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2200,Z6592,Z2200,Z2200⟩,⟨Z3382,Z7508,Z3382,Z3382⟩⟩,⟨⟨Z644,(R (R Z4879 u76 76) u117 117),Z644,Z644⟩,⟨Z1574,Z5827,Z1574,Z1574⟩,⟨(R Z2453 u107 107),Z6957,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3632,Z7705,Z3632,Z3632⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5312,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1732,Z6155,Z1732,Z1732⟩,⟨Z2825,Z7100,Z2825,Z2825⟩,⟨Z3861,Z7849,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4442 u48 48) u112 112),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5562 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7355 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4775 u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R Z5761 u48 48) u112 112),Z1376,Z1376⟩,⟨(R Z2264 u48 48),(R Z6684 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3454,(R Z7541 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z705,(R Z5217 u115 115),Z705,Z705⟩,⟨Z1595,(R Z5858 u117 117),Z1595,Z1595⟩,⟨(R Z2585 u58 58),Z7032,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3690,(R Z7744 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u20 Z922 20),Z5441,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1757 102),Z6212,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7135 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4024 u48 48) u76 76) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,Z5487,Z1032,Z1032⟩,⟨(R u4 Z1825 4),Z6288,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2956 121),(R Z7205 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4572 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1183 20),(R (R Z5610 u48 48) u112 112),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2115 121),Z6492,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3255,(R Z7445 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z503,(R Z4820 u76 76),Z503,Z503⟩,⟨(R Z1469 u30 30),Z5788,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2328,Z6897,Z2328,Z2328⟩,⟨Z3534,(R (R Z7592 u28 28) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5270 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,Z6070,Z1643,Z1643⟩,⟨Z2668,Z7064,Z2668,Z2668⟩,⟨Z3757,Z7778,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,Z5513,Z1077,Z1077⟩,⟨(R (R Z1866 u68 68) u104 104),Z6336,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u57 Z3022 57),(R (R Z7252 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4630 u115 115),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5646 u115 115),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2173,(R (R Z6552 u28 28) u104 104),Z2173,Z2173⟩,⟨Z3337,Z7486,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z555 4),(R Z4860 u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,(R (R Z5810 u107 107) u115 115),Z1499,Z1499⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6937,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3595,Z7628,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5294 u48 48) u112 112) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6124,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2729,Z7084,Z2729,Z2729⟩,⟨Z3823,(R Z7825 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4388 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,(R Z5547 u117 117),Z1110,Z1110⟩,⟨(R u102 Z1959 102),Z6374,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3106,Z7300,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4668 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5691 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2212,Z6620,Z2212,Z2212⟩,⟨Z3388,Z7516,Z3388,Z3388⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4887 u48 48) u76 76) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1580,(R Z5834 u117 117),Z1580,Z1580⟩,⟨(R u57 Z2518 57),(R Z6961 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z7715,Z3642,Z3642⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5424 u48 48) u112 112),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1740,Z6172,Z1740,Z1740⟩,⟨Z2840,Z7105,Z2840,Z2840⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5567 u48 48) u112 112) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6424,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3182 62),Z7375,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z4779 u76 76) u115 115),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1385,Z5766,Z1385,Z1385⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6704,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3471,Z7550,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z5225,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1601,(R (R Z5865 u115 115) u117 117),Z1601,Z1601⟩,⟨Z2596,Z7041,Z2596,Z2596⟩,⟨Z3707,(R Z7748 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z964 u84 84),Z5453,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1767,Z6228,Z1767,Z1767⟩,⟨(R u57 Z2940 57),Z7148,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4032 u76 76) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R (R Z5492 u48 48) u112 112),Z1046,Z1046⟩,⟨(R u4 Z1831 4),Z6300,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2960 121),Z7220,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4582,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),Z5615,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z6512,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3260 u128 128),(R Z7450 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4828 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1476,(R (R Z5792 u107 107) u117 117),Z1476,Z1476⟩,⟨Z2336,Z6918,Z2336,Z2336⟩,⟨Z3566,(R Z7596 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z783 u48 48),Z5275,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1654 u128 128),(R Z6084 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u20 Z2675 20),Z7070,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3778,(R Z7798 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4334 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5519,Z1088,Z1088⟩,⟨Z1871,Z6350,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z7270,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4646,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 Z1276 121),(R Z5667 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,(R Z6562 u28 28),Z2183,Z2183⟩,⟨Z3352,Z7494,Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z4864 u76 76) u117 117),Z599,Z599⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5817 u48 48) u112 112),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2427,(R Z6941 u104 104),Z2427,Z2427⟩,⟨Z3611,(R Z7673 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R Z5299 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z6134,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2740,Z7088,Z2740,Z2740⟩,⟨Z3833,Z7830,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4396 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R Z5553 u107 107),Z1119,Z1119⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6384 u104 104),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R Z3119 u128 128),Z7309,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4707 u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1364 u28 28),(R Z5701 u115 115),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2246,Z6638,Z2246,Z2246⟩,⟨Z3427,(R Z7522 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z657 14),(R Z4893 u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1585,(R (R Z5842 u48 48) u112 112),Z1585,Z1585⟩,⟨(R u121 Z2542 121),(R Z6972 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z7734 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5429,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1746,Z6184,Z1746,Z1746⟩,⟨(R Z2850 u56 56),Z7124,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4488 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5573 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6440,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),Z7400,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4800 u76 76),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1390,(R (R (R Z5770 u48 48) u112 112) u117 117),Z1390,Z1390⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,⟨Z3505,Z7561,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),Z5237,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1605,Z6036,Z1605,Z1605⟩,⟨(R Z2611 u118 118),(R Z7048 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3713,(R Z7752 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z969 u115 115),Z5467,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1788 u3 3),Z6244,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u57 Z2944 57),Z7167,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4216,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1051,Z5498,Z1051,Z1051⟩,⟨(R u4 Z1836 4),(R Z6312 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2964 121),Z7225,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,(R Z5627 u115 115),Z1222,Z1222⟩,⟨(R Z2157 u58 58),Z6524,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3319,(R Z7469 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4837 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1484,(R (R (R (R Z5797 u48 48) u107 107) u112 112) u115 115),Z1484,Z1484⟩,⟨Z2346,Z6924,Z2346,Z2346⟩,⟨Z3572,(R Z7607 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5279 u107 107),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R Z1658 u128 128),Z6104,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u20 Z2682 20),Z7074,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3784,Z7806,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4344 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z5525 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1895 u38 38),Z6358,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z3048 121),(R Z7285 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4652 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u90 90),(R (R (R Z5673 u48 48) u107 107) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2188,Z6576,Z2188,Z2188⟩,⟨Z3372,Z7499,Z3372,Z3372⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1560,(R (R Z5822 u48 48) u112 112),Z1560,Z1560⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6949 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3616,(R (R Z7692 u28 28) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z859,(R Z5305 u115 115),Z859,Z859⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨Z2745,Z7093,Z2745,Z2745⟩,⟨Z3854,Z7838,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),(R Z4407 u117 117),(R u20 (R u4 Z155 4) 20),(R u20 (R u4 Z155 4) 20)⟩,⟨(R Z1127 u118 118),(R Z5558 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),Z6400,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7325,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4732,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1372,Z1372⟩,⟨Z2256,Z6664,Z2256,Z2256⟩,⟨Z3446,(R Z7528 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5210,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1590,(R (R (R Z5848 u48 48) u112 112) u117 117),Z1590,Z1590⟩,⟨Z2579,(R Z6994 u28 28),Z2579,Z2579⟩,⟨Z3665,(R Z7740 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5435,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1752,(R Z6196 u28 28),Z1752,Z1752⟩,⟨(R u120 Z2911 120),(R Z7130 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4506,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1165 71),(R Z5582 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6456 u28 28),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7412,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4807 u76 76),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1427,(R Z5775 u117 117),Z1427,Z1427⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,⟨Z3522,Z7581,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z736 71),(R Z5249 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6044,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z7055,Z2620,Z2620⟩,⟨Z3729,(R (R Z7760 u28 28) u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z6256 u28 28),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7188,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4020 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z5481 u48 48) u112 112),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1820,(R Z6276 u104 104),Z1820,Z1820⟩,⟨(R u121 Z2953 121),Z7200,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4567,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5593 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z6476 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3234 u64 64),Z7421,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z494,(R Z4814 u76 76),Z494,Z494⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5782 u115 115),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2321,Z6894,Z2321,Z2321⟩,⟨Z3530,(R Z7589 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z746 71),Z5257,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R Z6062 u28 28),Z1637,Z1637⟩,⟨Z2637,Z7061,Z2637,Z2637⟩,⟨Z3741,(R Z7766 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4239 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u117 117),Z5508,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1852,(R Z6330 u104 104),Z1852,Z1852⟩,⟨(R u57 Z3019 57),Z7246,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4623 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R (R Z5634 u48 48) u112 112) u117 117),Z1235,Z1235⟩,⟨Z2164,(R Z6544 u28 28),Z2164,Z2164⟩,⟨Z3328,(R Z7481 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z550,(R (R Z4845 u76 76) u117 117),Z550,Z550⟩,⟨Z1496,(R (R Z5803 u107 107) u117 117),Z1496,Z1496⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6933,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3591,(R Z7623 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),(R Z5288 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),Z6116,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2709 120),Z7080,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3803,Z7815,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4372,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z5531,Z1105,Z1105⟩,⟨(R Z1923 u117 117),Z6368,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7295,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4660 u48 48) u112 112) u117 117),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1341,(R (R Z5687 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2204,Z6596,Z2204,Z2204⟩,⟨Z3384,(R Z7512 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4883 u48 48) u76 76) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1577,(R (R Z5828 u115 115) u117 117),Z1577,Z1577⟩,⟨Z2507,Z6958,Z2507,Z2507⟩,⟨Z3633,(R Z7707 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z877 20),Z5419,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1734 u38 38),Z6158,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2836,Z7101,Z2836,Z2836⟩,⟨Z3862,Z7850,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4443 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5564,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z6412 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7357 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4776 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,Z5762,Z1377,Z1377⟩,⟨Z2282,(R Z6688 u104 104),Z2282,Z2282⟩,⟨Z3456,(R Z7547 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R Z5218 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1597,(R Z5859 u117 117),Z1597,Z1597⟩,⟨(R Z2586 u58 58),Z7037,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3691,(R Z7745 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z924 20),Z5444,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1758,(R Z6216 u104 104),Z1758,Z1758⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7136 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z5488 u48 48) u112 112),Z1038,Z1038⟩,⟨(R u4 Z1827 4),Z6292,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2957 121),Z7211,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4574 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1187 20),Z5611,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2117 121),(R Z6496 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,(R Z7446 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4821 u76 76) u115 115),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1470 u30 30),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2330,Z6898,Z2330,Z2330⟩,⟨Z3550,(R Z7593 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z754,Z5271,Z754,Z754⟩,⟨Z1644,Z6076,Z1644,Z1644⟩,⟨Z2669,Z7067,Z2669,Z2669⟩,⟨Z3763,Z7779,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4330,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R (R Z5514 u48 48) u112 112),Z1079,Z1079⟩,⟨(R (R Z1867 u68 68) u104 104),Z6340,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u57 Z3029 57),(R Z7253 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4635 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5649 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2175,(R Z6554 u28 28),Z2175,Z2175⟩,⟨Z3339,Z7489,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u126 Z1530 126),(R (R Z5812 u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z6938,Z2401,Z2401⟩,⟨Z3596,(R Z7633 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5296 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z6128,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2732,(R Z7085 u28 28),Z2732,Z2732⟩,⟨Z3824,(R Z7826 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4390,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z5550,Z1113,Z1113⟩,⟨(R u102 Z1968 102),Z6376,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3107,(R Z7302 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4670 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1359,(R (R Z5692 u48 48) u112 112),Z1359,Z1359⟩,⟨Z2242,Z6628,Z2242,Z2242⟩,⟨Z3390,(R Z7517 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z651,(R (R (R Z4888 u48 48) u76 76) u112 112),Z651,Z651⟩,⟨Z1581,(R (R (R Z5838 u48 48) u112 112) u115 115),Z1581,Z1581⟩,⟨(R u57 Z2521 57),Z6962,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,Z7716,Z3644,Z3644⟩⟩,⟨⟨Z897,Z5425,Z897,Z897⟩,⟨Z1741,Z6176,Z1741,Z1741⟩,⟨Z2842,Z7112,Z2842,Z2842⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5568 u48 48) u112 112) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6428,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3191 62),(R Z7390 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4780 u76 76) u117 117),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1386,Z5767,Z1386,Z1386⟩,⟨(R (R Z2292 u76 76) u107 107),Z6708,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3472,(R Z7557 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5228 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1602,(R Z5871 u117 117),Z1602,Z1602⟩,⟨Z2602,Z7042,Z2602,Z2602⟩,⟨Z3708,(R (R Z7749 u28 28) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5464 u107 107),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1773,Z6232,Z1773,Z1773⟩,⟨(R u57 Z2941 57),Z7154,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4035 u76 76) u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1047,(R (R Z5493 u48 48) u112 112),Z1047,Z1047⟩,⟨(R u4 Z1833 4),Z6304,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2961 121),(R Z7222 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4584,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1210,Z1210⟩,⟨(R Z2131 u107 107),(R Z6516 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3261 u128 128),Z7457,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z531,(R (R (R Z4831 u48 48) u76 76) u112 112),Z531,Z531⟩,⟨Z1478,(R Z5794 u107 107),Z1478,Z1478⟩,⟨Z2342,Z6919,Z2342,Z2342⟩,⟨Z3568,Z7602,Z3568,Z3568⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5276,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R Z1655 u128 128),Z6090,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u20 Z2676 20),Z7071,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3780,Z7799,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4336 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1092,Z5520,Z1092,Z1092⟩,⟨Z1888,Z6352,Z1888,Z1888⟩,⟨(R u57 Z3033 57),Z7274,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4648,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u121 Z1277 121),(R Z5668 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,(R Z6564 u28 28),Z2185,Z2185⟩,⟨Z3353,Z7495,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1553,(R (R (R Z5818 u48 48) u112 112) u115 115),Z1553,Z1553⟩,⟨Z2441,Z6942,Z2441,Z2441⟩,⟨Z3613,Z7674,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z6136,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2741,(R Z7090 u104 104),Z2741,Z2741⟩,⟨Z3835,Z7831,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4399,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z5554 u107 107) u115 115),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6386,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z3120 u128 128),(R Z7310 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4716 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R Z5703 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,Z6644,Z2250,Z2250⟩,⟨Z3430,(R Z7524 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z4894 u76 76) u115 115) u117 117),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1586,(R (R (R (R Z5843 u48 48) u112 112) u115 115) u117 117),Z1586,Z1586⟩,⟨(R (R Z2556 u115 115) u117 117),Z6976,(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3651,(R (R Z7736 u28 28) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z913 u84 84),Z5430,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1749 102),Z6188,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2859 120),Z7125,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3876⟩⟩,⟨⟨⟨Z247,Z4490,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5577 u115 115) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6444,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3205 126),(R Z7401 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4803 u76 76),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1391,(R (R Z5772 u48 48) u112 112),Z1391,Z1391⟩,⟨Z2299,Z6886,Z2299,Z2299⟩,⟨Z3512,Z7562,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5240 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z6038,Z1606,Z1606⟩,⟨(R Z2612 u118 118),Z7049,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3715,(R Z7753 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u20 Z971 20),(R Z5468 u115 115),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1790 u3 3),Z6248,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u57 Z2945 57),Z7168,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4220 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,(R Z5501 u115 115),Z1054,Z1054⟩,⟨(R u4 Z1837 4),Z6316,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7232,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1223 120),(R Z5628 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2159 u58 58),Z6532,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3321,Z7470,Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4839 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1485,(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),Z1485,Z1485⟩,⟨Z2347,Z6925,Z2347,Z2347⟩,⟨Z3574,Z7608,Z3574,Z3574⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5280 u107 107) u115 115),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1659,Z6108,Z1659,Z1659⟩,⟨(R u20 Z2686 20),Z7075,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3786,(R Z7808 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4350 u115 115),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1101 u30 30),Z5526,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1897,Z6360,Z1897,Z1897⟩,⟨(R u121 Z3057 121),Z7287,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4654 u48 48) u112 112) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5674 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2194,Z6580,Z2194,Z2194⟩,⟨Z3373,Z7501,Z3373,Z3373⟩⟩,⟨⟨Z612,(R (R Z4875 u76 76) u107 107),Z612,Z612⟩,⟨Z1566,(R Z5823 u115 115),Z1566,Z1566⟩,⟨(R (R Z2450 u107 107) u112 112),Z6952,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3617,(R Z7693 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z864,(R Z5306 u115 115),Z864,Z864⟩,⟨Z1715,(R Z6150 u104 104),Z1715,Z1715⟩,⟨(R u62 Z2777 62),Z7095,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3858,(R Z7843 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),(R Z4408 u117 117),(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨(R Z1128 u118 118),(R (R Z5559 u48 48) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),Z6404,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7326,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4769 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5755 u107 107),Z1373,Z1373⟩,⟨Z2257,Z6672,Z2257,Z2257⟩,⟨Z3447,(R Z7529 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z5212,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1591,(R (R (R Z5849 u48 48) u112 112) u117 117),Z1591,Z1591⟩,⟨(R Z2581 u58 58),(R (R Z6996 u28 28) u104 104),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3668,(R Z7741 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z917,(R (R Z5436 u48 48) u112 112),Z917,Z917⟩,⟨Z1754,Z6200,Z1754,Z1754⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z7132 u28 28) u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,Z3880⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z4556 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1167 71),(R Z5583 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6460,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3211,(R Z7413 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4808 u76 76) u115 115),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5777,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2313,Z6890,Z2313,Z2313⟩,⟨Z3524,(R Z7583 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),Z5250,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6048,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7056,Z2623,Z2623⟩,⟨Z3733,(R (R Z7761 u28 28) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z977 20),(R (R Z5476 u107 107) u115 115),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6260,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u121 Z2949 121),Z7189,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4022 u48 48) u76 76) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5484 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u4 Z1822 4),Z6280,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2954 121),Z7202,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4568,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5596,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z6484,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3237,Z7442,Z3237,Z3237⟩⟩,⟨⟨Z497,(R Z4818 u76 76),Z497,Z497⟩,⟨Z1447,(R Z5784 u117 117),Z1447,Z1447⟩,⟨Z2322,Z6895,Z2322,Z2322⟩,⟨Z3531,(R Z7590 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z5268 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,(R Z6064 u28 28),Z1638,Z1638⟩,⟨Z2639,Z7062,Z2639,Z2639⟩,⟨Z3754,(R Z7768 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4316,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u117 117),Z5509,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1858,(R Z6332 u104 104),Z1858,Z1858⟩,⟨(R u57 Z3020 57),(R Z7249 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4624 u48 48) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5636 u48 48) u112 112),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2166,(R Z6548 u28 28),Z2166,Z2166⟩,⟨Z3331,Z7483,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z551 4),(R Z4847 u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1497,(R (R (R Z5807 u107 107) u115 115) u117 117),Z1497,Z1497⟩,⟨(R u126 Z2380 126),Z6934,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3593,(R Z7625 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5292 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z6118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2716 u84 84) u115 115),Z7081,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3805,(R Z7823 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4376,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,Z5543,Z1107,Z1107⟩,⟨(R u102 Z1955 102),Z6370,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7297 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4666 u48 48) u112 112),Z387,Z387⟩,⟨Z1352,(R (R (R Z5688 u48 48) u112 112) u115 115),Z1352,Z1352⟩,⟨Z2207,Z6600,Z2207,Z2207⟩,⟨Z3385,Z7513,Z3385,Z3385⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4884 u48 48) u76 76) u112 112) u115 115),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1578,(R Z5831 u115 115),Z1578,Z1578⟩,⟨(R u57 Z2509 57),Z6959,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z7708,Z3635,Z3635⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5422 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1735 u38 38),Z6160,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2837,Z7103,Z2837,Z2837⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4464,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5565,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6416,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7358 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z436,(R (R (R Z4777 u48 48) u76 76) u112 112),Z436,Z436⟩,⟨Z1379,(R Z5763 u115 115),Z1379,Z1379⟩,⟨(R (R Z2289 u107 107) u112 112),Z6695,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3458,Z7548,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),Z5220,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1598,Z5862,Z1598,Z1598⟩,⟨Z2589,Z7038,Z2589,Z2589⟩,⟨Z3694,(R Z7746 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5447 u48 48) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1762,Z6220,Z1762,Z1762⟩,⟨(R u57 Z2938 57),Z7141,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4028 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1041,(R (R (R Z5489 u48 48) u112 112) u115 115),Z1041,Z1041⟩,⟨(R u4 Z1828 4),Z6294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2958 121),Z7216,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4575 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1193 20),(R Z5612 u115 115),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2119 121),Z6500,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3258 u128 128),(R (R Z7448 u28 28) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4822 u76 76) u117 117),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1472 u30 30),(R Z5790 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,Z6899,Z2332,Z2332⟩,⟨Z3563,(R Z7594 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z758,(R Z5272 u115 115),Z758,Z758⟩,⟨Z1646,Z6080,Z1646,Z1646⟩,⟨(R u20 Z2670 20),Z7068,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3775,(R Z7787 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R Z5516 u115 115),Z1082,Z1082⟩,⟨(R (R Z1869 u68 68) u104 104),Z6344,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u57 Z3030 57),(R Z7254 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4636 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5652,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,(R Z6556 u28 28),Z2177,Z2177⟩,⟨Z3341,Z7490,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z561 4),(R Z4862 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u126 Z1535 126),(R (R Z5813 u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z6939,Z2413,Z2413⟩,⟨Z3609,Z7639,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5297 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z6130 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z7086,Z2735,Z2735⟩,⟨Z3825,Z7827,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4392,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5551 u107 107),Z1114,Z1114⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6380,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z3117,Z7303,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4671 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1360,Z5696,Z1360,Z1360⟩,⟨Z2244,Z6632,Z2244,Z2244⟩,⟨Z3422,Z7518,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4889 u76 76) u115 115),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1583,(R (R (R Z5839 u48 48) u112 112) u117 117),Z1583,Z1583⟩,⟨(R u57 Z2522 57),Z6964,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3645,(R Z7723 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z909,(R Z5426 u115 115),Z909,Z909⟩,⟨(R u102 Z1743 102),Z6178,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2848 u56 56),Z7114,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4484,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5570 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6432 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7393,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4783 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1388,(R (R Z5768 u48 48) u112 112),Z1388,Z1388⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6712,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3501,(R Z7558 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z5231 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1603,Z6030,Z1603,Z1603⟩,⟨(R Z2607 u118 118),(R Z7043 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3710,(R Z7750 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5465,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1779,Z6236,Z1779,Z1779⟩,⟨(R u57 Z2942 57),Z7156,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4036 u76 76) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1049,(R Z5494 u115 115),Z1049,Z1049⟩,⟨(R u4 Z1834 4),Z6308,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4592 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),(R (R Z5621 u107 107) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z6518,Z2136,Z2136⟩,⟨Z3317,Z7459,Z3317,Z3317⟩⟩,⟨⟨(R Z540 u76 76),(R Z4832 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1479,(R Z5795 u107 107),Z1479,Z1479⟩,⟨Z2344,Z6920,Z2344,Z2344⟩,⟨Z3569,Z7603,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z5277 u107 107),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R Z1656 u128 128),Z6092,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2680,(R Z7072 u28 28),Z2680,Z2680⟩,⟨Z3782,Z7801,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4342 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1095,(R Z5523 u107 107),Z1095,Z1095⟩,⟨(R Z1893 u38 38),Z6354,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3034 57),Z7276,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4650 u48 48) u112 112),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 Z1279 121),Z5670,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,(R Z6568 u28 28),Z2186,Z2186⟩,⟨Z3355,(R Z7496 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4870 u76 76) u107 107),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1554,(R (R (R Z5819 u48 48) u112 112) u117 117),Z1554,Z1554⟩,⟨Z2443,Z6946,Z2443,Z2443⟩,⟨Z3614,Z7683,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z854 65),Z5302,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z6138,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2743,Z7091,Z2743,Z2743⟩,⟨Z3837,Z7832,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4404 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5555 u107 107) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6392,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R Z3123 u128 128),Z7320,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4718 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,Z5707,Z1368,Z1368⟩,⟨Z2251,Z6652,Z2251,Z2251⟩,⟨Z3443,(R (R Z7526 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4899 u76 76) u117 117),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1588,(R (R (R Z5845 u48 48) u112 112) u115 115),Z1588,Z1588⟩,⟨Z2560,Z6978,Z2560,Z2560⟩,⟨Z3661,(R Z7737 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5431,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1750 102),Z6192,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 Z2860 120),Z7126,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3877⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4494 u115 115),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1161 71),(R Z5579 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6448,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3206 126),Z7407,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4804 u76 76) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1392,(R (R Z5773 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2304,Z6887,Z2304,Z2304⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z5241,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z6040,Z1614,Z1614⟩,⟨Z2616,Z7051,Z2616,Z2616⟩,⟨Z3716,(R (R Z7754 u28 28) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z5469 u117 117),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R Z1791 u3 3),Z6252,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u57 Z2946 57),Z7175,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R Z5502 u115 115),Z1070,Z1070⟩,⟨(R u4 Z1838 4),Z6318,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7241,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4598 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),Z5631,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2161 u58 58),(R Z6534 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3323,Z7472,Z3323,Z3323⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4842 u48 48) u76 76) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1487,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1487,Z1487⟩,⟨Z2348,(R Z6927 u104 104),Z2348,Z2348⟩,⟨Z3575,(R Z7613 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5283 u107 107),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R u1 Z1663 1),Z6112,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2703 120),Z7076,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3787,(R Z7809 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4354 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),(R Z5527 u115 115),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z1898 102),(R Z6362 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z3071,Z7290,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4655 u48 48) u112 112) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5675 u107 107) u115 115),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z6584 u104 104),Z2196,Z2196⟩,⟨Z3375,(R Z7502 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z625,(R (R (R Z4876 u48 48) u76 76) u112 112),Z625,Z625⟩,⟨Z1568,(R Z5824 u117 117),Z1568,Z1568⟩,⟨(R Z2451 u112 112),Z6953,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3619,(R Z7695 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z5308 u117 117),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1720,(R Z6152 u104 104),Z1720,Z1720⟩,⟨(R u62 Z2781 62),Z7096,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,(R Z7844 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z4416,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1129,Z5560,Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6406,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7337,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4770 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R (R Z5757 u107 107) u117 117),Z1374,Z1374⟩,⟨Z2258,(R Z6674 u104 104),Z2258,Z2258⟩,⟨Z3451,(R Z7530 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5215 u48 48) u112 112),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1592,(R (R Z5852 u48 48) u112 112),Z1592,Z1592⟩,⟨(R Z2582 u58 58),(R Z7000 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3670,(R Z7742 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u20 Z919 20),(R Z5438 u115 115),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u102 Z1755 102),Z6204,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7133 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z3881⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z4562 u48 48) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1169 71),Z5586,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6464,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3231,(R Z7418 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4809 u76 76) u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5778,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2316,(R Z6891 u28 28),Z2316,Z2316⟩,⟨Z3525,Z7584,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5251 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1633,Z6052,Z1633,Z1633⟩,⟨Z2632,(R Z7058 u28 28),Z2632,Z2632⟩,⟨Z3735,(R Z7763 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u20 (R u4 Z980 4) 20),(R (R Z5477 u107 107) u117 117),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6264,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u121 Z2950 121),(R Z7192 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4012 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37400 ok37400)
