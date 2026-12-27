import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s32677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353654517800) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 9372062976718496792620) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 1130488178931875862) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 675616913140924428) (lf 1007707) (lf 1007707))) (node (node (lf 110511187435657) (lf 13691347020) (lf 110511187435657) (lf 110511187435657)) (node (lf 11215908654132681342992) (lf 15301640250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066955) (lf 137999849750566) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 855785094202769428) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148511) (lf 13691076684) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906676933) (lf 134702925807678) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 101165405175834) (lf 3506491) (lf 3506491))) (node (node (lf 6375596059) (lf 1117004865827602472) (lf 6375596059) (lf 6375596059)) (node (lf 13490512067) (lf 1130488177992351752) (lf 13490512067) (lf 13490512067)) (node (lf 16040911055) (lf 7305604282303086018568) (lf 16040911055) (lf 16040911055)) (node (lf 3457387) (lf 91265371340838) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597573) (lf 100064886734902) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 109963377180726) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553310987325458780586000) (lf 1130514567211335702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007261) (lf 828755799320117260) (lf 2007261) (lf 2007261))) (node (node (lf 3020038157) (lf 15301959780) (lf 3020038157) (lf 3020038157)) (node (lf 34638307680295) (lf 1144050653250650170) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853197) (lf 1130525563401519142) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 6272586621870053474326) (lf 3227927) (lf 3227927))) (node (node (lf 10000416900) (lf 126454038577176) (lf 10000416900) (lf 10000416900)) (node (lf 21475369022) (lf 9372062994310682837068) (lf 21475369022) (lf 21475369022)) (node (lf 16577781959) (lf 1130525565549002822) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 765702102512386084) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 125351439925288) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 134699301863432) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 747672310303211528) (lf 811059) (lf 811059)) (node (lf 3506553) (lf 108857557303344) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 1105978) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 8412697182392592056374) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577716423) (lf 1130507970409906202) (lf 16577716423) (lf 16577716423)) (node (lf 140204310257855) (lf 6124994653782087483412) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 647199) (lf 119856096428122) (lf 647199) (lf 647199)) (node (lf 100617327796375) (lf 9150566950839874437184) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070927) (lf 134702925594672) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 82469278056470) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346057) (lf 1116987273641295912) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161584323) (lf 15435907174) (lf 14161584323) (lf 14161584323)) (node (lf 61030211084363) (lf 6051162634893771505672) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178841) (lf 7453340379872779288612) (lf 3178841) (lf 3178841))) (node (node (lf 6778298403) (lf 981879282807029804) (lf 6778298403) (lf 6778298403)) (node (lf 120410282221763) (lf 1130507969470382092) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 101164197281800) (lf 1859763) (lf 1859763)) (node (lf 3506559) (lf 891820484265033796) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1105927) (lf 12886040640) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 1026926274868150330) (lf 4228243495) (lf 4228243495)) (node (lf 1549304248486395928) (lf 1103486373316771876) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3162371) (lf 7305649324896429572116) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 136348770959466) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261784) (lf 125357748158536) (lf 136352328261784) (lf 136352328261784)) (node (lf 7181475939) (lf 134703463465030) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 6272640667264605274138) (lf 3309873) (lf 3309873))) (node (node (lf 6107127827) (lf 7114014760) (lf 6107127827) (lf 6107127827)) (node (lf 125907840311491) (lf 1144034160576118874) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693613) (lf 7305577260705321746440) (lf 7315693613) (lf 7315693613)) (node (lf 3440993) (lf 909818389160394790) (lf 3440993) (lf 3440993))) (node (node (lf 30239724216359) (lf 125355869110316) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871749) (lf 137998641790996) (lf 130305886871749) (lf 130305886871749)) (node (lf 2089207) (lf 5682263784414951669772) (lf 2089207) (lf 2089207)) (lf 94560953106443)))) (node (node (node (node (lf 548869) (lf 136348502523944) (lf 548869) (lf 548869)) (node (lf 1333091880732508196) (lf 981884780365168694) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731143) (lf 1130494776001740822) (lf 7449731143) (lf 7449731143)) (node (lf 1007725) (lf 6051225687487578062860) (lf 1007725) (lf 1007725))) (node (node (lf 900803497552822404) (lf 1117004865827602439) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 450611) (lf 17046683706) (lf 450611) (lf 450611)) (node (lf 9224371956933029675162) (lf 1103486373450989606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 855765298966937620) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 83569997725720) (lf 14161207443) (lf 14161207443)) (node (lf 96114251522628260181950494) (lf 8412697194487219961932) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1892455) (lf 1130512371275055172) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 855768597501820954) (lf 3309887) (lf 3309887))) (node (node (lf 12953264273) (lf 15435874344) (lf 12953264273) (lf 12953264273)) (node (lf 15503843527) (lf 1130494775062216712) (lf 15503843527) (lf 15503843527)) (node (lf 140203773452495) (lf 738665108900970504) (lf 140203773452495) (lf 140203773452495)) (node (lf 3285391) (lf 7305793452179133595690) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 12214919222) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 8265060179407863906358) (lf 1417261) (lf 1417261)) (node (lf 12396644407632368042000) (lf 1103503964563554326) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1810621) (lf 76971183046668) (lf 1810621) (lf 1810621))) (node (node (lf 112711552835717) (lf 1106026) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 9150503900445091135552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 1130507971483648042) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408153) (lf 8191048005539336503318) (lf 3408153) (lf 3408153))) (node (node (lf 84022336846697872777953286) (lf 8412697165899917639704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17248559295) (lf 14630600794) (lf 17248559295) (lf 17248559295)) (node (lf 9076870067985174806694) (lf 134703731114058) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 909817289648767012) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 139646433312808) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 1130525561388253192) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 7231889363602151653384) (lf 2056437) (lf 2056437)) (node (lf 3375485) (lf 909834889216999492) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 123154362794042) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 9371927874227233570870) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135254830104774) (lf 137999044706330) (lf 135254830104774) (lf 135254830104774)) (node (lf 9445881521099733975230) (lf 7010438369321756573716) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1187975) (lf 1035951068658057312) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 9150611986836148224064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621479630) (lf 134703730999344) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326247) (lf 7453367393773962166294) (lf 3326247) (lf 3326247))) (node (node (lf 10268893333) (lf 12214255656) (lf 10268893333) (lf 10268893333)) (node (lf 15235342531) (lf 17046683754) (lf 15235342531) (lf 15235342531)) (node (lf 59930564976683) (lf 828739306377019400) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359067) (lf 891802891542118436) (lf 3359067) (lf 3359067))) (node (node (lf 6778331173) (lf 8043645201829859950636) (lf 6778331173) (lf 6778331173)) (node (lf 981896882577490058) (lf 134699570364428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007269) (lf 7453367386077380771848) (lf 2007269) (lf 2007269)) (node (lf 100064618266635) (lf 8191264204709729747014) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 581639) (lf 105560230330379) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 13422362682) (lf 12819226795) (lf 12819226795)) (node (lf 52233044189211) (lf 1130512369127571492) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 8191093040436098662420) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 83566776352792) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957843482) (lf 981894677043822664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789603) (lf 16443179088) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 747682206444732442) (lf 3424565) (lf 3424565))) (node (node (lf 10403070090) (lf 981890277923356712) (lf 10403070090) (lf 10403070090)) (node (lf 1026932878649893058) (lf 1117015860944126048) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1941677) (lf 6051207670890045292552) (lf 1941677) (lf 1941677)) (node (lf 3391845) (lf 891813892429758502) (lf 3391845) (lf 3391845))) (node (node (lf 88858040197222780681601030) (lf 139649520484396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 1130507970007253012) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023607) (lf 666609713886167052) (lf 2023607) (lf 2023607)) (lf 100064886702120)))) (node (node (node (node (lf 286739) (lf 94567328596012) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 1144014369366425654) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 137998776008726) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 7453178237092054122508) (lf 2056429) (lf 2056429))) (node (node (lf 221195) (lf 14630871130) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 119853881704506) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 1130512369261789222) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 882786896731209748) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 864774698452910104) (lf 1220629) (lf 1220629)) (node (lf 140200551833775) (lf 8412724216084984234060) (lf 140200551833775) (lf 140200551833775)) (node (lf 13208400242012121219110) (lf 134703328460868) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440961) (lf 747687701318516772) (lf 3440961) (lf 3440961))) (node (node (lf 12886147216) (lf 1008926169741606952) (lf 12886147216) (lf 12886147216)) (node (lf 48933166964805) (lf 134702523547656) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105583) (lf 738665111048454152) (lf 2105583) (lf 2105583)) (node (lf 3391859) (lf 111063023042608) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597587) (lf 1008906381418037302) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 119858981978166) (lf 24741897609229) (lf 24741897609229)) (node (lf 1522266157645053970) (lf 1130493676758532122) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 69826975096895) (lf 891813890684928012) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 918828891648401546) (lf 16644104312) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107957911) (lf 126456722931776) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913153249393756454942) (lf 1130514568553513002) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 7305649325995941199894) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856606773254) (lf 864785690750451752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 16442392656) (lf 2040039) (lf 2040039)) (node (lf 3342667) (lf 882806693040783396) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 100067101294636) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1130484879725854732) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 882780298319101960) (lf 2056439) (lf 2056439)) (node (lf 3473789) (lf 108863999901766) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221568645) (lf 7114014731) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1026920777712959542) (lf 1433647) (lf 1433647)) (node (lf 135254830006422) (lf 1103473179177041956) (lf 135254830006422) (lf 135254830006422)) (node (lf 17249067233) (lf 828747003763834900) (lf 17249067233) (lf 17249067233))) (node (node (lf 1695883) (lf 1144037459110920203) (lf 1695883) (lf 1695883)) (node (lf 106115288719513) (lf 9372062987713613070400) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457348696) (lf 16442392624) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195179) (lf 891795195497594902) (lf 3195179) (lf 3195179))) (node (node (lf 12416393367) (lf 100062672109608) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 9150593986731289870426) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609002) (lf 630578720528236552) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490139) (lf 90165859713060) (lf 3490139) (lf 3490139))) (node (node (lf 125905692565667) (lf 9150485875051465343020) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132727140427) (lf 1103464382010146836) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121147447) (lf 891787498379329544) (lf 8121147447) (lf 8121147447)) (node (lf 819738704125280280) (lf 122052099637328) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1630343) (lf 13422878792) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 1144024264971190330) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 137999715794980) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 7305658332095684329492) (lf 3326211) (lf 3326211))) (node (node (lf 1543675923) (lf 1026904284635398168) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 9150593976835685220424) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 138003608961118) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 7453250302382673575962) (lf 3359031) (lf 3359031))) (node (node (lf 119857170497674) (lf 1144019866924613672) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026932878448541828) (lf 1144039658134257764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 7010438362724686807048) (lf 1957999) (lf 1957999)) (node (lf 3539301) (lf 999900283486847014) (lf 3539301) (lf 3539301))) (node (node (lf 88859811120685952352403462) (lf 8412724198492798189612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464460) (lf 1103490770289606676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 206716307161176) (lf 7305577262904345001996) (lf 206716307161176) (lf 206716307161176)) (lf 109960223064104)))) (node (node (node (node (lf 1106053) (lf 1026915282100977708) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 864791191127326774) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523156041) (lf 1130507970141470742) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105581) (lf 7305649320498383061004) (lf 2105581) (lf 2105581))) (node (node (lf 1269899) (lf 15033524320) (lf 1269899) (lf 1269899)) (node (lf 20669939748) (lf 1144039658134208570) (lf 20669939748) (lf 20669939748)) (node (lf 6510321741) (lf 137999850012710) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 909808493958610964) (lf 3293455) (lf 3293455))) (node (node (lf 83572884127876) (lf 8486421091800106762264) (lf 83572884127876) (lf 83572884127876)) (node (lf 1144019871287656622) (lf 9371972922318135263308) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15504007335) (lf 1130514570432561222) (lf 15504007335) (lf 15504007335)) (node (lf 3178821) (lf 747687704002871332) (lf 3178821) (lf 3178821))) (node (node (lf 123158188458128) (lf 1117012562409111592) (lf 123158188458128) (lf 123158188458128)) (node (lf 48933166964745) (lf 1103489669972656136) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 828753600028393480) (lf 974931) (lf 974931)) (node (lf 3408249) (lf 891820483057057840) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 100064887128118) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 12214681654) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 137999044444186) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902398014) (lf 855760900920426508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 253963) (lf 17046683659) (lf 253963) (lf 253963)) (node (lf 135802102669479) (lf 8265123235300205346880) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862875) (lf 1130525563669954602) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490077) (lf 765694403246637078) (lf 3490077) (lf 3490077))) (node (node (lf 819738705199775878) (lf 1008900880973791272) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5033746499) (lf 126459138850916) (lf 5033746499) (lf 5033746499)) (node (lf 1876169) (lf 138004682096720) (lf 1876169) (lf 1876169)) (node (lf 3244369) (lf 101166076330020) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 9150404810258172526636) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 1130493675819008012) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 882806691161735176) (lf 2056419) (lf 2056419)) (node (lf 3383707) (lf 882809986475393086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 900825487650652224) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1144014369366818870) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 134701180649508) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018049) (lf 738671705970737172) (lf 17249018049) (lf 17249018049))) (node (node (lf 927837190414745734) (lf 1144039658134208523) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105565532897432) (lf 9150503904843137646664) (lf 105565532897432) (lf 105565532897432)) (node (lf 17248821471) (lf 138004682096688) (lf 17248821471) (lf 17248821471)) (node (lf 3457325) (lf 6272631660065350516762) (lf 3457325) (lf 3457325))) (node (node (lf 12416393353) (lf 109955995090984) (lf 12416393353) (lf 12416393353)) (node (lf 97926681079912863791333380) (lf 9371972930014716657754) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742821) (lf 666607514862911496) (lf 7315742821) (lf 7315742821)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 918828889097732140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162573) (lf 1130494775867523092) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114800375) (lf 74772696924168) (lf 17114800375) (lf 17114800375)) (lf 981868290979348504))) (node (node (node (lf 79791760533807327459983364) (lf 1035937874518523976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416572945) (lf 1117004865827602490) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357961290) (lf 1130534359360454692) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 8191102047635353419796) (lf 3547567) (lf 3547567))) (node (node (lf 3422773267) (lf 774702702684110872) (lf 3422773267) (lf 3422773267)) (node (lf 69823350956091) (lf 119860458373196) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134568224772871192612) (lf 1130512370872401982) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359035) (lf 84668301312026) (lf 3359035) (lf 3359035))) (node (node (lf 156136825372684) (lf 13690830888) (lf 156136825372684) (lf 156136825372684)) (node (lf 98531217785703672605851654) (lf 1130480481410842632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 6125012661583527231496) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3457383) (lf 882796791798988838) (lf 3457383) (lf 3457383))) (node (node (lf 1035923583015338118) (lf 9150611975841031946284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 137998642053140) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284664) (lf 8191020978444014092300) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 327691))))) (node (node (node (node (node (lf 90117) (lf 126452897726504) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 864791188308705334) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 1103472078725873686) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 7231799293808627335180) (lf 1007675) (lf 1007675))) (node (node (lf 684626317392527492) (lf 1008918476045942860) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132681310224) (lf 15435874362) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245066907) (lf 134702523793446) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 891813891221798932) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 819738702179123224) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 136353133035596) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676901) (lf 138001460691006) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 101165405241370) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 14630469672) (lf 4228112407) (lf 4228112407)) (node (lf 13893181639) (lf 1103472077786349576) (lf 13893181639) (lf 13893181639)) (node (lf 16040911023) (lf 693629114774667272) (lf 16040911023) (lf 16040911023)) (node (lf 3162479) (lf 101166478655530) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1204359) (lf 864791193341919286) (lf 1204359) (lf 1204359)) (node (lf 95669055742090) (lf 9150485880549023481910) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396576851988690042896) (lf 134700241387542) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007229) (lf 7010528436916257636364) (lf 2007229) (lf 2007229))) (node (node (lf 5167751181) (lf 15436144742) (lf 5167751181) (lf 5167751181)) (node (lf 34638307581975) (lf 109964048269376) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 1130534359494672422) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 7010456384819777716246) (lf 3277079) (lf 3277079))) (node (node (lf 10201768068) (lf 10201415704) (lf 10201768068) (lf 10201768068)) (node (lf 21475369008) (lf 123159932829786) (lf 21475369008) (lf 21475369008)) (node (lf 16577781927) (lf 1130534361642156102) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 101166076002340) (lf 3227975) (lf 3227975))) (node (node (lf 3422871587) (lf 1117018059967332392) (lf 3422871587) (lf 3422871587)) (node (lf 13490512069) (lf 137997836746760) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 747672310840082440) (lf 679987) (lf 679987)) (node (lf 3539321) (lf 5906235440) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 475147) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 8486484158687564480566) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907031) (lf 1130511268944838682) (lf 14966907031) (lf 14966907031)) (node (lf 140203773386943) (lf 6272568606372032331796) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 647215) (lf 1117012563684425818) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 9371927879724791709760) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587355) (lf 138001460478000) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 101165136805910) (lf 3227943) (lf 3227943))) (node (node (lf 48929945329673) (lf 1144008871808172072) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084331) (lf 6124949611188743929864) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211609) (lf 7305793448880598712356) (lf 3211609) (lf 3211609))) (node (node (lf 3020234789) (lf 1026915279751823404) (lf 3020234789) (lf 3020234789)) (node (lf 8043708269824413548682) (lf 1130512367516958732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 1071957875511640072) (lf 1728691) (lf 1728691)) (node (lf 3539327) (lf 107758045757508) (lf 3539327) (lf 3539327)))) (node (node (node (lf 73735) (lf 981890281211904064) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 105560230330426) (lf 7449468967) (lf 7449468967)) (node (lf 12691900407449987383320) (lf 1130507971080994852) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3187075) (lf 7453223277486374420500) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 139646433312779) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 13422641224) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 138001998348358) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 828753601236353050) (lf 3326257) (lf 3326257))) (node (node (lf 6107389979) (lf 136347495383080) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 9372063002007264231514) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315497005) (lf 7453151213295266594824) (lf 7315497005) (lf 7315497005)) (node (lf 3490145) (lf 91265371078694) (lf 3490145) (lf 3490145))) (node (node (lf 56628540153895) (lf 126455380754476) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 134702523645972) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783927) (lf 6051198665889813790732) (lf 17114783927) (lf 17114783927)) (lf 94567328481320)))) (node (node (node (node (lf 155659) (lf 136348770959400) (lf 155659) (lf 155659)) (node (lf 1333088032240467976) (lf 1026920777309962294) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449862223) (lf 1103475377260806166) (lf 7449862223) (lf 7449862223)) (node (lf 893021) (lf 6272586616372495335436) (lf 893021) (lf 893021))) (node (node (lf 900803498022609030) (lf 1144026464867303500) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 483379) (lf 1008926169741606970) (lf 483379) (lf 483379)) (node (lf 9224371956933029609626) (lf 1130507971215212582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 105563317338136) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372719) (lf 8486484170782192386124) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 1130514570298343492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 8191210137324945391642) (lf 3350935) (lf 3350935))) (node (node (lf 15100747921) (lf 868392) (lf 15100747921) (lf 15100747921)) (node (lf 8486430125394151096454) (lf 1130496974085505032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452463) (lf 828752500516749320) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309935) (lf 882798991359115306) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 12214255627) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 8412634131997808754742) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130525562327777302) (lf 1728595) (lf 1728595)) (node (lf 9445858999802391134396) (lf 76971719917580) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 774698310208405636) (lf 868363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512780695877238806) (lf 119859653066816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 1130511270018580522) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 6272631657866327261206) (lf 3490073) (lf 3490073))) (node (node (lf 10256524826167014998022) (lf 1026904285038542872) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559225) (lf 136354072559706) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 138002265997386) (lf 1892581) (lf 1892581)) (node (lf 3162443) (lf 90165322580004) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 1144050653250650152) (lf 11476967587) (lf 11476967587)) (node (lf 110514207752328) (lf 1103512759717183496) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007267) (lf 7305676339897124077576) (lf 2007267) (lf 2007267)) (node (lf 3391869) (lf 107764488208452) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 125351036928011) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 8412724203990356328502) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122059885166742) (lf 137999044771866) (lf 122059885166742) (lf 122059885166742)) (node (lf 9408965512754617893054) (lf 675621313871790100) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1433745) (lf 123152416636939) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 9371972915721065496640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 138002265882672) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 882787995705966614) (lf 3408169) (lf 3408169))) (node (node (lf 84122774184073) (lf 981884780365135912) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 139654620758136) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7231754255613330292744) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 891802892078989348) (lf 3391835) (lf 3391835))) (node (node (lf 6778363941) (lf 7527172396562072010796) (lf 6778363941) (lf 6778363941)) (node (lf 981897982089117834) (lf 137998105247756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 882780299124572168) (lf 2023543) (lf 2023543)) (node (lf 9328607239) (lf 108857557385286) (lf 9328607239) (lf 9328607239)))) (node (node (node (lf 1122439) (lf 1116998269764829248) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 981894675969933370) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278219) (lf 1103492970386636836) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 747678905225494548) (lf 3260675) (lf 3260675))) (node (node (lf 1187981) (lf 864774695634141208) (lf 1187981) (lf 1187981)) (node (lf 11585104749883086422042) (lf 9150566955237920948296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007363) (lf 16845832272) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 828755800259641370) (lf 3473717) (lf 3473717))) (node (node (lf 119857170497674) (lf 1035933474257109032) (lf 119857170497674) (lf 119857170497674)) (node (lf 918844288368394372) (lf 1144037459111002208) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676941) (lf 6124994647185017716744) (lf 15906676941) (lf 15906676941)) (node (lf 3424613) (lf 909828290939273254) (lf 3424613) (lf 3424613))) (node (node (lf 88859811084653856798556166) (lf 8412697176895033917484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464516) (lf 1103489670777962516) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2039929) (lf 828743704692031500) (lf 2039929) (lf 2039929)) (lf 9060171816)))) (node (node (node (node (lf 548883) (lf 900814492534374444) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 105565330604086) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 134702523662358) (lf 14966972615) (lf 14966972615)) (node (lf 2056413) (lf 6125057699778824273932) (lf 2056413) (lf 2056413))) (node (node (lf 352267) (lf 15033171975) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 1117012562409111610) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 1103492970520854566) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 8191237155624174780436) (lf 3211535) (lf 3211535))) (node (node (lf 172051) (lf 9150449835259330035736) (lf 172051) (lf 172051)) (node (lf 105565935550638) (lf 9150593979034708475980) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400238163494748198) (lf 138001863344196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506497) (lf 828753601907441700) (lf 3506497) (lf 3506497))) (node (node (lf 15033630864) (lf 1026940568519524392) (lf 15033630864) (lf 15033630864)) (node (lf 40136939708425) (lf 138001058430984) (lf 40136939708425) (lf 40136939708425)) (node (lf 17181819116) (lf 738665111585325064) (lf 17181819116) (lf 17181819116)) (node (lf 3424627) (lf 12348751920) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597603) (lf 1026920779659116598) (lf 1597603) (lf 1597603)) (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794259) (lf 1130494776270176282) (lf 1794259) (lf 1794259)) (node (lf 69826438225983) (lf 909828289194442764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 918828891447050372) (lf 16643981323) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 12885770304) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357932668928030) (lf 138000118448170) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3375389) (lf 7453223278585886048278) (lf 3375389) (lf 3375389))) (node (node (lf 10268893331) (lf 918828887084204072) (lf 10268893331) (lf 10268893331)) (node (lf 4765294659) (lf 15033253984) (lf 4765294659) (lf 4765294659)) (node (lf 1892553) (lf 16845045840) (lf 1892553) (lf 1892553)) (node (lf 3490125) (lf 891813892295540772) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 8043600165833586163756) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1103464381473275916) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 891787497708060680) (lf 2023651) (lf 2023651)) (node (lf 3506557) (lf 111063023091786) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000375941) (lf 136348502523962) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 9371972910223507357750) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568218308758) (lf 1130494776941264932) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249067201) (lf 693635712381304852) (lf 17249067201) (lf 17249067201))) (node (node (lf 1433735) (lf 1035953267681312868) (lf 1433735) (lf 1433735)) (node (lf 136902151184567) (lf 112163608428616) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348688) (lf 16845045808) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244331) (lf 909809593470238742) (lf 3244331) (lf 3244331))) (node (node (lf 101715094462601) (lf 1116992771199516712) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530505183301) (lf 8486529214475047567450) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288167125515646877738) (lf 5534689829625983565832) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539291) (lf 999889283538616356) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565637) (lf 112161729380396) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1130488178797658132) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 891787498916200456) (lf 8523800679) (lf 8523800679)) (node (lf 83572212318232) (lf 130849266401360) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 40134926016521) (lf 13422911560) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189365801) (lf 13690830906) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232909905947) (lf 134701180977188) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 7453232284685629177876) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 83569997578264) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 9371981927318366765128) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603340847750594628) (lf 134706147819630) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3408183) (lf 765696604417376282) (lf 3408183) (lf 3408183))) (node (node (lf 1812111373) (lf 13422362664) (lf 1812111373) (lf 1812111373)) (node (lf 1026932878649892996) (lf 1144050653250650218) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 69826438324327) (lf 675614716265152520) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359079) (lf 1071957877524906022) (lf 3359079) (lf 3359079))) (node (node (lf 127005875298467) (lf 9150593961442522431532) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 1130512368053829652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 25233924184) (lf 7453151215494289850380) (lf 25233924184) (lf 25233924184)) (lf 112159514787880)))) (node (node (node (node (lf 1138821) (lf 94567328989228) (lf 1138821) (lf 1138821)) (node (lf 90068884532267570048622602) (lf 9150449851752004452406) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750412361) (lf 1103489670912180246) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105565) (lf 738667310608580620) (lf 2105565) (lf 2105565))) (node (node (lf 1400971) (lf 15301640199) (lf 1400971) (lf 1400971)) (node (lf 20669939732) (lf 1144040757645852730) (lf 20669939732) (lf 20669939732)) (node (lf 794717) (lf 134701315194918) (lf 794717) (lf 794717)) (node (lf 3326223) (lf 909808494495481876) (lf 3326223) (lf 3326223))) (node (node (lf 83572884127876) (lf 119856968712216) (lf 83572884127876) (lf 83572884127876)) (node (lf 139650796011694) (lf 1035940071595622476) (lf 139650796011694) (lf 139650796011694)) (node (lf 16577847527) (lf 134703462613062) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 765702099828031524) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 1144034160575987752) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 1103490769484300296) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 7231871349203642138632) (lf 974899) (lf 974899)) (node (lf 3424633) (lf 107757508788272) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 1116992772475125814) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786243596) (lf 136351656640566) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14967005383) (lf 134702523695130) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544365527102) (lf 891789697402585100) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 385035) (lf 17046790270) (lf 385035) (lf 385035)) (node (lf 135802102669463) (lf 8412697187890150195264) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321423) (lf 1130534359763107882) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 828755799991205910) (lf 3522845) (lf 3522845))) (node (node (lf 1253401) (lf 1026915279751708712) (lf 1253401) (lf 1253401)) (node (lf 5570617411) (lf 15301689444) (lf 5570617411) (lf 5570617411)) (node (lf 16711983305) (lf 134705073340504) (lf 16711983305) (lf 16711983305)) (node (lf 3342673) (lf 999900283352629284) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 900814488306401324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1130494775330652172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 891813890416492552) (lf 2056403) (lf 2056403)) (node (lf 3408255) (lf 891817185730150462) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221666949) (lf 12885426183) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 9372062982216054931510) (lf 3154468903) (lf 3154468903)) (node (lf 66526426767385) (lf 137999715532836) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105569) (lf 828752501322055700) (lf 2105569) (lf 2105569))) (node (node (lf 1187857) (lf 1144039659006836836) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 9371864833728054919240) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589668572) (lf 134702926594110) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178801) (lf 738675004505620506) (lf 3178801) (lf 3178801))) (node (node (lf 828746454143238280) (lf 475176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11953940561512800755716) (lf 9150621008329054142554) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315742797) (lf 828743704423596040) (lf 7315742797) (lf 7315742797)) (node (lf 3342687) (lf 765703202024013862) (lf 3342687) (lf 3342687))) (node (node (lf 125355399856260) (lf 9150503889449974857772) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 1103475377126588436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040055) (lf 999873890375827464) (lf 2040055) (lf 2040055)) (lf 1035911486239457304))) (node (node (node (lf 79791760605864921497911300) (lf 1117002667811340360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 1144026463994478650) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584825608357357961242) (lf 1103475378334548006) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 765693303735009300) (lf 3383707) (lf 3383707))) (node (node (lf 5570256915) (lf 94568200896536) (lf 5570256915) (lf 5570256915)) (node (lf 69823350956087) (lf 123158993305676) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603340847750348836) (lf 1103492972131467326) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3391803) (lf 855785094605422618) (lf 3391803) (lf 3391803))) (node (node (lf 156136825323532) (lf 1008918473160097832) (lf 156136825323532) (lf 156136825323532)) (node (lf 12027736542807803314182) (lf 1103463281693196296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13503584176538449985582) (lf 693629112627183624) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3359083) (lf 882796792335859750) (lf 3359083) (lf 3359083))) (node (node (lf 1035927981061849222) (lf 9371972904725949218860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 134700107235348) (lf 5436465223) (lf 5436465223)) (node (lf 2056315) (lf 8781316788803793485836) (lf 2056315) (lf 2056315)) (lf 1138728))))) (node (node (node (node (node (lf 155653) (lf 126450682626059) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 918834384642457654) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 1130493676490096662) (lf 7449731147) (lf 7449731147)) (node (lf 2089211) (lf 7453160222693544607756) (lf 2089211) (lf 2089211))) (node (node (lf 7379382255801213173892) (lf 1035940073810214988) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11215908654132547092496) (lf 868410) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122610245001371) (lf 101166210834470) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 101165002522644) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 10201022488) (lf 10403111059) (lf 10403111059)) (node (lf 69823216672799) (lf 139651667968076) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369543845) (lf 1130525565012131902) (lf 15369543845) (lf 15369543845)) (node (lf 3211583) (lf 7231979445490303877146) (lf 3211583) (lf 3211583))) (node (node (lf 6375596055) (lf 15033172008) (lf 6375596055) (lf 6375596055)) (node (lf 15503794375) (lf 1130493675550572552) (lf 15503794375) (lf 15503794375)) (node (lf 17114718415) (lf 693629115311538184) (lf 17114718415) (lf 17114718415)) (node (lf 3244399) (lf 93464394334250) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1335431) (lf 900819990092513334) (lf 1335431) (lf 1335431)) (node (lf 94569476931722) (lf 112162400469046) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396644407632502292496) (lf 137998776270870) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941725) (lf 765688908372852748) (lf 1941725) (lf 1941725))) (node (node (lf 81000834017446539126980612) (lf 15435874315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65425170161703) (lf 9150485886046581620800) (lf 65425170161703) (lf 65425170161703)) (node (lf 123160135155916) (lf 138000118186026) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293463) (lf 7453178242589612261398) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 136349643374616) (lf 1237015) (lf 1237015)) (node (lf 12953575613) (lf 125358956118106) (lf 12953575613) (lf 12953575613)) (node (lf 15503777959) (lf 134703731048522) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 855774093315014692) (lf 3260743) (lf 3260743))) (node (node (lf 3422904355) (lf 1144039658134208552) (lf 3422904355) (lf 3422904355)) (node (lf 110514274869385) (lf 134699301928968) (lf 110514274869385) (lf 110514274869385)) (node (lf 13651140118577370775602) (lf 765686706665242632) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3187075) (lf 104465953390654) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 1138746) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 981884781439172662) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16577716375) (lf 1130512368456482842) (lf 16577716375) (lf 16577716375)) (node (lf 9445881521099734106334) (lf 675621311187435540) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 81605370723245044590002182) (lf 1144034161448697946) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 9150593972437638709312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612367) (lf 134703328297008) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 855766398478565398) (lf 3260711) (lf 3260711))) (node (node (lf 1261021641035644936) (lf 100059450884136) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 59930565173323) (lf 6272523563778688778248) (lf 59930565173323) (lf 59930565173323)) (node (lf 3277145) (lf 882795692287361060) (lf 3277145) (lf 3277145))) (node (node (lf 55528357437477) (lf 94565114003500) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 1130514566540247052) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224480056518695862450) (lf 855758701897170952) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 83571943604235) (lf 999906875724660804) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 188423) (lf 1026926277217255488) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 1116998268757737530) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 1103489671851704356) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 738671708118220820) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 1144050654123114616) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909034) (lf 136352864600136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 134703731900490) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 7010510430214329516058) (lf 3375413) (lf 3375413))) (node (node (lf 50031738740763) (lf 139646432919592) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342661) (lf 1026943867457142880) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941733) (lf 666607517010395144) (lf 1941733) (lf 1941733)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 56628540137507) (lf 11543593004) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793849485) (lf 138001058529300) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023655) (lf 6124985642184786214924) (lf 2023655) (lf 2023655)) (lf 100064618266664)))) (node (node (node (node (lf 286731) (lf 139646432772107) (lf 286731) (lf 286731)) (node (lf 1333091880732491784) (lf 100062672142390) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13893198023) (lf 1130496975025029142) (lf 13893198023) (lf 13893198023)) (node (lf 208915397443676) (lf 693631311650439180) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1138699) (lf 14630838362) (lf 1138699) (lf 1138699)) (node (lf 417811) (lf 1026940568519524410) (lf 417811) (lf 417811)) (node (lf 9224362949183415074970) (lf 1103489671985922086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 7453367392674450538516) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 8043645190834743672856) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117047) (lf 9150566957436944203852) (lf 140200686117047) (lf 140200686117047)) (node (lf 65427854647335) (lf 134703328395332) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375425) (lf 7453376403172240179226) (lf 3375425) (lf 3375425))) (node (node (lf 15101075609) (lf 16643981352) (lf 15101075609) (lf 15101075609)) (node (lf 1646665) (lf 134699301601288) (lf 1646665) (lf 1646665)) (node (lf 1144045712428351662) (lf 7231862342004387381256) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3482023) (lf 891806190613872682) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 12214951990) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 918834386655871030) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 1130534358420930582) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 855785093665898508) (lf 2089087) (lf 2089087))) (node (node (lf 918813498284261508) (lf 1138794) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015777091763) (lf 123158187999296) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451407) (lf 1130512369530224682) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 738672805482364950) (lf 3195163) (lf 3195163))) (node (node (lf 10256632912558071889926) (lf 819749693805658152) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 17248559289) (lf 139652607492186) (lf 17248559289) (lf 17248559289)) (node (lf 16711999717) (lf 1130525565817438282) (lf 16711999717) (lf 16711999717)) (node (lf 3195211) (lf 90165859450916) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 819749694074175532) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 765686709349597192) (lf 2007251) (lf 2007251)) (node (lf 3416479) (lf 107764488273988) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 125353654517818) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 9150593966940080570422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135254830104726) (lf 1130525562596212762) (lf 135254830104726) (lf 135254830104726)) (node (lf 17249067257) (lf 6051225691885624573972) (lf 17249067257) (lf 17249067257))) (node (node (lf 1695889) (lf 123154631311456) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 1116998268758081600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018385) (lf 16442327088) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 882787996242837526) (lf 3457321) (lf 3457321))) (node (node (lf 101715094462613) (lf 1026920777309929512) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235375299) (lf 8412724223781565628506) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 7453115184498247565320) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440987) (lf 8191246171619522560036) (lf 3440987) (lf 3440987))) (node (node (lf 6778298373) (lf 109962706092076) (lf 6778298373) (lf 6778298373)) (node (lf 1679437) (lf 1130525561656688652) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 882780299661443080) (lf 8523817079) (lf 8523817079)) (node (lf 1138695) (lf 999907975236354118) (lf 1138695) (lf 1138695)))) (node (node (node (lf 1237127) (lf 1116998270033264704) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 109958276907066) (lf 12819226791) (lf 12819226791)) (node (lf 51133398278171) (lf 1130514568150859812) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 828753600833699860) (lf 3293443) (lf 3293443))) (node (node (lf 1187977) (lf 10200875032) (lf 1187977) (lf 1187977)) (node (lf 12953559213) (lf 9371927884122838220872) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 16443179096) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7231889373497756303386) (lf 3506485) (lf 3506485))) (node (node (lf 14631002250) (lf 105560230330408) (lf 14631002250) (lf 14631002250)) (node (lf 8412634141899923931268) (lf 9371981942711529554020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676909) (lf 675614714117668872) (lf 15906676909) (lf 15906676909)) (node (lf 3457381) (lf 101166210482214) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120682653817520134) (lf 8486484153190006341676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990904631520952460) (lf 882786899080019988) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161176) (lf 7010429357724455305228) (lf 206716307161176) (lf 206716307161176)) (lf 9328607272)))) (node (node (node (node (lf 548899) (lf 918828891312324652) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 8043645207327418089526) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714439) (lf 138001058545686) (lf 16040714439) (lf 16040714439)) (node (lf 2056381) (lf 828752500785184780) (lf 2056381) (lf 2056381))) (node (node (lf 614411) (lf 15033491552) (lf 614411) (lf 614411)) (node (lf 100067571941522) (lf 1144034160575987770) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869901) (lf 1130514568285077542) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 891794095449096212) (lf 3244303) (lf 3244303))) (node (node (lf 204821) (lf 109961363914776) (lf 204821) (lf 204821)) (node (lf 139650863194294) (lf 1026932872340865100) (lf 139650863194294) (lf 139650863194294)) (node (lf 16040911075) (lf 1130525565414785092) (lf 16040911075) (lf 16040911075)) (node (lf 3522881) (lf 7305658340891777351716) (lf 3522881) (lf 3522881))) (node (node (lf 15033958552) (lf 1035947767908483112) (lf 15033958552) (lf 15033958552)) (node (lf 48933703852103) (lf 1103486371437723656) (lf 48933703852103) (lf 48933703852103)) (node (lf 1007735) (lf 8191093033839028895752) (lf 1007735) (lf 1007735)) (node (lf 3252619) (lf 130854232637488) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 1026920777309929483) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 125356540198966) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 1103475377529241626) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 101164465651724) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 139275) (lf 16644137080) (lf 139275) (lf 139275)) (node (lf 105015777091735) (lf 136352327729216) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357382577569822) (lf 134701583630378) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391773) (lf 828753600967917590) (lf 3391773) (lf 3391773))) (node (node (lf 12282175639) (lf 11543085096) (lf 12282175639) (lf 12282175639)) (node (lf 5033730115) (lf 136354475212896) (lf 5033730115) (lf 5033730115)) (node (lf 16711999689) (lf 138003608223824) (lf 16711999689) (lf 16711999689)) (node (lf 3178833) (lf 909828290805055524) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 8412535047308448284716) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 1130485979237498892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 74772159791112) (lf 2023635) (lf 2023635)) (node (lf 3539325) (lf 12348751952) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074117765) (lf 136348770959418) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 9371981917422762115126) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 1103475378200330276) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105593) (lf 6125057704176870785044) (lf 2105593) (lf 2105593))) (node (node (lf 1695879) (lf 1035953267949748324) (lf 1695879) (lf 1695879)) (node (lf 136901614297241) (lf 8043699260418551283784) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401323098192) (lf 134705073340464) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260715) (lf 82469278318614) (lf 3260715) (lf 3260715))) (node (node (lf 10268876937) (lf 1144014369366392872) (lf 10268876937) (lf 10268876937)) (node (lf 55530236715013) (lf 1026940568922259546) (lf 55530236715013) (lf 55530236715013)) (node (lf 109412288176132714901618730) (lf 6051198663690790535176) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3244383) (lf 765703199339659302) (lf 3244383) (lf 3244383))) (node (node (lf 94569074278532) (lf 8043699245025388494892) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1103472078591655956) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 909801896888844296) (lf 8523800631) (lf 8523800631)) (lf 10201653272))) (node (node (node (lf 40134926082057) (lf 1008916276754251848) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 981896874993221690) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232909840411) (lf 1103503965503078436) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 747678907372978196) (lf 3449251) (lf 3449251))) (node (node (lf 5570207763) (lf 1116976278524985368) (lf 5570207763) (lf 5570207763)) (node (lf 35738356244527) (lf 1117002666804592712) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603340847750594596) (lf 138004682702958) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3424567) (lf 855768595756875802) (lf 3424567) (lf 3424567))) (node (node (lf 6241345557) (lf 981894675969933352) (lf 6241345557) (lf 6241345557)) (node (lf 1630279) (lf 134703328747588) (lf 1630279) (lf 1630279)) (node (lf 69826438324303) (lf 675614716802023432) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408231) (lf 855775194571587622) (lf 3408231) (lf 3408231))) (node (node (lf 127005875364007) (lf 8486529189186280128556) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097415308) (lf 1130514567077117972) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712130745) (lf 666609716033650700) (lf 16712130745) (lf 16712130745)) (lf 327687)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 9371810780636921724982) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 1130512368188047382) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105533) (lf 6272640659568023879692) (lf 2105533) (lf 2105533))) (node (node (lf 1663115) (lf 15301927012) (lf 1663115) (lf 1663115)) (node (lf 20669825044) (lf 136347495776314) (lf 20669825044) (lf 20669825044)) (node (lf 761933) (lf 137999850078246) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 81369766690836) (lf 3162391) (lf 3162391))) (node (node (lf 10201768082) (lf 123155503644696) (lf 10201768082) (lf 10201768082)) (node (lf 1581121) (lf 1117004865827848268) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 138001997496390) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 7010528450110397169700) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 1026943867054456872) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1130512367248523272) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007715) (lf 7305658325498614562824) (lf 1007715) (lf 1007715)) (node (lf 3449251) (lf 107758045659184) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 1144014370239397942) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 139650191573046) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967005335) (lf 138001058578458) (lf 14967005335) (lf 14967005335)) (node (lf 141304358887615) (lf 891789697939456012) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 647179) (lf 1008926172627337306) (lf 647179) (lf 647179)) (node (lf 105015642841255) (lf 8486484164185122619456) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114603743) (lf 16443179056) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 7453250300183650320406) (lf 3195173) (lf 3195173))) (node (node (lf 13745439023113) (lf 1035922479140667432) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 136354743648356) (lf 13356277955) (lf 13356277955)) (node (lf 2040009) (lf 138004682096728) (lf 2040009) (lf 2040009)) (node (lf 3277139) (lf 1071957877390688292) (lf 3277139) (lf 3277139))) (node (node (lf 1351717) (lf 918828887084318764) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 1130496974353940492) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056371) (lf 909828288926007304) (lf 2056371) (lf 2056371)) (node (lf 3441023) (lf 104459510874174) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221798021) (lf 12886007872) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 12885426234) (lf 4228243499) (lf 4228243499)) (node (lf 1549291054346862616) (lf 134702523777060) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2105537) (lf 7010501419716539875348) (lf 2105537) (lf 2105537))) (node (node (lf 1140957193) (lf 1117019160754192486) (lf 1140957193) (lf 1140957193)) (node (lf 136351858475160) (lf 119860189937736) (lf 136351858475160) (lf 136351858475160)) (node (lf 1859683) (lf 138001461477438) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 828752501724708890) (lf 3211569) (lf 3211569))) (node (node (lf 1269787) (lf 119852807700520) (lf 1269787) (lf 1269787)) (node (lf 112713432342723) (lf 9371981937213971415130) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315742765) (lf 7010429355525432049672) (lf 7315742765) (lf 7315742765)) (node (lf 3375457) (lf 101166210220070) (lf 3375457) (lf 3375457))) (node (node (lf 125355869642884) (lf 119858310889516) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939107644646129676) (lf 1130496974890811412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712130743) (lf 999873890375893000) (lf 16712130743) (lf 16712130743)) (lf 94560953106439))) (node (node (node (lf 79791760605869320014209030) (lf 1144024265575612488) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11215908654132681343016) (lf 14630469690) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 104576584825608357357895706) (lf 1130496976098770982) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 765693306419363860) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 774702705905336344) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956079) (lf 125358016593996) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789637) (lf 1130514569895690302) (lf 15369789637) (lf 15369789637)) (node (lf 3440955) (lf 891813891624452122) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 1026932871938015272) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 1130484879457419272) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13503584176538181550126) (lf 828747002958528520) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391851) (lf 891803991053746214) (lf 3391851) (lf 3391851))) (node (node (lf 1035927981531652230) (lf 9150620983040286703660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 1103503964429336596) (lf 6376005711) (lf 6376005711)) (node (lf 1040507) (lf 6051207673089068548108) (lf 1040507) (lf 1040507)) (lf 123154362794024))))) (node (node (node (node (node (lf 286725) (lf 7113867275) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 12214288438) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 1103473178237517846) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 675616915288408076) (lf 2056411) (lf 2056411))) (node (node (lf 900799099506311300) (lf 112159515033676) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 16643981370) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 138001058676774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 101165002588180) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 1026904284635545624) (lf 12013723795) (lf 12013723795)) (node (lf 96111964126363120197550110) (lf 8265123241897275113548) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9003074083391570215076) (lf 1130534361105285182) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277119) (lf 855768596964950042) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 15301640232) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 1103473177297993736) (lf 15503777987) (lf 15503777987)) (node (lf 17114718383) (lf 6272631650169745866760) (lf 17114718383) (lf 17114718383)) (node (lf 3260783) (lf 909828291207708714) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1597575) (lf 12214255623) (lf 1597575) (lf 1597575)) (node (lf 95668988559498) (lf 8043699250522946633782) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502259728) (lf 134700241453078) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941693) (lf 855760899175481356) (lf 1941693) (lf 1941693))) (node (node (lf 112711552868493) (lf 15436177510) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 112163071557696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 138001058709546) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 693636811892932630) (lf 3326231) (lf 3326231))) (node (node (lf 30238650343447) (lf 139648178307096) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575609) (lf 126458467762266) (lf 12953575609) (lf 12953575609)) (node (lf 131407143297191) (lf 138002265931850) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 891802890870849572) (lf 3293511) (lf 3293511))) (node (node (lf 6644129827) (lf 136347495776296) (lf 6644129827) (lf 6644129827)) (node (lf 13490512009) (lf 137997836812296) (lf 13490512009) (lf 13490512009)) (node (lf 2023669) (lf 828755799051681800) (lf 2023669) (lf 2023669)) (node (lf 3219847) (lf 891820490707484740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 119856096297018) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674276) (lf 9150566945342316298294) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16577519767) (lf 1130514567479771162) (lf 16577519767) (lf 16577519767)) (node (lf 9445881521099734106302) (lf 828744804740546580) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1187979) (lf 1026943869403299936) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 1026926275271098432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587343) (lf 138001997414448) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 8191210135125922136086) (lf 3309863) (lf 3309863))) (node (node (lf 1261056275853246472) (lf 864791188308672552) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 14161600707) (lf 16643981418) (lf 14161600707) (lf 14161600707)) (node (lf 59930565173291) (lf 630578717843881992) (lf 59930565173291) (lf 59930565173291)) (node (lf 3342681) (lf 882795692824231972) (lf 3342681) (lf 3342681))) (node (node (lf 2751766533) (lf 105564659515436) (lf 2751766533) (lf 2751766533)) (node (lf 981897982156300426) (lf 137998105182220) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040053) (lf 7305793433487435923464) (lf 2040053) (lf 2040053)) (node (lf 9060024331) (lf 909835981749305414) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 319495) (lf 1035933476472012864) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 1144019866924613690) (lf 11745452199) (lf 11745452199)) (node (lf 52233044189259) (lf 1103490771363348516) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227907) (lf 738671708655091732) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 819738698689347608) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909018) (lf 139651399532616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789635) (lf 138002266783818) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 7453232287984164061210) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897410068490) (lf 12885426216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311429) (lf 9150621011627589025888) (lf 125907840311429) (lf 125907840311429)) (node (lf 1941709) (lf 666607517547266056) (lf 1941709) (lf 1941709)) (node (lf 3375461) (lf 882806693175001126) (lf 3375461) (lf 3375461))) (node (node (lf 56628540203047) (lf 136350985551916) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886871693) (lf 1103486372243030036) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943)) (lf 100059182333963)))) (node (node (node (node (lf 548875) (lf 819749699509993516) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1116992771199549494) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 134700241125398) (lf 14966972619) (lf 14966972619)) (node (lf 2105595) (lf 828747003226963980) (lf 2105595) (lf 2105595))) (node (node (lf 106507) (lf 14630469643) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1035947767908483130) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 1130511269750145062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 882786896194338836) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 8412580072309605793816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117039) (lf 9371927886321861476428) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400242012121219142) (lf 138001863278660) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408193) (lf 6272640672762163413028) (lf 3408193) (lf 3408193))) (node (node (lf 15101075601) (lf 17046683688) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453701) (lf 137997836484616) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958125) (lf 7305649318299359805448) (lf 1958125) (lf 1958125)) (node (lf 3359091) (lf 93464394596394) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 981884783653765174) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 9150503894947532996662) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107586579) (lf 1103472078994309146) (lf 6107586579) (lf 6107586579)) (node (lf 69826975227967) (lf 882806691430170636) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 7527046280383705464964) (lf 16643981319) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 125357211287616) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451359) (lf 1103492970789290026) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277083) (lf 828752501456273430) (lf 3277083) (lf 3277083))) (node (node (lf 10256632915856673923078) (lf 94561892663336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1153027620231151800) (lf 125359358771296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504023753) (lf 1130534361910591562) (lf 15504023753) (lf 15504023753)) (node (lf 3293515) (lf 855785095276511268) (lf 3293515) (lf 3293515))) (node (node (lf 15235063971) (lf 7527091331768779194412) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1103463281961631756) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 101164196954120) (lf 2007219) (lf 2007219)) (node (lf 3441021) (lf 108863999836230) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074084997) (lf 126453166161978) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 8486529194683838267446) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135254024700054) (lf 1130534358689366042) (lf 135254024700054) (lf 135254024700054)) (node (lf 2105599) (lf 6125012668180596998164) (lf 2105599) (lf 2105599))) (node (node (lf 1433739) (lf 1117015861950873696) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 1144019866924957760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 16844980272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 891795194960723990) (lf 3162411) (lf 3162411))) (node (node (lf 10268893321) (lf 1035927976698888232) (lf 10268893321) (lf 10268893321)) (node (lf 8338874188302428700867) (lf 8486511200076538052698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261609034) (lf 630578719991365640) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473755) (lf 8191264186018032074788) (lf 3473755) (lf 3473755))) (node (node (lf 88255274378863047984037892) (lf 900814490588217388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 1130534357749841932) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 8191237149027105013768) (lf 8121147495) (lf 8121147495)) (node (lf 83571943735320) (lf 999910174259544138) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 1368199) (lf 1144019867797536832) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1117002666804314170) (lf 16040452263) (lf 16040452263)) (node (lf 51133398212635) (lf 134701180911652) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 981868287690604568) (lf 1204243) (lf 1204243)) (node (lf 12886450348) (lf 1008916274808094792) (lf 12886450348) (lf 12886450348)) (node (lf 1035953273856082082) (lf 134705074077790) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 7305676349792728727578) (lf 3522869) (lf 3522869))) (node (node (lf 119857170497674) (lf 1116998268757737512) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026930679425286276) (lf 1117018059967381604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906480301) (lf 828744803935240200) (lf 15906480301) (lf 15906480301)) (node (lf 3506533) (lf 101166210547750) (lf 3506533) (lf 3506533))) (node (node (lf 88859811120685952419553286) (lf 9150566939844758159404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062962225558880396) (lf 1130511268542185492) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 25233924214) (lf 7231790286609372577804) (lf 25233924214) (lf 25233924214)) (lf 105562176487464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 8412580088802280210486) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1103486372377247766) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 7010501415318493364236) (lf 2105589) (lf 2105589))) (node (node (lf 1155211) (lf 15033171979) (lf 1155211) (lf 1155211)) (node (lf 3422855189) (lf 125351439925306) (lf 3422855189) (lf 3422855189)) (node (lf 761947) (lf 134701315129382) (lf 761947) (lf 761947)) (node (lf 3260687) (lf 891794095985967124) (lf 3260687) (lf 3260687))) (node (node (lf 172037) (lf 112160387203096) (lf 172037) (lf 172037)) (node (lf 139650863194286) (lf 9150611993433217990732) (lf 139650863194286) (lf 139650863194286)) (node (lf 15504007367) (lf 1130534361507938372) (lf 15504007367) (lf 15504007367)) (node (lf 3547567) (lf 7453232293481722200100) (lf 3547567) (lf 3547567))) (node (node (lf 15033958544) (lf 119853881704488) (lf 15033958544) (lf 15033958544)) (node (lf 44535120453641) (lf 1130507969201946632) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 6272640657369000624136) (lf 974947) (lf 974947)) (node (lf 3375481) (lf 104459510726704) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 1026920779927552054) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 126456051843126) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728659) (lf 1130496975293464602) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529086) (lf 101164465717260) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 253969) (lf 17046757502) (lf 253969) (lf 253969)) (node (lf 101717107859607) (lf 139650862661696) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321435) (lf 138000118513706) (lf 15101321435) (lf 15101321435)) (node (lf 3440925) (lf 747680007421476886) (lf 3440925) (lf 3440925))) (node (node (lf 12282159251) (lf 981879282806915112) (lf 12282159251) (lf 12282159251)) (node (lf 5570601027) (lf 139653010145376) (lf 5570601027) (lf 5570601027)) (node (lf 2040037) (lf 134706147213392) (lf 2040037) (lf 2040037)) (node (lf 3211601) (lf 101166076264484) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 819749697295401004) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1130488178260787212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 74772696662024) (lf 2023603) (lf 2023603)) (node (lf 3359103) (lf 130854232637528) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221601413) (lf 139647305891898) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 1116992771199942710) (lf 4228259887) (lf 4228259887)) (node (lf 53332287234073) (lf 1130496975964553252) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018081) (lf 6272631656766815633428) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695919) (lf 125351439925259) (lf 1695919) (lf 1695919)) (node (lf 136902151184537) (lf 918844282260521032) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321437) (lf 138003608223792) (lf 15101321437) (lf 15101321437)) (node (lf 3309867) (lf 6125057707475405668378) (lf 3309867) (lf 3309867))) (node (node (lf 12416393365) (lf 105557411708968) (lf 12416393365) (lf 12416393365)) (node (lf 11953832472922519257092) (lf 9150612001129799385178) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941613) (lf 6124985639985762959368) (lf 1941613) (lf 1941613)) (node (lf 3277151) (lf 828755801064947750) (lf 3277151) (lf 3277151))) (node (node (lf 125355869642914) (lf 8412634126500250615852) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 1103473178103300116) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 909801897425715208) (lf 7986798647) (lf 7986798647)) (lf 10201686040))) (node (node (node (lf 79790579942186610048679940) (lf 1026930675263766600) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 1026932871938015290) (lf 35737416605737) (lf 35737416605737)) (node (lf 50033349713947) (lf 1130525563267301412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 747678907909849108) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 1143997876691861528) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244511) (lf 1144024264971468872) (lf 35738356244511) (lf 35738356244511)) (node (lf 1603336999258325028) (lf 1130511271360757822) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 909811792090628122) (lf 3522871) (lf 3522871))) (node (node (lf 156136825372692) (lf 1117002666804314152) (lf 156136825372692) (lf 156136825372692)) (node (lf 12027628456416746422278) (lf 1103458883646619656) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438291535) (lf 6051225685288554807304) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424615) (lf 7305793449980110340134) (lf 3424615) (lf 3424615))) (node (node (lf 819750800901554310) (lf 1026915280154820652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 134700107169812) (lf 1695823) (lf 1695823)) (node (lf 17249018041) (lf 666609716570521612) (lf 17249018041) (lf 17249018041)) (lf 1105960)))) (node (node (node (node (lf 1335429) (lf 1144008872681259052) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 7527172402059630149686) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750363153) (lf 1103492969447112726) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007277) (lf 828753600296828940) (lf 2007277) (lf 2007277))) (node (node (lf 1155085) (lf 15301640203) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 139646433312826) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 1103503965637296166) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 1071938082557329428) (lf 3211543) (lf 3211543))) (node (node (lf 83572884127876) (lf 125354526933016) (lf 83572884127876) (lf 83572884127876)) (node (lf 175926223028272) (lf 1144026463994724428) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 134703462678598) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 7305676355290286866468) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 1117015860944044072) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1130514566271811592) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007667) (lf 7453232278088559411208) (lf 1007667) (lf 1007667)) (node (lf 3473785) (lf 108857020432432) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 105562176487482) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 8265123229802647207990) (lf 130303739125901) (lf 130303739125901)) (node (lf 14161600663) (lf 1103486372645683226) (lf 14161600663) (lf 14161600663)) (node (lf 140204310388959) (lf 5682272796012252938260) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 385055) (lf 1035947770391609434) (lf 385055) (lf 385055)) (node (lf 105015642841239) (lf 981890278997311552) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862863) (lf 16845832240) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 765694405930991638) (lf 3162407) (lf 3162407))) (node (node (lf 48929945346069) (lf 94565113888808) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624713411) (lf 139653278580836) (lf 13624713411) (lf 13624713411)) (node (lf 136354878750920) (lf 5460866824533992112136) (lf 136354878750920) (lf 136354878750920)) (node (lf 3342675) (lf 7305766427282834440228) (lf 3342675) (lf 3342675))) (node (node (lf 2751766563) (lf 11543199788) (lf 2751766563) (lf 2751766563)) (node (lf 120410416455883) (lf 137998104920076) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 101164197216264) (lf 1859795) (lf 1859795)) (node (lf 3473791) (lf 891820483728162884) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7231862348606289805445) (lf 12885426187) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 981890277923356730) (lf 7449468971) (lf 7449468971)) (node (lf 1549304248956297240) (lf 138001058660388) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 17248821441) (lf 7231862348601457147924) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473613) (lf 1144040757645852683) (lf 3288473613) (lf 3288473613)) (node (lf 1116998273120780440) (lf 123158724870216) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7453223280784909303834) (lf 3244337) (lf 3244337))) (node (node (lf 6107160603) (lf 125351036928040) (lf 6107160603) (lf 6107160603)) (node (lf 125907571876035) (lf 1117012562409242714) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693645) (lf 7231790284410349322248) (lf 7315693645) (lf 7315693645)) (node (lf 3408225) (lf 891803990382477350) (lf 3408225) (lf 3408225))) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 134700106907668) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114783975) (lf 5534689831825006821388) (lf 17114783975) (lf 17114783975)) (lf 94567060045864))) (node (node (node (lf 110511187370117) (lf 13690830859) (lf 110511187370117) (lf 110511187370117)) (node (lf 11215841098488869093392) (lf 15033172026) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584816600607743361050) (lf 134701314867238) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 81369766428692) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 7527091320773662916632) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148527) (lf 126457528238156) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789605) (lf 138001460625470) (lf 15369789605) (lf 15369789605)) (node (lf 3473723) (lf 909828290133966874) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 112157300195368) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 1103464381204840456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114718439) (lf 7010456377123196321800) (lf 17114718439) (lf 17114718439)) (node (lf 3441003) (lf 891803991590617126) (lf 3441003) (lf 3441003))) (node (node (lf 8486322024707295297670) (lf 1116987273641803820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 1103466581167652886) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 6272568601973985820684) (lf 1007723) (lf 1007723)) (lf 125353386082344))))))
set_option maxRecDepth 524288 in
private def p32677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19cc34d466f8d7e1b1c331866f0cfa1c9c877511f8d2a0312877d0ef00f5447619980c506f21a5488dc7950e4544568578605062e0c6c18e829f05061b6c33186910d7e03140f79114a2331b8413f511780ce01a4648511582ca30ca889c1a103d54446285833906fd443e0178226a21b019c0f490b1033632941348226a217332c81f8cc6a15f02648575109a07e3482883cc45207e311a882c077000a04a2881c6110c1e164a880d0b5187943fe3d386dca1f343e406250fd8f2a1a8287dc7950d2943e634b9029025143de06286950cd21a8409850f5818a1a6414086e18cde1b82879d0f1189a061460050f182fa060461550ef80120de2876c091012630da875c0e701c62e8a853c097214d43a63d2869ca1cf012c05550e58a9611d44cb50b980ca42e2871c07721530314854867ca1c309b403782b303ed1abe3c486aea1ab03ac05550b782a6113a10ac29f063a436a0eec21503ba1854308824704d2430467a508d84aa019c30280c5215a1a5418e8669062a1b0c14f81e8842b423485a8c4f21aa077411e8cbb19ea0c9c85b8c2d02fa085233ac6750d7d423686a8cd900aa42346518205175a403c67a508d80de09b40d4908d03ed437e0be8128a1bb09b416550db84f640e40f450d98f4a1afa86bc06b010543560ee90d38c2a1844125824f21a3026c13490cf8356089a866c7a50e3d432e1fd80690302432606286950cd2431e3918376a18b031435690c38f4e1a4a0eec1dd19e942862de85b100da01bc16590a083bb0774860c605064e0c5a85cc0f7214b031434a86690d4204aa0eec1dd127e32ec06580cf19b208ac1168c79179e427e02a80aaa12703f409c46a38d461e24362501f825201dc500c69d0ceb1e9433e41dd99ea33640ee86750c0a075c63c820119462804159831a9403077433a826d1946336410081d718f124fe04d90b8842b085407780f7213d1f7e04e901e842b01943028315062e0a7c128826d0262328c35281a103d2084e33786c683bb424c49f892f0fc642e465d8213042a19d44f0855909c21f743ef87e10c0e24dc302894303ba16f42d882f114020c5418b829f019609b465182cb19b207a436186690d2a429406280df01c62f3c5d681590096020a852c5fb214a0ec431d854f217f1eec85ec7ad0ef9424e49787e30c0e24dc8579092a1771b1c062866f0d3142be30390aea17309a411141dda16a313c0be8c2d216e33d20ebc1d7003e077285bc605056a0c9c18a50b58c0e05b604c816ca167026485750b1834207a2857c10502e142b613d90ab818a1b6c854c7a50d21429e02980aaa14b181c20384032147348c81f8d2ea1431814069831aa12b01bc13681a903ed28061938cf493fb01ac0444675a12a14dc33a89fe8eef008401981d48ceb425429c8d3d0c0a2744500852b13fa174c27190a10f7a19d43bb850f072a34e2850c605140217ec1788636a13f426c627467b8f6e19ec3d4c7a90c1942760768082a137181c84cc09902e1425617885fb1fc6425284bc375089d425630289e8a127058c6274fe38b9a3f8a848c5bb0b620e2c209844ca11f104c26d508d856633d2845c5cd0bdd42262dd85b1089d421e1388316a0bb193c2bf86468def17a4168813505220b2233cc6790ded06d682e86f8836706cc0da85c48be317c43db508589361342841c135059542062e785eca0ff058c0bb507d8b9a418a827d04f0df141ee3cc90798f5a1b9a83bc79b0cea1c4418f45f18cf61e5c2f850658c1a134c83287aaa0eb1d7c26842d38bba171c32c82d30bf141ce2e685f0a0e306bc01a506f8cf61c32836c5d50c7141ae33d870d064141a619082a920cf1c34378c7b90de141963d6875ea0c717f431c50618ba217ba374c6e9064219d4388505f8f6e41763dc86e4a0b70a6c810c60d20421ba282cc2890535415e2b3862aa0ab0a240f182a68f271e4c2d247498e921ee435946ab8c0a176432346778cee1aaa829c7510eca1c02828c7b90e91413e3dc8796a09b19d437a82a8a0971adc824c79d0dd1411e2c7862a843f09a410f47618f361e743b050458baa0bec1535043803a00c41b55041888610ec0874451868a114281fc09d081a0d141e5503d823200bc0ed503b84fe40e635f87a50db540de0669024a06b1814329903385da18aa818c0cd03254096812844ea05f01c42f2838aa05b01ac076815501090006004800500020fec1ca8377025640ae39290298f121a8a813c38b0a43145c29085c4a04b178426450238c1a1dac810c79d0f5d06be0d681af0b89407e20783caa03b055c08c501b81da053c0c85019882e036280bc4a307e140562d985bf0899404e1fc8424a02303b40a78192a01f03b40358159010540360ab8122a017052407e811aa013128c1fa50078192065a802c5c70bb217e2801c605153d400603583a9010d3ffe2108ffd8e3e1e9439a4451813a10341e1444b88a216d42254ffb8322064c32f84d70c553fe62e884590be13fde24a8601075e156c23cc4790c1a1d247fac7b90f513fce13582229fe317bc27a8fef8f321da63d687689fdb183436c878d0f613fae2dd85ad0ade3fa6251862a9fcf180424a83af08fd3f96249847a9fc717bc31b8fe18f2e3f7e3dc87b682d704340b54fdd88aa17ca7edc5d10be13f662cd82989faf180c14782f305c93f560d8826703fd) (ReplayFast.packedGroup 6 0x89c1cb8c950356098463691bb818a080c01e8a9f8d2a451c03d469b985a341c07b82e302cd18be34d80c4834b2a7c10d821d076e18bc0d251b9985611d461050a38c0e428a8dbc60719f2341481f847519f946d629581da8fbb18e43ee8c4e8777152c1dd41a7a28e1ce20d2c1a7034a158c7fa518f8c0a463a1d9c25d05c6004c00a816707660872890d1211a46100469751b3845632a28d8c691018946be8c88257195146b68768c37034242ea883c6070806101c88351ab8a3a331a8d4d1a904c6099464551a9994609846835109a21234b28d3c22904fd469615282a11fe942ee85d81eaa34746840f7509f84562f0484f8c62a34340e4141519f8f5a1e463c885a4928b0be44a2518d8c0e18148c6919d85e60bec54a4ac38c0e181450a8ac30606297a8cdc255050546660318203007a01da183c2e3060d465e8a386dea32b42a403e51938a1216328c8c25d04a6330a8c7c5270b19441628481f8a03f147c2c646c780c644143ac86c703d20044003901ea20b018c34286a522094636303860514920be4504518b8f121c1a8c4c0c50d221e9436d828297c3330c1518c1097b32f641028be1197d46065678a62a187005c06290c30cc9433e3ac86d6a183316c652901d8136433a5f0cbd90bd6080c102813b18b62f84661832705c12f8609d901d022a2f8280ec2f10b7a16c402c82dd20160b3a5ecc5eb190e2f64860918101fa32041038c5300b240728c3c1ab0495461607e9156a3071c2c3945181827616f42d882cf05b92f6608a8bd88d131a24062517f80aa08f40d581d4a2fb1a4c062517b994a0b8c6615179813645b2870c1a921c145de0b98bc0a2eb451c346517381ee04a28b8c2e3042d45a60498216a2671eb4899506f84ee0c8a31cd0b50c71403630a8611049d2f4e3dd86fb8f5a1bea31cd1690c722f4c8378c390c722f4c4c58207187a30c402c900c8dcf1e643d686e7200545a631c8bd302ae30f28aac73b0e161a3a34ec059023118e631c829f131604448b3813b187a05440ac8c011702312c032803b22d231040c191550d3a1e9433e917100f203946245171874231228b4c2b322d145be3cd87108ce719cc39d516d8362099c113516b8f32422a8b4cc33040a30e28b3c115124518e63028a850c7228e41818b48a2cb17bc8b0c60d0f321eb43d551018dd61b363c686cc82df02640b74a598516296414d509da26e0a6a837cb8100d6013484e4a598dde1c5c3d1908a8df31d842684639950a1be4837863922020c9c50c46f999ba458483786391432181452c85fb05160b9c37c87b90dca1e5c14d908b14ae0b5c481813f1a051d2e3d6874a8c7345942ea828f0bf60b9c37e87030f3a1c5c37a87c3055204948b38638a2cb18145a4506f931617ec302831d062a45840929165051e0b9c37c87030f721c5c37287970f8641848b4906f0532072429b8b70a0df17ec14782e70dfa1e7437a86f90f721b944c5906f208a080414c51698bf618145b9906d22cf16c42dd9166a2cb181452c831d062a458409285b10b76459452b83210e2a1c5c3e1907d22cf129c2265165931617ec14582e70df21ee43728299039214dc528506ba0d61be23cdc79d0f35458e34c80c4a2c331048578c18a0070a2c14d4acf863a2b3c8b09002959f18148b182f306062b3a8b1c60514b20be450c506f8fc60c7c83786f8a2c30bec5065115a1620bec14150a185160a6262fccfd080a341a60ac099044a00bc84d416f81fe05ba3f1c28f06060b9a3dbc7b90f6e41f23eecc370a96311a044c089220512b6076814f0105022686085bd0b621814138831b182a0b2c2568c870402081462f8b93009e053c04444ad927e16c42de860504e20c6c8608c15059642bc876915f062e0c748508607128624bc49b87e30fba45842c680d90a12036c0c79115099212b40b18c4ca2c30fdc208841722c242b40738d351a4e11d4624516182ca12bc6264c1584e2181418d90c1214224fc161851f0b1a07e41fb8417005e426c87690f30c0a0c6c1618317063a30540328ca719d6094c07390f4a2bf094c12a8c7ca2bb105c264515b8c0a0ad418d515981d2439a860d10304e24302044c06b0c0a020c04480cd0a6616328abc06d22ad4236302858d07ee43d281dc27104aa019c30281a1211a0fdc2c685092076444a8abc2b5027144fe145913ea2ab04a407b80f117a5315e06290c30da11b3e3d286ce9773315c5dc8bbca2a303a404146698c0e32c481f8cac8cc7019c12c80c50d2a19a436186910cc61b6c8a85153813609a411182270452066c84651518c0a42c414f8315063a0a0a8a7c0cb032143ee87d90b0a29b1e54361514b840208145c24c57846a08b462b514981da06428a3c7950d0145163038b9f207e2e7289ac067040a44d28a1c065025543de03290f6a283039c062513f853206d4173513d8f721be289dc607207e347289cc299226f41ec2f74bb984562ee2816c04d205944d601d8076a2671b9c14c51318c0a16f42d890c105960c6a897cc950a163462345c7a70d1544b6855827ea2570a7c85851298c0e30cc623850b207e31127fac5a50c1a3fd43c7467b8cf618e2893cd1d088634d25e1cbc308862f32892c7a70da143ee87d86c2a247019c88946898d221e9434440af80ae02ba873c09721cd448620284091a3143be3948673818a)) (q (ReplayFast.packedGroup 6 0x45e419c8c9d80c60ddc1cc8cb698130e5c1bb4be1941a057c6518cbb02be05fc132809100c6031434a87950d422f84602c0631922110c60480f70256050464e4be18136099403180c50d2a1e5435086910f4a1b6c178911101a631a42218be1040a30148d38224980b1a543ca86c30d221e9433e80630066066c0d581eb03d214241519091180a0e348824be180c62f846698c11028204ba634c09b0d2a1e5436186910f4a1b6c33e826500c6331c102912f04520894017819b035607a4634829f0546466460e813b027144be132827ea223026c30a86110446089c11480250356093c8888413224303ac06c51118d221e9436d8265198e081413f4cbb84ca02440bf8063018a1a543ca86c30e460dd465d8c95225e332c10281eb002a0dfa65dc09100c6031434a87950e460ce465d83770732327265dc33900c6031434a87950e46456a651c265012205fc03180c50d2a1e543918cb118fa328c65684432375328e0319110941b057c8d282f10b7a16c465d8d2f013645b465191d122420ec422182cf185a0a8c0b18a0ca3a332ec04d916d19460bc48d4817f0122018c06286950f2a1c8c8e88d230886468461651d1867247448e9c3991a7947460318376a34b181420b91a5239f09bc80f51a5882e05fc8e191a5238e110c8dc8c7d196e32946068141040a473615186c6a38f471468c83f91a39471620083fb1a4d470e12b82611901469620b817f0122018c30280c50d2a1e5439186c3234a46fc65691b704d6464a8dfc41702fe024422191b918fa46ee8d08c0ca3731814135851d0b1946de0318c91195a331c04d826b044e08140cd81eaa34b181420b8063237a0ce41bf83770a120e642c6826b196d468607b82a321ed456e285837ea20b00f403d50cba38a0f2a7fec31b0586114a683c1dd1a0d345e0318ca31a46336468b8205007e0e4c03d4d2d81c603946674d1580720292636c0c50d321d643c5857c82bf057c881446980c642c4117c2051995057e303846902be027481f8411078e0f2c69083cd06620cfc68a803f072634d4048806301ca0fec0b0825104de09c466b8ca11a0a08140bf8a9e82c30fec07286050b1a14242118ffd08e5057e2348d2d08de11dc0b1809100c617ec69a80e507f2057c128826f04e209ac66b8ca11a0a32e410281a102fe031434986950f4e1e5436886c3225a0874858822f0a9a46920afc4691a5a34d41fc80e500c618140b0815f197231b405f817f21e2341418d8317053e0b0c18e8cd7194231de1028a7a98db18142c6850908d234b46368c7704370fe40318339043531de28e8d2088e7018c10dc39706f1057e2348d3501ca0244031809b22da088c1138ca1045206ac63b820319ae09540af912c82c311a46968d3501a2033420a8d2106720e5c2398d0502c232e410d915b21e129ee8d090b084370e5c2348d2d01ca058c048806314f60fe410d4c6d9a5a0fe4072809100c61c8c3ca8695018a29ee1298cd682c334d4072809100c645b41138ca1033606ac63b8203007a01ec33e87a50cc2058400b447388d210546908397019a03441fc80e502c60244031817f08e632e412e821b818a1a4434987a50f4e1cd43688423079a0ebc1e783d3043634545e680af845202ba239c06322da089c65081ab04c246ec63b446994f609c412880d7019e11d43038469236e33f467f83cb0662432a234ca7b04de094406b80cf08d211cc23a818102c60244031860718da441481f83c707960f34198833f237232646678d1d1a1e08140718407007e0e4c54fca9f018946e60c0809100c603941fe90cb018a3424348839d22631e9439a8422a20b018c2fd8d271996325407283fd0342081406290bb0d221a4c34a87a50f4e1e5436d86d10d8609fc10e81e90aba138c8d24c6d94f609ac0698475030246fa53dc6130c0e18448828a7b013a31b253dc605220a163453d847519fa470c28f9130a20b29ec23a85b10b76105420891c308a529ee30986070c2229ec04e841118db0f1c1e58027239d29ee636825d220a11d40c081630122018c30291b91a4e03941fe80c50d221a4c34a87a50f4e1e5439a86d10e461b0c53d858d0a12473468c918f192a0a8c0d081f094f7349c1fe80e501a2035453d4c6d88ea0604048860718da471c04e8411004e0f2a882c06d02c6184c3038611238e0974882809d08220f1c1e591cf81b20cfc07583f4a20b11d40c0809100c6181469380e507fa031434a87950e4644142c68509239a147468c51cd87fa472e031839706f9441604884751a4e03940c0806307fa031434a87950e461a4c3d386d10d221e9439a806d01a229ee06684151a320e5c8828a7b042d47260098376a20b018c0cd801503420de48828c9494f7184c308822914f602ac058805707d529ee69383fd0c26181430883f1178a028c53d84a90841471e23a8181012231b48e091bfa37e19a2636cd2719620ff404d916d044e46f40cd81ab18d9471601380d8a2b7456c67851c399fa09c48ad8ce6a383026c13582270066181c20883ca98db018c3028d191a4e3254636841501ca0ff413082030b1a142485d51bf880e11d404886130c0e18448de809d08220f1c1e5803306620cfc1fa91bf01d6432c06c826b196546f60318cb11a4e026c8b6826b01ca46f2865c09101ca0e5c86551bf84a2095c1138ca4a37b) (ReplayFast.packedGroup 6 0x104406b80d1072e024403180af1a2e089c0d58bc11916330c6318255040a00f454f4bc1872e024403191c31a1d02be20880cd01a20e5c04880632322031434887a50e6a108c0b283cd191633f466183d3079e08148968bc1015e33da68bc4111a2702440318ca51952095c687c1650189342606289590d25338e20a8ce29a0f016c08d4c5f82fe0604682415f8d2a1e5439186930f4e1ab410d847302be33f24acc7a70e590f1e04e83c68efb47240b346a18c0e0ff41fc91088cc7018c06286910f4a19f403d800721750f461e88ff482cb018c34986950f4e1e54356872306ee057e0bf812b0122004c19c816705c646f2095cd2d0c0a1a84095895904da407c881412b8efa05940af84a71a0e04ac04886071932333c68e8c8f040a40fc0be8d27080a198c8a98cb28257341c2b881650256181c67c8d09207e317a683c77d02ca1a840958d0712b23264667825519a525660958cff0efb1a843be860f0c2225642c94d09a35205940af812b0122018c67c84431832340c07b817d028242924acc1650d4218144ac82510b1a14748d582551921256609586a102ca181c6698cf912b240fc1fc8cfc99a7018c3028271062e0c6c2c6831d053e142428e91ab192208148d1495982ca057c095809100c6322c67c8cc3040a110c60c8d0302fa05041d0919482cb1a840b2877d9946440a394c0c50d221a543d287950cfa1c8c03c86e380120dda0b2d10319a6181c350872902ca100437183930efa02741e5833f1a1d1b8e3508cd30256342439480630c0a16342848cff1932333c4ac8317040a0dec18e86e28e53326412a8cce82cb334c30286a10256018c0b283991a0609c418b858d063a14244ac8c99199e0dfc10286e38e520a0c38586e292b30cc419c8c9d1a4d059666986a10122018c0b280c50d221a543d287950cfa1c8c1bb833100120ce464e807b1996081464a41658256059466789591a1309c467f49598c0a16342998959040a3262669c60702be181435084c9099604ac8818c05872e0fec0318c0504e2298c1bb83310672327467e4cbb85860c6a602c3fb0c0a16342848c04993b181c604c09d07953016531837c959f0ddc531c71f0f4a283639a84268d43057c3078611082e164a214c0c50d2a1e54391839707630ce41bb412b9a5a04aa0d2c6ad0da21cb40d2412b82be181c09583ad207e103c1d886a10852347435fc60507fe473c8514429813a181c0af840f07960cfc81f8d090c0a132426583c7079a32446638d1d040a00fc031839d00f61a043ca873908511a861d8815f0c0a04ac2078a0d08120fec69c91cf0cc30274303840f07960cfc1988031004e097404880631932333c68781a1040a00fc1c9807b0cfa1e9433086bf002e42c407980f7053e2fe46128139029a33aa1d8c60702be1814095840f0992132c04e83cb067e0cc41e383cd207e283412e817f0122018c06286910d2a1e943ca87350e460ec4684913b0a1b0e7421043b180c60ddc117c3990726344a095ca0d02fe057c09583f7238a0ec468c8443184234ac0a0822f08f234bc1ff8d2688f309bc8c7422f9842097464a82a3045e1b1a1d8c15f141a04ac8e283f705c610141fc83b10a1a34e413784788a1b181c30283f709920bc425385bd0b62347422182cf159e298c0c68909191e050469944798c0a163428e8d1c8257283412e817f02be024403180c50d261a543d387950d5a1b4439686a108f214340d28d190886308407b812b028234aa286c479141a0974048817f00c6031434a87950d42057c2868c091946301464e8be11a32110c6104ca38c0a473a604c063181203dc09581411a793276303815f0c0a143426484cb141a0974048817f00c6031434a87950d421a4c3d386d10d221e9439a82e3094e30140d0821d075e2f848098c8fa24e3092616c0630a1242ec10291aa9813348c2218c2c97c305fc04891a08a1b104c20b8d2288f3283412e809102fe018c06286950f2a1c8c34987a70e5a1b4435682e302be129c2fd850d034a1df423c83768efb0e6469544798da2024400a833b043a125c2a18478834b0b8c12e817f012217ec302847708de0ecc2a581a48a1b057c302850d0efa34bc20b91ce8efb283412e809102fe018c06286950f2a1c8c34987a70da21ab41d98c0904de323a286ca0d04ba02440bf8063018a1a543ca86c30d261e9c36882e302be129c2fd860517c2325466581a1040a087410b91130aba138c2a7850d0efa1eb43dd863512c92f86506825d012205fc03180c50d2a1e5439186930f4e1b4435683b317c20ddc1cc8d329813283412e809102fe018c06286950f2a1c8c34987a70da21ab40af83b317c23022647d1d306ed3026031860518120ddc1bf83990a12163469e4c09882e34e25f0c063181128360bf815f012228341d68be118d2470464790a307fe44ea647c40907f634e2634c3ad0cd230361fd8cb297c3181c207809d07960cfc1988027207e0bc40318be122da47048d480c50d221a543d287950cfa1c8c68b8c0d18d23242606c06306ee0dfc1c9850b191d2f863038605081e1324265809d07960cfc19883c7079a0eb43348cab193a0e4c38f87a50e6a10846594a0d941a2f841ff84051a4d2f86506826502fe057c0488063018a1a543ca87230d422f848bc8cb1194632b42218c0d01ee04ac0a08cb69947))) (q (q (ReplayFast.packedGroup 6 0x8442eb82a1152a11c42338ff482c342d40b04723854604f43634161885202bc6238ca3067210040578c3901c6058462586070c0a132426580af00c60e641bb8a63189105860578c33040a05841358c370342100404a825701c618e403186070c0a04ac06286910d2a1e943ca86db0e6a1b0c13f828303d2312410882fb072e108c1d78a9482c30ce405786390c0e18142c6853318920e5c0b083af12e91c7e8c891af194910a620b8429215e16c42dd841508a510a60578417025634b420a83f700c630e46238c49188a095c04a84288dc71c7c3d2871906ad1afe05787dc8d5b024c87b46a1815e313c619850b06ea16c42dc852904ca03941fb80630c0a04ac626863311be031434a87950e46472a334c479216a3112330d0cd0cf90ec604c910f02e104ae0c18187185642bc62640f9818a44c434840c380c60254877821a815f34b488180af01860ec407c83f7018204ac0488607199e328c64c820520762574108899681f303e466743b1a2060ec406183f7015e04ac30385bd0b6233fc65182e31932198468e903f1a4e100c647912705460b3c504466181860fdc65180af0802101c69386611a6918c68c68ac28763440c06182851952303433483ad0806469465c428587ee47048dc91c68187030c881415f80c6081414240f9996609a40af40c381f2030c057860504e20c6c1d882530c620a7c0488c990586309407b817d21ed18c606183b104a6181407c846984e20c6c14f8317063a0f460318c76876303e413880c3015e057e302831b053e0c5c18e80631966026c8b6893f044e3264114819b040a095486d40f9a20602bc0af809100c6030c07c9179235e031434987a70da21ab41d88cff015e04ac048860705c6211c0b3801101e6085c114822d04562fe45e38c711946016406680aa876345e465940f981f2440a0b2c063018a1a543ca86c30d221e9436d82052229057e0bf8cfe81f303e406180af0256181c64c815f19fd03e606180af193232cc67f8261013609ac113822302fe066c11480f88187333c057c12b0c0e16f42d880af07ee030c1fd83ff07f21a8485186bf19a603ec1d8903f088633f464a816523490ec61ff83fb07f2428c0958607192233e468c8205238233dc6344165859e308417182a31411057e1028cf681f7181c88540af8c1e1844057859281f3024403180c50d2a1e54361812b040a42b40f4829f231902be057860501f209c418d80fb19460acc67140fb81f6057c669915f04aa46e4648415f8c0a09c418d829f0122018c20b84151922348410282550302454c06290fb195903ee6638415237211e46698469194903e6057812b0122018c30385fb0c0a057c0b29179194646bc20b8411082a317c68c8d2119f232b406282e30d262a4454a87a70a92153431886ad0da21cb41d98167076a03ec07c83d082cb02bc0b2817f02fa317c67c844318310596057815f02ca02440318605076233e464591b9040a095465481a1185a163406780cb225a08a4116909e876302bc0af85710256024403186070bf6181412b80c50d261e9c35683b105c62a4454a8167002203ec07c86e3151e138c2e9850f233e1dd2371c51d185a32421d8c09100c602bc0af8257018a1a543ca86c302ca1b8c65683b100e214741c6839d07160cf465546e38c0a09ac8dc858d0a1246da0b2c12b0122018c06880d7082e105462f8c9119f2098410280c50d221a543d287950db61b0c896828304524634111829f216232b20afc5710256024403186070bf618146618cc702fe40fc20a91b9199611e4652917b1902470c0d08a91152a30b4062854d151e1a4c2e987a70a1e1ab43ba81670f5a03ec07c8790815f183c3088593015e0e5c09586070bf618142b8815f05e209c42c685330a622bb47f18aea82bf02bc65186070c0a057c0bf8c5f0992132c602415f872e0244031815f2322031434886930d2a1e943d387950cfa1ab439181650efa0b8c64582050dc601ea3bec12b0122018c3038a6b02ce001403d80790a7a2f6454941658122018c8c880c50d2a1e5439186930f4e1ab4107812b22f61df20afc16502be470c12a8c8a82bf059405783970122018c30280c507624704135919302bd0ec60488063018a1a543ca86c30d261e9c35686910f4a1b6c33e812b18fa32a4102807b000a001c0b381e905e60a0a0b2ccc3194a47045e040af8c1e18442c980af01ae181420b816518be32ec8784165882e02bc06b83750b6218142dd8ffd082202440318a7b2322031434a87950e460e5c0318165076233f253dc411015e45e41cb8d12815f183c308859301ae018c3028417015e02fc0c08c5f1942335c18b831b040a0c7414f828514f632e2142c0d701a2089c111819b0452436a057c285041e02bc8af846984b63202057c2850c0a035c057831b053e10440488063018a1a543ca86c318a611a464a4c538122018c214428581ae18140578317063a104406883970122018c6878227044606ac1148d171a560954629803d040e01ec34087950dbe0a12695c0d700c6320466590c1067200f41018d2380f619f43d2871f06ed345e06b80d10c0a0c5c18e8d0f044608a42088063018a1a543ca87230d86345c84690ad0a12081410d8c949a2f181406b831b053e034464090c104064432687c063194a31f412a8205231133de171895c815f) (ReplayFast.packedGroup 6 0x1e243ab84b0845f315c10e412b882a11e205fc0bf188e04ac11787dd187a02bc1428b80845f30cc62091c3045e02bc5c08c3d08d305648a4422f8c0e181420b84c91896132c61c8c4901ce0fe40578b8101da019c04a8c410c2a183c18e832f0c6230c4100822f030630042218699188908be0578b81215a11a411490e7176d04ae05f8c47012a310461991c3025630f461c80af1702185430286110c620a146188c37048e080411585fa825731040958c3900ce313488380af170201ac30a860f063a0cbc3188c31040211a41178bb68d23026c7f940bf8c1e184405f8cfd0b26322c66180af172e1a4c67f8d030d22318c3188cdc8d23181c30284170992132c07383f900ce0244348817d1832110c67c869986720e5456746918402067407383f904aa019c30286a121761a4428487a50b1a1b6c13591b304fd1a4e6458d0508ea337466180af172e18c46318201050a330c63186150c0e18446548247045624da31cc26b0b1911de035804f010d02fe05f9102842b0b8c10a446f88ee11bc7fa428581da01ac04d81590c620a14041454d81d60642234c23501be42b2142c01f00964034112422f809611a210bc2e301221b440d28217045a2f3a05fc0af0c2a1844117809b04d6088c113801f004a06ac12780bf173e11a467340bf8c221854117809b04d6088c11381ab049e03ac012801f238605fc048828501b2105c20a91170c721a4c23480bf0a991a4e135809b044e06ac1118229015e2e24875914b225918e60578b8f0c72335a344c04b083314cc043422fa38605fc04880af045e2e7c64a8cb100ce068417184190096403c67344199962332c0578b9f0c2a184c308824b178a08b406f82170da21e9c34980c51a4e0fc41fd89bd1a3210641eb89bb074a342a334c04b201d10a622182ce87971a5c062422f845e0f2c63e82e30852012c8078c868853320463e8c990c2a184c308824b07e22eec1e9822d13790f2e11791c302fe024403383cb0852012c33482e3034245641148689042e403c36b87590d3233ac350c3f922811a268078cbe8cd3470c0bf8091194a32cc65b80e70cd110a620b86070c0a132426584a700ce470c30a86130c22092c1f8868905c610a46678bc7045a27144e08695875e26f2214c06702fe02441fc86a1177e2f2c07380c517c21a545da879508522f0a350c3f905c603b4033806b02fe024407083d3018a2f844de8691045a08c43d28c1118b61cd40a7804f08420e340424689a38605fc0488ca5177a32cc65b80df0cd30fe406291bf0d2a32b43ca842986720e5486343cb80ce470c0bf84290cd20b8c0d086891a6a0fe41e546898852012c23a900f0a990f2e076809119ae039c1e580c48cd3012c0358cb90c7311d42a6846982b24542214c6150c26181c308824b07e210a4171863908d2333c69a822d08ea270231cc6150c22092c3038bbf179a11d44e08bb90a9a18c6027900e8a9b18542de85b10c1e0b1c197863088d3181c1e989bd14ea08b423a8cd688531854308824b0c0e16f42d88605194a2ef465c8cb308ea0f4c4ea8a75161e2ee4181804f201e0b1c51343cb8d261e9c36882170452439a117d1c302fe02440578b8917462e2c5c7806701ce0fe417181a1018a1a4c3d386d1042e08a4116822b16f22e1404b805521a908562a5918083bb0e9c0434165829e04e20b0c6890149057e09c801d095903ee0a58082817f11d467840af817e08bc05740bfa16a03ec057860504da0c6c161917902ca43cc0b086be815f42d410a809d02ca02dc05f80fb015e181c3028c331872077461b8269062e0c6c113831d053e00cc0af83ca83bb02bc61c8c33040a181c10a903f188a0eb40b280c1016e02fc07d80630852077489491130cde0e5c624442982ca02dc05f80fb0c0a11a210ad0b502ca02dc05f80fb015e018c3028c3318720814214809b127e09a41138229062e0c6c0cd8214885302bc0b280b7017e03ec30286bf08d230da0b2d0b501f634b42a690b50852181c81f80fb015e018c2dc85b11866311461c820504aa05940ee85290812142c8d6880522a510a685a80fb08521536302826d06360acc0578c3c885334b421490b5015e30cc12a8c38885342d40578c39188e30cc21483f9189110a610280af188e025407d80630c0a03148a986950d7e30dc3ca82710d8644ac18d4161882e328a07dc0af01f642d462040fb82c203ec117d10302e3104465140fb8c0e058481f80af00c603ec05b80c10256103c64e908906620cfc8578c4318723114619822f007e081469140fba386181c0b0903f013a0eb4057842901f6311464880e3215e05c410280ff0a9910a60b08607207e02742d885bb085242bc0b880310796103c2294429a38605941d680af00c6313c61c8c332252102407182050852327419f8c430726198c337800d03d510a6057840f0d4231220b2c607207e02bc031841123823274018833f2136310c61c8c45186643b401f839301c6081403d867d0f4a1a4406283fb1891058688180af085205843348161085242d40b245fb926224bc17c89428a9b30743918bf282cb470c0578c39188e311461980e3040a05942218c011896060c15181410d8d05960578c45237230dc0d086390a92153404a8c39040a038c03186070bf618140958c4d220e42ec06281650d2a1e54361912d2162)) (q (ReplayFast.packedGroup 6 0xe8c1c54bf98bc2194425e864897eb0e8403c8bf38d0e1cec2134bb584b606840498067223e45345da4be989261cf25f0c06d01b12f76329864697b30ccc1bb4bcf86820dba5e6c27120312f2e27f85c4978f0a2c1724bc58cfa2f0e8748248978300cc0ed4bbf853241e4387831e977b1a8c0f84243a05219aa120c243048218aa5ddd13d0f512ede3b2862f0cfa460c5db4bb9874201f25dbc07b00120dda5cecb9d06252ed60f4829f06252eb68a3807a975310545d3c33d07152e8e02790d6973f0c5418985e1173b09c43224b9786660de25c9c22901552e3e19382d8971717843224b8981fa04e2124c17d01ee450a122c2490c4e091231ec2710c7a0c5a5c2c33d07460dba5c0c05501d609040554b7d8c8609c418c4b7984e20362587c0f302fa450a576c50506dd2b3e18e831295870cf41b743438c1a1c54190434186860d042e24a0183021d924eac07714022752548c64d200929ee32885e1097a19123f1c6f10dc91ee607687b582aa013486b47b38d8a40a409842cd8bd20b3a162c2c50b6e0b323d8c0f70261058604781608f5f019c85d467b8bfa19ea3d6c071204d030e20080c287a309541e8466f80d219ba3d3c09322e11436072850c877702541dd47a584c22f823cec5fd1fc51e5602c903c8d1301ac344441980d610620eec07103b911ce1fd84728f27023c68a478f8c0644fa3c6c6030fc51e2e2fe906c80f7018c03d407780c601da03cc06300f101f6031807c8aab17fc2aa45538bfe154a2a8c5ff0aa1153e2ff854e88fb180423e41e980ce07a2052c08f01490866049821882cf02440b3437b80d20dea1bcc06906f10ede04a83b686ef01a41bb437f80d20dfa1bec06906f907b603381ec83e3019c0f841eb80ce07aa0f7c06703dd04c60328130825b0194096412f80ca04ba094c06502510ed604a83b4877302541dc421d8126087231ac5fd0c690b9630182e488ff180423f447b8c0211ea3c4c6011fc90bae30182ea85d3180c17442e78c060b9a31bc5fd0c6d18ee2fe863a81f701b407d46bf82a21afa3c1c79d0f251bd63ce86f48ed71e743b547818f5a1e3a35ac7ad0d69199e3ca86668ecb1e948d8472b8f4a1e0a38bc7a50e551c5638b87148e071c5c38146ef8e2e1bba35dc7170d751d8e3b287628ea31d943a847338eca1cca35cc7650d711dee3c687808ef31e343bc476d8f1a1db22d2c7b90b491dce3dc877a8e171ee43b944318e1610c23adc70b0eb51d1e38587468e771c2c39d471d8e161c723acc7590f1519c63c486708eaf1e243ab47458f121d12332c7a70cc91c6e3d3871a8d7b1e9c35e460d8f6a18323d5c7b30c191e3e3d5860c8e7f1ec4306473d8f5e18322d2c78f0b4910c639f84308ce31cf421840178ce2005a336c66d002d19ae33580168ccf199c00b46658cca005a535c269044d275607b806521bd2716074804b21ad26f6302905c843f026c10f43c3813a0f0a059c097016507de03781f6878b02741e243c9813a0f220ffc06f03fd07ee03781fa83f301bc0fc41fd80de07f2113c09b044d088604d82208447026c111422581360892325c6050c95191e30286468c8b181432246498c0a1922244c6070911122e303848a891b181c24644878c0e121a1c5c071071504e60368138810b01ac042408b80d6022a056c097015902ae04b80aa8163025c05845078b92141a043c06b010d17e62e385f882d702640b54169813205a2247c607091d02be0579144937705348c2497580de3f52498c0af1759237e0578ba8900b02bc5d347dd815e2e8a3c8c0af173d1df60578b9c8e6302bc5c7472f815e2e2a396c0af17111c8e0578b7c8e3f02bc5bc4709815e2e02383c0af172d1c16328862a8db315ac31544ad80da012c25646d780da054409c46d580da052484946818d021e5436f82828da31bac3c686d88d87038c89a469b85da091a0b2c06d02c91a5e2b7824682bf01b40a7815e8d2b43fc3684693840209fa23cc56f07d511a60bf8067054645ca1d9c05302310c1e26484330919085e30d8629065d0856385873081f7013407d4083a16a020a0d2c03106e104ae0578b92817f14f416d4083817e45e40d28c470fba04ac6228069080230e46208c3d015e2e040769179186e0974876806f02b218c40418c31003a00dc025805104561afc5db8c431802037c1ea818302c106960d28cdd034a02fc0578b9701da01bc0ac8083009a012c8bb8be8834b1a4c05f85bd0b621a540d2846920360b2410b821519e9085e137806f0b7a16c4164851f03f9069634a80ed0d2602fc8bc871f02fe43b403786150c1e0c7419781590c62022c041801f003a013402586970d7e1b0c14f83070e121c1c38287590f121e9c358872f0daa06945fa8173178906960bf83b308f206941dd869a834b069466c8c79033e085a361c06f05ba14d40fd46bf80de0adc09c46978d2a02fc03780ed0c1e185419781590106007c13786968d2b1a4c171869522051a860d486a08d2b02fc350801f22f21a5407580970c2a184435081a9048e02aa350c26f0d3301bc34bc51f03f11a560578b8f173e185430986070c22092c5bc822d138a27041f886948d2702fc8bc806f194e02bc5c580ed02b21a4c0414215842a339a349c04d00962f740b98bbc8bf706a40ed447987f2101469c4285870a113a062c0c50d2e) (ReplayFast.packedGroup 6 0x26418d8e0911ba3922704c0991c5a0a8c70490929c5b35740a08e889c13058c72748dd9c860b8c71f47d9851e02643ec829b02c61b9471f8e4f227a0a8c17348c385ae4174063883b893e064a411c3af0aa50c4e04b809b0132382476c822d1db5059606780970052026c09c884502ca208c1898e2d0636426c41d82d71016230c0b1878f037a070c122881c90770c4c067884502ca208c716831b0ca6426c2f0900d1076230c147849702c60b9c38087511c7216642eb847b11ba129c2bf86449c73211441181650626403441d828f019e38b418d909b1c72230a740c03900ed20be32986488627208c0b28845005204e40678313105e054474045158a2a1712740c86f051e031c04e8e810e060b9c0b1904d11853a0604c87c31d02230c0b18efa9d03027404c84332136123c47284a70f1521be32a9018905f00a409c80c7107605447404823908a031c178886f02ca211441186590ca640ea411c845005204e40b28823105e058c178886310760c0c47285e1213e191a856c60317760baa852c2ed012e006c04d802b206a315c126509f8ae220ec1478097013626f446e88e109c6427c40e82ed214715a4125509f8aba084417585510ef61bfa411c0290272417484d861b1046218c81dc83b06062392431c2d7203120be461882f20760bcc80c82d710c50aa639f876d09e50596014816505520bc409c909f02a2085a84fc84505520bc4063886f90462fe40cb483d8ef61542411c86f107a0be4411486f85e60c0c4375093918a0c0c4174cb199621542154c0cf108a0594716831b0552424a460c1631181424e145909b0922049430187810c1a1bcc38182e702c6424c417509b813a026421984c3091d203e3018780855321140b286290c4a049404b809b101e0a3c2e8824b05521bcc83c86fb05320b9411988169c5b1b5401486d7012e026471650938ba20aa20dcc603037142463878320901f18a43128097013620e4125880ea11b41e4850504d9856065a71cc125212105960b2905d112138de74481731c7105960148845019e02640b283131c6e208c0b18e5117f220f417c86d71df5394606381969c6f049480f886082cb00a409c818d02c91f3682687bc82cb1b54422882d113217441478163024a423404c802902ca1b5c09c813b013a025c04682f106060bfc1808e3708aa1f3445d85e10ca619242218d7d1dfe383c7288efd0076037403c8401215119e633c87a2a123058c846c2e7209a1bf241cc55d107141b6145905aa0770bcc81d505d813a026481ec433091940ee43183030ca62312813c03900f245d43c9501f8ba20a3c1799068a033176c2fc4e37812e026471b50138ed21e042ce84f4a01b176c32c85f8a00b157c8b24e818bb617e432b81969c5b3bec71681731d0138de7438f0302e638da800c267036207e27fec98712f20d4c4b941b98aba08443d4913d05c906de0db81b90b893fd6049825322c53fce0d481f898030cf46004fef8a160df27f2c3c518123f8e2508cba9fab025420187649f9f038c0728f2a896713342594fad9f5a0e747da4fc981da2e8a3dbc7b70f2d3f1e7f785ee9d9b01b476644f989c213e25e7c05d179d3c2e1e983cf1bdd0b7e16f85db1e15314e62983769f3337dc0a08dde9e17066432b82d985b217e2766c07108953b1e20a86449d5303ac6fa4ea388ea0ed2714c3a1073a3b3269ec7630f5534e607283f91a5534d600f801d052934ce04d826901b134be07880f71bc134b606583129a5701948524d2780ba14140ed4d2380ba00d2690c6510c89347625e83149a330bb42b780a704951a56129827b0d2a45a268bc0d7019a07e400f808699ff103467f4d1584d20c4a689d0490e21343e1818fdb1fc2418a685cfdf0c69341626f84f49a071d8c3e041238cb218aa08ec123003a047267fc345071533f63b5877e99f3159431543738bfa1cfa1b4c36900420dca67bc6550c5533d6254849309a1328e2ac8ca285d30be41744cf1826a17a42294ceb8bd20b22673c65f09b5338e14482fb0551337639f877b0aa5336637e90492005335e2f481350591334e2d1829a999f17a409a844c999712a423e4cc784d20c5a661c65d0c5532fe27484e7006932ee21984889973161c06c4cb7a2de0c82659c5e10c9132c63bd873e995b44f43594cab8c061ea4145913d05d532a62618648994f0a2c1754ca583560882651c0950126323a650d1610bd9326624d8c958122023c0bc4c918dfa1e6c2f64c8f89c2154a645c2690635192e2f0864a9903019c393911b0426447c00681ea98fb025c8904c798942123263bc057015931c6171830898d30f1c604833f2011318e634817d18c531a66348ea3030a3c2a634c18302fe061c7544c63830205fc7634c5f81ca03740718e2898b70de4330807a98af17240ed4c538cc201e2626cc4d1f420e7c7cc4c4d87260e647ce4c4b809602b2624c10502c9310e2608c418866121a241c10502d105ae241816a987317843234c3180a24002616c183054604a2615c433093e12dc2434c2581fe05a2610c0e100860f5c0524c1da2321a9260cc03d00f5304660883fd080e3f1a608cfcf07f63f221a4c4bd09b50aee15882bb068f0d241a385c4981b460c1bb422f81260974171822e8d47128c1f54469854611a435181e8980b16143224675833a466433a81e89803)))) (q (q (q (ReplayFast.packedGroup 6 0x3b3481d82d50fee01c40378019004a218c41983971efe14dc10181db1e9520ce037806b003200946d1853703b6364c298883290c714dc0378019004a076c43c8f190a7a072443b4535a00e196443182d30a6a4172826c289177d3d7e29b836e90cb07244324f159e2a081c7af47db80e201bc0358395074236723e8c07100de01ac826909305aa1f443fb87db1b423df41cc90af8a7a21c284fc07100da113a469c53d0fe11f6e3ed8531114521e6298853d10f114ee296853b10f120ce0e4883303c6234a3e8d04d21260b5476687d1213d42b610082031b6d428e41b8298a13f01bc7c08019004a14dc0ed853100d6427c7a882031bb1427e3f28fd3100540ce8cb827e9fa701c40368ed51f960a8c2858fbd16fa3f4a06ac0d500e201b481984c8a1271f44846c0c9033141a610281431cb135b66b6813f1ab141760118019023e1f54037806d00d641746b581431c814176037806b028204fc6ab4535a0ba14d43ea889508ae21c282ec7f711461f6e0f188288fa31f4482647cf8a621f3a3e8c2d71a151f3e3e787db0fa14136766903b81aa01c403690190c9a13242ed90338866113a3d9c7b303e140860118019023d342e06481928ebb342c3ae44cf8ec6126c2674ff985f61e2c18f8f878e2a1f0a3edc1e30fb53d5608a87d49033070c0e488189e4708141018f2290f320940f188789e7b00541bf4f2f840a1f3a792c019004a076a78ec6830e4a0e5c1bb800900f119be33781ea9e3705f40bf90689e1f419c1904eff86660e441bb4edd84c607aa76cc421175b2eb439c4ecb809603a40424ebb882a0e2a757c5251fe530163278c048da70cfc1e146678bc6191a10cc6670da60862721c1b303ed38e623a81668f6305f43d84e2d81d602aa713c435069a1712710c48508a138560c18130988712841df8c429c1f03a40434e07996e17ca701c411069a0f123a7c77b0e9d365e63490169a7b1dcc37249bd822a247a015c06f03f200ac06c474988f61d240bc48dd8afe177c32248cd8bd217123f6c55f0fd9230632f9032909b01344fe482f89c213ca416c5e9089920862f1830d105d2046219848719fe114a3f6c35309e51f2e2f48448834b00740d2441985f60c82189c057016507867ab8f6b0a963dca0a2c7f30143051405088111042059406780c7012e006c01581f70fda20b40f081e3109e1064295884d03b207146c58e1501ba3abc04c8edd013a3cd442787cb1042033c04682a31e5e0c6c0be862d0afe0c4c79e482d9022025c04d8f571c3e08b47ae40a1814220b445a48bd85e222462ef89bc910f0bc432348839106381c1e78e0291070f4c1ea8eca905b051480647d79a7a1342050c0a110590c062518d968143205c0508301115a22643eb849d1b2e22023ebc2110aba0a3c0dc90ad0606058c45d88dd11210c060a2881706020a3c24881b905e2085a180c8170142051418084a3093e221c4608e0e8603124418084a1117a058c466828f0aba38b2180c1451106028c04b809b1c86388217fc5630fad02864168817028a059424d8603013a025c046809b0132389c3d587810ec61e647fc88ad051e126c10881b91dd63aec7108f8706020bfc05090b907f2100c2694e278aba22b2711c7810f3217ca707c09d012e02647078eff07a63c020a2c1450fe6205a70bc2f117f1365e2b38e0898db17448b24bbb8f3217ba46dc29b11ab1bbc3d185ec9037156c40d48c38ae2191a422c0970036026c01581db049920e627a88378eda1baa3f9c2ed0fd3025c04d90a28fa70a2408a829a828b051442242858bca0a12189c40518d9051618981450ff600ac114801b03aa1fa4067802b03ee031c00d809b1e1e3c6c10287d31b0d1fa6067802b03ee026c3f487f31b2e081c7aa47f38136388a3f4c01b201d1f4e29c8086828b1fcc0a286250c36164a0a2c2290056006c0ec83130fe605940a288b5019e026c2b887d30fd220dc3ce831b11b6071478e4837845200ac00d81d9013620dc0e283271e3920de41b85d1051e0b9437e86f5054e078c2bf88d48fd308a4015801b03b20bc471c801b201e20e23e9c2290056006c0ec80cf03ee180c04d87e910020a3c2b088c305ca0bc471c87d2918712445dd483186061e72189c229012e006c015832706260b8c41881d51c2d0c4e114801b00560c4a3f9c165028a230c3f9818d05b9388e10182011b4920e6067802b03ee026c7878f1b0fa6361c10287e8906308c41158e268fe70cac1968327019e00ac0fb88311c861fca418c6030fd220c441c849b0386387681090a08fe708a400d802b03aa025c04d87d31c721724315856b0fe6028c70e8dff0546388a721c211115938fe2f68e0da11a1e62189ce0d03aa0c4a706c097013208c41158e0c9c2f385c1168f249c73070c0e588009c5b084485647f383861fca704c09d012e0fc246ec09d013212e424548c3819e0274302831b01051f6604b809b0132058c05183131c1a08ac70547d78aba221a3e9cf1d1d560a8c787414585ae1f4c0a2882c8fa704543eb414580520b5c00d8119019e00ac0fb80c721ae05943ec87d30fda0a2414d86ed0cee0c9c0a288c31c82081472248c39c5a05041518e76828b05146ae82a31aad1f6601482d70036046406388c303260594067802b03ee0b5c3ec80c70036435c46e832717f123760b280cf0136) (ReplayFast.packedGroup 6 0x39406143d181c60f42020c0412241332e0c08e38989f10247f74c478926332a3d3c25d0f4d0eee20283ba988b0fe471d44f98ab213e261bc2fb0f151a2607486888f2703743c94c338122181c04a8c47207e31140498c3722f230cc8e08c4f0b7216c483f4fcd8ca63f32877c6572031206e2b1881a91bb193c46e4e0f8096383a355c64d0d55439e285866ea18f02440498ca6a187105c13580d8a0ff142c29488a4a0fb180c39f50078f3617ba7e9c1a903ed3f4625b84da9f9b0c343334fa1838a15846824c53805e00740ed47298e52000c0078c5297bb17845ee4f9f803a00c41b74f5f835207ea79fc0e30cdd218e2e182ca85bf0c9c16f437b86660dea337c8630cdd3cbe2f0843309861122792c4c319753c5602c81209c6f38dc7844c4b892e246a130c19d04c207a20a5c0e91895046e02680fd0296046a76ec50503560762768c0e107fe0582767c49720fd3ac62768034899f17342674e3d8cba164a71dc335079e0ed26ebc51d1d7536ee78a8205225d35ce2078485099135460829156907720ec84c4aed8042046244ac1a903fd1b8e02b80aa80870e6c1eb804307f60ccc3718efe90bb024407b817d21851f2619983fb18421a3488d83768f8b01441d480848ceb064c46081908be3137c2f787990ed2467c30484f286db142c76e406180da0db403085f107320e5c76a45f180da01ac6ba83951ae5133e2f8863488d30754283432da2d2433c7fa42fd853e3452030d07d01e20db4037806107320e4c1cb813d05fa3e047e1832d031a3e8c07186c3040a095433e90e921b23c947a88675033a0a7c0f587db1fa63f42196c36d00c20e5c1cc907d1f4601bc7c0813d1e5d0bf6886836d05fa01841cc8397033201bc7c08fa3040a202217ec06106da0e5c1c98399071a01c40368fc30896129c267806f1f022bb4863406180c20cb41b6806107220e540358dcb071a0bf4458802700323d7a17ec38d06da01841c8839500d6372c0378da120fa04fc038806d00463f3422584bd094e1f5457688b7031a364487d908b10ba42640ce82fd0f46360c234871504020c8a196c07100da112c253889480c30cb41b6907d00d637641c783fb1b9a1f243e28e3b1b7603c4035806121f2023c04a8d511bae0f8c8774e3b80d6039c6db4dbb80d605f48958d848f8b0a7c6dd907d01e20cb40358dd906da0fec3e280d300de368c1518dc5063238ec1c6838f1b9a43cc88583489c7736ec1b6907d01e20cb40358dd907f61f1480347c980de01ac6d182551b6d1f16037806b1b4601841938db71b8a095407382a3030643e43e282d10f912016327862a865b01ac1b6832d1b9a0e3c6ec432d8276032419681928a0316d42e182ce865b0e346dd806b174a20148798d81065a0cac280862a9b0304ec616c0c903212e4e07891428fb706148a1436d9b0201c41b68fa107423e7a1b6d13320fa36040718eb1027a0db43ed820504aa1b0c34286e117250db6758813d01c600ec1c680710fb60814361867d0cfe43a434586bd1e4a439c1b68e3b074238f21b6c19d004e00646168235079a073c278836c985b01c401280a5224208a41168c2d043e3c7a758c07100da3b441d08ece985b01c40368eb11e7e03c461651339b0201c489983a1073e3efa899cfc1073a3f2a5c9c0c900322e4a898c2f921f544be1018f269b0301c40358dd300d601c40118fcd225e42646c0512f9f9a22340b188409f9b01c4036844b094e12dc44ac1991f9a2252895c02302d143ce013801921e544a62ae8ca0a24f0a7c09751238bca114a890c23501494466258875b0d4d44563d185f2a22718bc39d8424a22306740f4510f84223f5a742c6ef05393a0e6ad8e83072e3a12886c4a71d99442e069865f0ca20c62884c0e3040a09543b28d2b0cfa001403b4dbb80e236ec8848399072e3ed2884cfb107423eba883c1a10f5d44162b081cb053a13ee41b84faa1ff096c89150fb8f6e422a879c4a306d536ee038806b1b7637041ca8dbea1e30e446d950ef8192006405650eda29a07aa844c07100da42226ead13720b1353e6ea83d51a9d436e1018f36a18f436c7a8507da0fa431a7bec59b05351f6e038806f1efe1f6c7be50e79e960e847a450c7a18e01c40358d611d2a0e8474b50df84520c7417750db84061ff2863d0c707320e5c74e50c780d6431a86ac5ed0b4a1e5a863cd67072a3592860c725223640a488f800b228542ee270855909e942e62df85b3089d42c62429098a12741e414e44cf8be6133c3d0508d87263eaa576c02700322bb283ec023003204825c9cb9304fd3c962828f2499f3172467c505d8b9a18d281dc5f30f421d8c8424fcd88aa22c27d3c2f920f93a2e2f9855d22c137760be90b898b744cc3cc48d383924282373c6e70be521e63e88dba90c700540038c5a90670e5c1ce8e8a8fcb35841c78d5e8fa30e5c1ce8fa68a03009c00c850106dd14ee0ed85358ada18aa0ccc5370a76066429a806f003200940ed87d11e32081c7b147d184061f3e1028f2c8a771f3c46941998f9e20cc29a80c903321fdc169806f00d6368c00c80250a76076c6c982011b6d1f3e419806b0a6a1f44038838d10c640ec846887905a601c4037806d072e3b447bf83270f9e3eec03a82a30fc921e601380191ba60e3c7af8dcc90c701c40358ddd072e3f32419c5350fa2)) (q (ReplayFast.packedGroup 6 0x4abc2e24957a53a4aa24aac03b00f1251e4aa896505e625c24a2c957128a251a6d7cdaf1b163c8c78952bb8386082295cc45514d14ade0e190a0a56b2ad417c8a86a567032c18b52b18bd2457a957c291255d4a9e06580cd0b1936be9538daea55f0a4c01a495785f60c0c4ab52ad84de07e2955c91508b22b7a884c06722114aa6532830314354966492925916694a9e10382011b314a962f484370526171291dd23b1695333e09a8ccf089610d41c550838bd2420a951c135058948de91b8ab4a5433b1409e8dc49b5f3d747918dae8e5301a4394529f94ba0c0c509529d85f60be4507529b8dea1ef294cc1010206171294bc435069d4a56706908aa0bf417c8c94b67933e078c5b3527fa4fe486c89dd13b20b94a4e00c802700d601c41b883aaa02f10e41e243bda02e31a41de87dea523273422d88faa51f2b8c22d8922a51b04e422750a38396428a409c06110254a2e06583188a9f13842a752898bfa4a1e2ff8b48a50b12f446e51f5839647d21a4c6510691493692687a8a5073e1c31b528192b21cda93fcb2b092a2c0a7f3c4e30aa11d3e2a7874f08f93ac62ff84951fcd2d465a884f489d713ac75847b78b9a1eda93ec56707e927fe2b0855913fd49ee0738422a4f3193c32452778c9e191a93ac64f0ccd46ae8d5926a865b094c19650d58ba24352939c5610ab2279282bc64f20ad432e04e90caa403072c900522583924892938c5990f113b0609e8ec08ebb1d74268526f986e417e82f8e84a4db159c67b526b89c215428f3c1c923cd49a616a85f8a41717fc905526783964792932c6010bfe2d5241ec73f09c220f2931cd130535498614e86a9a0f21aa292fc1e30a21497641c829887b70ebc1ed49d781da022a234c46913ad496e226844f0826132292cc45715c9495e2b882f10d55495620783c6a4a710d42e25251875a0d441f5524f8a562d0a926d05108f5492e2fe85ff16e549263c087bb0c75491e20783c4a3c7129c8f14cd785a2335a922c4a70c91490e92185630ab62792921cb010aba274a166c1350599490600f803306d548be2ff922ea47f18042ff8b28a47b17442e78a36a4772cdc22a8ae6a4730a242e882a6a46f48dc556431f84ee0c7a91bc455154529562e685d10b9e29528f4c40f082247a269cc0951a7148d627481ba9fcf1ea48288fe6900b17242b28804a4670cfc1e24cd399a611ea918c1c3053148be2fe860116c148b60e18e84a4570cfc1e451e98c9a47a2851d1f721152d462cd90a2936f424c2f948fd936e1f4c47e49398396072449c4b1396a212542498b1296a32d4424c8b0ca453126c24b8b50a44f01d40a35225839624da911c49b158937562e88dd4a443070c4ce521f893a126c5894b1189361274588434d8aca0d3290ecb2f13be3e844c2521b965a125458252198ab6156457e52178aca45241e352038396480a90ac5691c79484e24b849b164541de83b85eea423173c8b2520fa3962d12906c2fb209944ce24d91329f8f15647e3882ea17f276485f9206a417408c4174fd98dde3f62388c76b0e21482602e836ea40f15cc2e98634a1ab0a2486a52058946136a901c1c3130d48060e489429fe3137c2e78ff0a3ff1bac3b68d04a3fb0a242eb85a4a3f741bc4c651f989362cc28fbc79920f20a642d08ff0a3eb072449a51f3822a24728f8c5e7059547be38a906ea3db10cc3e551b7a36e3f6a8f5c5e5070a11228f4c5d90c89479e14491e5a3ca1bac14c51e589c21db427a51e38c8a15c42a751e18ae2164a8efc5ff22c947760e58e8585120a6258ace850c1927de39f877b13b111a62ac8468869b00cc010834c93b3138c2b9854e93af275c2b0855f13b1275e4fb8563162911a62ae855b13ad0d361a6833f08d1476e283853906d5476624d849d15f5475e02a80aca3ab127458151d3893a2a9a8e8c49d1601473e2ac9132a397173c2f751c9837a0a628e3c3c5238b10442c951c3839234128e0c1c9131546fe1a2840d078946f62ac8780a33b467451851bb839246e62ff84e10ab2408c27a51b78512316a8d9c2710b2532b68638cad193146b630291aca363400c14d8289141546be2cc9062a35b17842e2517ba2f61bf2091c2ed024546ae3bf876b105d46a63278cb2a34b1934890485980c221628d1c2fb227d2bb60188aeca343171c32b862aa33310d401a4c8f8ab2323a8cac1350895464e2ea82fb0c6d46461a68c08a31f1794224518d8bca14a25ddc5ff09c6173c8cf8bbaa09f0be4845904f178d4626208826b044e00cc604513ba2761ef28c2c5bf0b6611228c0d05f0c6d45ee3cd9072a2ef316c2f951738bfa44ca8b8c79b0be53df63c0873d0f3241247be85eea2db1b9414c5093a1261e628afc4370b89456e2df8137021d2da65b484a916bd454e07380f89f5b3eb46e04cf78b8e33da8a8c02103b545262088e3ca28b0e1479741238b8e048a3b0c7610be506d665381b521411ede3db85ec8aab138c2b98554a283034c01a513f996e3f6a89dc79b211544d639e904920b144ce3c0916a90e30184438512f8196089c0178168a2431764324510b81fe0482879c26b0b2533762ff855909c2337283fc5fd0b9a32827f7c2db19d91d2624b87489db3039476c4d0f8baa343a117c17f045d3c760728f1c9c7710cc6674e3981ce0a0a259c3fd096531c612e8c708187) (ReplayFast.packedGroup 6 0x12f425392210b8e12dc595849723722d1a910c5c90b8e488459e81c9131948862e4922103922abc59f90fb05f22a02910c967131e43ec17c895a8e53174489b8e84886305942189221071a4e3c9bf937719c2094425b8ce907f642cc0728729187605fc18a8cdaa443172430b85c70c3e14fc9c580d90b07160c2c94bc180ba27c65e0836e927324e491089f08b43168414c520383921e3a344d2030b921a2449a52038b92480a9cdc5c9009e076c0d581d70c46187c707824a8d1307244f04297822a0a5c2e38924852f4e6c47681c90c42187c14b8351273a2484299891506a60e7c1cd891707ea1a245d0539d8b9e44e41458904852f23b40e4939d1242173c14b85a322714e764768533122a115448e8431124e4aec482539b8b9226f29bbc6210c2e136a330c661265517c62b09376886318841a44017866e10c400b429789be173c2f785f10f320a5c3b484f6a6ff188430b937f01b134361cf83a11a194e66053824e9fff0fec7ff932aa72f0f8c1b84d25a6560cc419f837707f634929cac3a317314e4e0c18b92a723137c154538f8746337a9c6c0e526194e2e310861726fd482e2ac920a996f174465b5389898e30129c3c9e703962cf29c2c455165d4e0e2e48ac2a7030c0c537537f8976136a84fc5a70b5a427a9bec36917314c8e0239322a6f70e242254e3981ce38e22f3c5e7059d1d3e2ad83af092a1d3a9bcc28b04220baa95dc1c92529497e2eb925ea203440495d531181fe42c27ebd3111fad221e2b88886a6ef072c5a84d919b220e647a4537582c61e3a9b9c1c916a13e761ce8f9ca5634ac401a46798606174445b8679211522de0f188b684f74d44103827aa14717342b090a2a6e30c34333818919714dbe2f48135089d4db6254905ca6d7127c84c53698c4a18a41255367993a0cfc041536586060a3c1725363826a056a873c40921cd4d8606e807aa4e309ac11348c78bae078c463463589523f7c82892710c694d7e32992f70c913e1e7c38418a6bb07240e189b4a6a300f49a8535b807a01e29acc02f02314d5e0db8220a6ab06c434c427ba32e09ea9a9c5190b894d4610380768e1342d4384534f807201e29a6c28f05cd42ae04980911c1538e612c90ab1c711a560cf822b0d291c7638e868ea69706c413381f6823f013408f5349801e00543d75347867e491a99fc06500ce0aaa34dc5690d35090e155933f00ca090a9a2c49f097212228fbc26f03f92d468fb859716a147de8fb85eea687038c819807aa6830fe4211533f854e0aac0c19142a67b103c1e1533b8b8616dc22647bf8ef21efa99cc437089d4cde24b8780a62713843b6877b262613d2715c05d1c55414e829847a9b07038c0738d828fc717543f14f3f84aa3cfa3e6c5d50f9a1e2a54fc063153d4cd62928c00a66706145c95331880e3bfa997c3fb1dfd4cb604d826701b14cae200833906ed4ca608290b0a64f05440c9532586520c943154131830a04c2991c33307220d5a840d0810e1d4c8692284d0a63f15a481a531d81c601ea98dc68300f1412e8258176a63330dc7c38ce2a62f0b6c7d2531585e6233a840c6fb119f0a2c17348b7851e0a9a37cc4550df24202454c5e5119e228c76685e1094e22dc89d857311514c3e09d8192919f176c45848c98bc201c403688758866130c22948498c060a2c2d247fd8ffa212446780610a7a21d2463c28f05e60a9a424c06110ea14e4463930f1192173c2f7879920f2234c4245313a4d206f4988c20f048d4c3e030853310e949ae2e1844e9e3b0fec78e4e3984b238e2638c17f18e130462538c108a9f15642a752698ab249aa402c605100920be2ac882e8083037c02051218c9a448269ec49f1a79195e2ee865724d143e681f808288df180423750c180ca43e2834c06521810fbe101906887db0fbc31283eca61b0e7401f80789bbb02446ee530b892a1cf2890c5d90c8a09c489053098bbe162c323530782c611ea982c1bd2607083c12253018c4e164a97fcecf2096400a65bccb70bdd4bf614592fb822a236a65cc58519710efe1df8486a5f312fc60252f7861e0362931d26319c54bd625b92f395c611545994dc19d0e370409e8ec2a5e301444fe43f3812e02741f952ef826e113c95e844ca5db04dc16552b1a55e4ac2975c5c319d54ba614582f90dd1043e2da85b7021d45060679140a5cf17a422752e58b8216cc16452c3a58628ea971c2f30dd14b861499098a5534aa456852df878e020a790c4e91e41494e2f49252a5bb4a9c2c952db82a2112a8c0c2f92302428211cc211047134f625b8cba8e3f084495b85519a7a1542044c73101121c7a964c28b25b12a56300860315294b1e2cd9062978f083c5e3515f8bca457a790c565258d38ae04e92c89c4b38947c28e2b04623cb2712cf21045608d47124f219c3608b479052d985f20b9a96bc2c7059a0b82466c43311994b56183848aa5a7084417252d184ee0832044c93f011208b439752cf83560892966c10502714b2e10881b4a5930cfc01a52b9a57229fa963c01f0066476a608c4031821327664e808286970d2c1e152c5882a112a961ca3308aa2882374c6e90531035606a8ecca58304d48418ceb04da07e295fc2710b194af6209838aa5532a841798a5a99c70be419047e39d0a1f8c67152a192ee267c20e8980a53b4a847444f238bce))) (q (q (ReplayFast.packedGroup 6 0xacc6f553b586720cd46f88def27670e946c451078126441a9bfc2011bc637d43d7c21f1a7e18c46f542638a16102488d914d06f200541b6421f81ce098c102839721cd066e12a80670f5e44b40cd81a10452087c6f351cd9bbe35ce2218df89aa335446f5472b9bbe3e648e643e187c237b40bf81831bc24ca46ef43e197622ebc3219325062d0c661fd83190f0a1cac88d873506f249ec198937e8633103c04e806f04b2039c1fd857d0c5a0f841bc911b0e7249ec21383cd0996491c6b980311bc205fc0be8ded1bbe09b416180d90632062409c43e197622ebc1988333248e1f7c6f784a107c212146f0817f02fa37b46ef826d264a0b0c18c53b185be37aa9d7c2071bc54eb66f593ab82a64ea669f928b873237da16fc6d702a204146f0818102fe37e46f6832705be4a2c25e81948f0f09941ff838b088614246fc8df70c66061c2be84b30eae1e1a955c1531bd53366285833308120dfa31ec19f045645a466c88ce8a3718f45e684da8a2b146c28a4fc38746375a6ecc64f1972164a6e6cdd91b9a0e5c7e14dd9871e0e4c6ec5259a4b24aac22d845512392b2e22c8b2e94c3294c56582f31531285e9d48a17060629829d4c2fb05f2282a9d3c43b088206ca954c52723ed255e4ab92a8a74b4a7c17c82fb140d4e8e26f85129c0310cc2264dfd87fa2fd2118cdfd046208ac7004dfd9bfa08b47564ceba55e33aa9d0c11511f53c2e7858e8e9d334e8474c83d51be94e861eb83cf1be52eb60728bad25a9498e9318ceca73f00841c5539d80ba0dc2813c0dd204d4e6e19a939aa717015c2e4938aa7370f3c96a854b272f1cdc4ac83b6a72b016c090538b867e4e5a9c1d2d518d54d7e0298120a5ab0f3c9a05283873a34c27f7c5c71fdd2fd60728bf4a4c707b45f14bf183da2fc2910c15703da2dea8f3c5c705b62e428cdc057270543ee69590692127004c1bb4f87821605a2758c3911229369651e8a8905e62ada6c4c051010d361e24e8afe9133156c7584881893a126c44083011131211e3008603108d35167c38c369a6f181c068809d01324b5263cc231045a396261fc30d17f1231624d834291170a2c9314857a2364caa40fcc3f103e35041158d46903f08b41188d888fb3215c462888b0fb2207a61fcd451b0e08d46d24c178866123a605c1c92126422a603c03300620a525ffc56919ed2efe2ff855b093a1e025dec55923cd2ece24d8a7e887300c421c816918f12eae24d8aac9717182c9b94b77892e29f2382c6050e092a2e24b849b15152ae624d849715712c3e2618b8a8e8f0be49418ce2851b0a34089829a8d9f126c3c046c585f2420467146c3a2ea1e4a344c6230c3e026c04b824b01410dee2d386230c2e187c221838507064d7c1978297a57e164a0f6d09f052e04442d385ad06f61a240f6815b074e113a0f6c68906f6169c2d681ed0706113a230c55f16a107b614b81590d1207b41bd813b0b92169c30b861f0b5a113c22684a70746164c2b886c3272a2dfc3628b9527261a7c353868b0e8e1174230849b22761b3c04b80eb19722d2459f91bb131d1b3e5d086210b92187c5bb83f507ae30842f88afc8d8b2e8425386210b8e187c17882710c8631f45bb83f507ae2c0c87d8b048d871a241bd85ad0b4e113c1c286170c3e164c1d1844d03da0a5c09d803b15be01e433e86cf21d22eac361829f0d8a0acc1388c7d03de187c31083f51846301c60d8bb3040a0f5c4bc46c5852e04ec2d385af059e09bc80081f91fe631f4017819b02d21b149c98c0b18062ecc5ff82310f4d1b1660b8b0f187d1b0e14b813b0b8e0b6c8fb831d064e1b143614bab852e04ec60780f1272604b4660829f16fb0c9c5be4adf81ca038c66646c58cfa1a1487486e12726308c6038c0f01ca08148cd46c39982322407182050d860954340468986f6169c2d6844f0b8e172430b861f0a7e10c628e859283db0a5c1bd838d0b8e169c2d6844f0d12172429f852524422b7c1d08c9706f60e3414b85c708621a249108adf074207b4168832725861b14102898d08aa2612362ccc10546308a0f6c37b071a0a5c2e384310b4e16b4227868924422b7c1d085c90a7e14742928509027616bc91b82db053e0b341788bab03da1b148148c2303df03c409641a3833a068c14c41ed83da07c40f781a3040a2efa5d5c2631a6d07b60ce820303d92b7e2d685a70862171c22785c90a7e14742928509052e056409d8b7f170e2eac5cc80f104c62b7c5c282db00ba0a7c5c1812d033a2ef2910c159073e0e6c5d04adf82b2171c168832725860a8c5ca46898222188c30f815b1c1e4e6c62e824f0d110dee14b8151029e488414b8151029e2e4401d813b19d2039403c867d0d0643343a28adf06a211742668cef06f6349622183aa86f717242e3853f088614241bd8ce095bf0a5c0a8814f172204ec01d8ce901ca01e4343873b0cfa43342188cdf1a4a110c9c78cef099a2b7a692cce90b4e16b4670844907f63494995842319ca4dfe1e69246a4432e441d08ce888630a5c09d84cb031a062c84f922102a2053c5c8803b026a10c41cf845d0e8a1a0c03c80e519d148862d385ad089a129c25e8297031a17242e3922126fe2cf459f929515014dfe14b818d0b4e16b422684bd094e48849bf8b510ab22d2425386170c3e478489d537f852e06342d385ad089a) (ReplayFast.packedGroup 6 0x37d43398d3e87770a846fd82a50052008c10a80d90d32379413280db02be3aa49df90e71a7d0a9610a86991bca0424083803117622ebc1528df10f5a0e9c1bc42a58d32379415083bb1bf50a860188105020e042410a8029004603645d88baf0d32379428a93dd01b608bc6f680671bc2024413282a50c8637e40c083cb0eae0a849f58df2854b0c6c15a8dea8543060423a92bf0c5a12d210ac6991bca019c0828de1012209941fb9353054208546f883bb1bf6105c20882a51be90eee9bf8de8842b0a8434c8de526a637f46f383f7019a019c0828de101220994209840d082a37e46f98dfb030211d4317821507764ed41bccd3f040a37a2150cdfd1bce04146f08109054237c4209840d082a37e42478df321ca37ea150cdf50d3237949a98dfd1bce0fdc03381051bc2024413282a11bf6105c20882a59bf237cc0c093ca854306841fb81051bc209941b6850b0d92441c8c18181054237e419c840f1be50a861fb93bf06f108be0828de101de00bc62793c10d5e08bc20b841127e237e2117cc4f0212041c5d88baf0a2a4f0435781051bc205fc0778031005e4fcc1178df3044e1f7c6f384650f0d08be0188c4f27e64d4c0828de1012209940bf86991bca019c083810927ba458c86793c123161abc077802f17622ebc113858d1bce18b431f81a105c631c43d385c5045e059c15282a109ba157423753f3820a3784018810927821abc077802f1bf24fac9f8cdf319960b8c66c53eb98120f142508488a7bb4f746fc84031aa237ca9eec4430c7a37c29e0d353020a37840bf86991bca019c048826507964e5c6fc93c107f6110c6f853c1820a37840bf809104ca1a646f2806726a60f2c014802307ee3aa406c539787fa37d2627cc4f26a74f9c6fa4cd9844e379a627cdfb020a37840bf86991bca019c048826521520f2c88f8757223604cc9a98df119b2313c6f7838d25e24ea29a9c1051bc205fc2218df91bee18cc2598df4a153041c082840b081237e48208df08d334ef434c4fe5975e2ec42f293528d3300bc0fb42659fca094401781f71fca1a646fd826527b91a667f28251005e1a627f2cde504b6379c1288dfd805e089a6a8c4111fc90b7e0c382df056a37b257bc38d099a0ff439d93c095df06140c081871bbe37846f68aef02763542577c03f15d313346fe467380c613341fe93e70eca1cd428693eb079a114423280c4895f2ec45d793a71bf237dc2668dfb0362379c12f809307fe4f9c019801f095e0e2c99a838d074e37bc69f80630ce640fc21981b3088e377c7cc818521524c32339c3ff1be63a649f5854b066a4e5a257cdfb1bce097c04993e7019a10341c18df30a9612bc0438d3e895f13341ff806307422bbc53d8c2b15ee2ba421384af0ce54fbe1ff8df4a7db081498e53eba7ce37cc74c83f9084144761c7911ca7d30e846fb53e781ca4f7a9f2cc011bdd2f661c78bd884c30a8c13053e3836e089a9f0c0e327bf057c69f53dda76e37b29edc52503f14f666f38de31bd20914115892ea5574aac86b53d7881237ea9e3c00f1bce0dfc2849000a7874d2c0498de6a5eb0a7c0fb4fc981ca2a7a77fc3fb0e72446c77f415fa5ea37c46f48df702be18f61fd8df482bf03b46188def278637949aa8eff0c7a1c9c6ef821302be053c14f8fc9278e378a97ac3a725e94f561a3838aa78f06740f482011bd14bd607693c6a22709c46eb8415005a03623c3c2e302cd15d66fd83ff01ce142412880d7070a1e1c6ef806503061ecc6f282671bce3fd43ac85790afa152c3198df31bf215d481f47b383060194151800b223e43dc8a6801103e1002e005800d0f6540e6073825104da09a46f28de70f5e4dfc6f190ff20721a4a3c3c3870f0d15d61c385750886377c92384851bc237a46fb809304a20f346fa817d00ca039c8a9911308ae37722bacdfb0812102c2028df11bf237cc6fb8385207e12dc2618531247615d497a8b468587377c1618dec84ff094c115827ea7a72ec45d783fb07fa37c49d38df8959f04e46ef427b84a608ac567827a989306140c08ddf1bc2312410dc21b1a7d345e1d385251a2e0e2a9e8c1691bc14f3e049825d223d348e1a08d22a79b060c6f582b71bbd4d56128825304aa09646f38de526aa37ea997c201033a09540738417082237e49978df2a797447c88d93bf26554cbe04a83fb00d24efc99587272236084c88f81e9030a060414f8ddf1892378210dd3bf1bd2039c103803d00f619f4866821b1bca087c997421ba77e37a40738207007a01ec34286e10cfa433410d8509201e4cbe6fd8411265637ca807cde9040e039c12c900104fe08ac6f3421b843637cc20893bb1bf521760768ea91a7e4efc103803d279118f69e18de504aa03b40348c311bee37bc1998deb0c62403c6f18037033a08046fa83fb01ce4cbc42e87210e4e449410981e9053e0a8c6f6863d064e4f1668a8de6a7874f146fd826f0a3e07e400f93c2a78b37a49e280ed21ae03b43e28def081200840458df7071a3bfc6fa911b01ce1ce42118427079a3a6426692471bf14f26072807aa78f022c9e2c1591bd54f0e8078deaa783039c21353bf872a37da349c22b0d251e163d78de50352039c3c2911b0eb2102403493bb0a1240047f98de704da3fd46f681831bbe07ec9dec2b71bd54eee1cb840906f94ee67e98de2a76f)) (q (ReplayFast.packedGroup 6 0xe749cd421b874637bc6fb838d02be34fc5778672836706cc0fc421387f60e3c5cb40079be237940038de3043637ec10f93de800f095403493e707ee1ebc6fd8411082e37cc6fc809506724efc86480b7030a377c0af8d3f26561c9c8c182130d0e01f4003813b045d086e997821a836337ec2088df3082e37e49df8339012a01a49f383f7035206c46f18de704a643246248185030e0b0a10ac4af27b507fe2098bb1175e37a422193a71bbe3e6410a867d21d207ec0fc829f04da04bc0c18dec821302dc08486bf1bbd042633e82a51bda43a40c1912701b6032c08481ff27a63aa2152c0cb1fe6378c06d82b312ea09ec6f342a1807a036c03d8265840e37a2131c0b702763e648ab8dea84bb081412a93e1016e451c8a6807d03ba04ec7cc822f853e04e20f5d3e1084d059e6f7803f074208145d68df30d0e1cec33e90e90742081405b840d19fe30046f78af71bf2110c6ef8f9902ce450c8588d2e82cf03040be83bb1bc104c66ef81830e55043e6fb839921c23d7c6f682b71bbe3e640c190fa821b0cf47e1410980c625d444a8de71bc6024c12e803d21c503be9d381f8816f00c405b8df1021e378407783f7080e10046fc8df3090a3022077c023005204c46fc80ef02ce37ec20b80d91d5208bc07781eb26a604346f280b71be204246ef806504ca057c9df8d3f1bd22edc13187272306084c34381dd024e01f2131c0b71be24efc0b38dfb026237e4117815f1a7e04246ef826500ca03bc9a981eb176e163c20b810f1bc200c499583771be60ccc24283c31bde0f7c1f0422f821a37940cdc15f06f1059e6f480b71be204346f2815f1a7e087c6fa40ef821a379405b8df10212377c132935301de37ec28587b31bda37a481c8df481df04346f281091bbe0994077827104d637b46f3818305461ab2086c167021e3784086810b1fc9059e0cd8de927c204246ef826d1bda060c1338de70126059a0cdc10f1bc20434018801d004600a40178bb1175e07dc0fc85191e4504c6017819b1bca04c413692f5033637940848ddf030a0994077935321ee024c8bc8de6826337b405b8df101de04246ef822f02621a9c8c190fd033637940c2806504ca4d4c87b93cf278d08be0cd8de5053e042405b84a7021e3784086802f224607ea0cdc19b1bd107ae017809319b1066e9ef93e10212377c0c280b71be209940178205025a142c6fd819b012649c46f3419b8212377c132818501de3e64695412d99024d241bf410f821205740879339016f057c69f822f0a1204b414f81091bbe09940188bb1175e0a846f282a31bda37ac0cd80b7030a05f40938df91bc2104c193810b021a34546f38de9034208140f590d90cfa0a9403e419b854237946f4826527c2098c117850902be34fc10291071bce04246ef812d054637b414f819b06db0c7468a419ba7c2066c141800d21da1b7a150c525045d098e117851d27de37ea117cdf5006208bc1c5838d0212377c9f382a11bf20db469f8f9904c603040be8de1074637bc98686870e76108c1e68e211d310eee01f93e7175a108c6f983cd1c41098e018810906da34fc7cc93e71bbe03bc8a1826320520ffc3418dfb261a3f0c6f7436d806208bc1b642a1a7ce04246ef818507fa4f7c131c031045e0e2c1c681091bbe09940778263228634ac81480032635098e0848f98845f04246ef826501de0fdc209840d1bf237cc6fa8185012a4f9c695815f1f3234fa096c1091bbe0994077812d07ee104c2068df91be637d40c2809527ce43da096cdf502be34fc6f48df70212099409686a520523e6410983a10d0608540ee8de4842b4f8498693351bdd001e003807a83bb08149f68007800e07a2096c1091bbe03bc7cc812c82cf0994077802f21ee0a7c0fd415384de149c0ff829f0f61042613280ef006204146f08091042a08bc0ee8dfb04e209ac1378de91bda379c6f293e105c6019c0848df1088637e46a88df31996100c8624109842a07746fd826f1bca09ac6f381a104ca00740658de904c6019c0828de104e237b417193e1020e08bc048810901de00bc5d88baf27b2054c0b386b10d5e433c1e587a7080e08a46fc81d9088a2f2a0a9c21503ba37ec1378de51bd2099403393e1045e04146f0809102a618f48be415388ca08540ee8dfb04e204141358de11bda379c171801d019637a41378de504c64f646f581a104ca054c69f80d7006200bc892871b0f4e087411481d9181213c42828df31bde0ce41d78393007e0d620a9c15321ad098e10292ab1a7d07766f481dd1bca37ac0838109005e0adc7f281fa83bb0854065801d04c608149bf8d3f03ba37c2131d3e104c637e420582a127bd0db61d3838a854308bc03381051bc20244132911f2236458c10982a11be2142c79e836c854308bc0828de10122099410a80d70212041c0188bb1175e0a84152c38d0f590a863318a9f0a1200fc9f24263a1524f849ef822f00ce04146f0809104ca447c2218df12516098a117c215019604146f08265004600a405b818102fe37e46f68bcd02be09b46fd8d3f1bd2379410284431be24a2c8734215820a37841dd8df1042a06046b942158052008c10a80d91d520a846fd8de907fe0a9406d822f1bda1a646f281051bc202440cd83bb1be208540828de10122041c13280310a120e2c820838d18020e9c6fb8df91bde) (q (ReplayFast.packedGroup 6 0x24c04a800d1bce37cc0848de3035638ac6f7821503d619f486c821d1fa6379210ec2a303d1085600380cb02be34fc10281f71bc907ae003815f1a7e0ac47544109818600546ef8ded02be34fc10381091bca0a8c3f34109a786030e6f680c302123792093c007019a049a084c109036302440b3cde1016e05a2084c0151bbe060c00380db0196057c69f80630eca447c33e911b02ce04246f48def0562081c6f18eaf1fe637c4284821282cf3aa40034109802a377c0c1815f1a7e018c00380db0eca19f406680c9018e02dc5d88baf1bd237ac15782b90212378c093c85d266a37c2084c1a91a45030e00380151bbe37b406d80b70f4a4f4200acdf702be34fc003801507423aa200ac0151be2110c6fc8df702be34fc6f480c31bca001c06d825d0e7237d41fe84cd084d0056084867d219a049c6f480c31bca09540af8d3f040a436405b8df507f60ddc00a81e9053e1b5c6f5412782be4ea2084c15f1a7e37a40618de5040a001c06d80b7021204e409d93ad00f904260af8d3f1bd2030c6f28205000e036c06480c7016e2ec45d7829f0bd204246fc843d1bee0e64150807b00fa378c01f8215035e348c6f7410984aa057c69f8205000e101c75493bf058607740048c0d0d91030e05b80c3277a04e2061c00701962ec45d78135018637c421f84471c85030e09a813b1bd2001c06d80cb02be34fc061867d26a24ee2061c135027637a400380db0196057c69f90cd1bd64eac7e98de3040e4d44084850906fa102428f8dfa800f001c6f8821d0186104c0d88df8818737d40038df100e2057c69f8de90186379410293e1045e37b46998de7024e142487f90d90cfa37dc1318bb8824f37d40038df102be34fc6f480c31bca08149f081271bee3e641d0807d1802059a093cdf5024e001c6f880c31bca37a40af8d3f088637dc6fc83a1099a097439c81ea845f0874003822f1be108766fa8127000e37c40388de90186379412a815f1a7e08149f080b7043a379c16f8def007e0e741588a9f0cfa025400690d91be607a4206829f1a6637b41518deb0dae377a16fc21d1bce026c6fa8127000e37c40388de90186379412a815f1a7e4f84031833d05be447c04a8df3081a34cc06c8ded04d615d40038df1012a37cc2068c0085bf08746f3809b1bea001c6f880711bd20b7c18c838b1a6603646f6826b0ae90c660af8d3f00c637a49f080c31bca09540038df1081a37cc10284131bf23f5436d8283063a08746f383331bda0c643168cc6863337a40618de504aa4f840af8d3f00c6049c0038df1081a37cc04a862f0eb637d420983191bf10cce6f480c31bca09549f0815f1a7e018c09380071be210346f980950c5e1d6c2098df91bea10546fd8633063312cc6fb421d9bea049c0038df11bd2030c6f2825502be34fc10293e100c6024c0d091071fea447c28490cf0eb2451c1588def067a0b7c67f8ebb071637cc6fd80d70a9638e410e857b063a0be45da8dec85bf057c69f8de9018637941c6825c856300fc1ce93c8845f060c0c391cc842b02dc09d8139056237aa093cdf5272e37e46f480c31bca09549f0815f1a7e081409381311bda001c6f8807107fe0fe46fd8df3013a2f32093c0071be2110c9cb8df8821f0a7c05b813b024e2b3a003cdf506ea37a40618de504aa057c69f820527c2087c003839707f637ec0878de7013609ac06c806d1bbe08543e381d8842b060c1178dec821f030c6f2815f1a7e37a4102825507f64f841cb866f0a12087c6fd8375000e043c6f68271042a08bc6ef8be1013237840c08df904cf190c95f422f84e205f46f0821b813244ac06c42158186379404983fb02be34fc1cb8de904aa08149f081d980c62eda087c0c31bca068404983fb02be34fc1cb8de904aa08149f08063176e0fec0af8d3f072e37a40618de504aa081408781e90d92436433e93ed00123032087c1830665030e6f493e102be34fc03180c304a209bc133826d1bf6379c6f680931bea0ffc0ec8df1072e0f846f181a90f0a043c284857d0af218cc2a58df91be6349c18c911d1bdd043e0af8d3f1bd24f84061825104de37ec1338de71bea07646f8839707c2378c1ff8093021e37aa0ecc1d91bea030c1338de704de37ec06b8de927c2057c69f93350a4a37bc67f822f1be50766061826f1bf637a46fa82671bce024c1368ded04a2033c9f0815f1a7e0e341f08de305be076410d8df083b30e341ff93e102be34fc0ec85091ebe08540d4806f02be34fc05b8037007e00d46f7835f03b507661ef81d885bf37a4061825104ce379c6fa8093043637c416f846e8437057c69f8525043607fc6fc446f82be0dd41d543e1807a081c03d86850dc209fa16fc15f1a7e081c6f181a91a4d08569e68a9e8187030c6fa41b185be37aa061cde902be34fc5d88baf042a37c41fd81b10a12147c29185191bf609641ef81d9040e378c6f5878521c23f4c15b857d1bda0abc6ef86330b8a060c6fc80c31be6103c24090ca83b34f840af8d3f058600dc004803f007a11cc6f78de30e4e14140d486e1234e07621efc15f1a7e19f486693ba836308546f88de902be34fc7f98de3007a081c16186850dc2403c0fc81b10055085629282150a4a105401542df85be06146ef4379807e0e745d64333853e4ec46ef42c3872e4f22152c3a1099a2fcc9e4422f880a) (ReplayFast.packedGroup 6 0x10cc3148cbb090620b2358c62910b9102e20586b095df162483948b7822a2412243c2ed116e2bbc2438a5d0c52217430e8fd10a6e14e45448a872572468a243caef116e0bb4314885d062a18742438af706063f4429b853905b648dc7d24af78c52217455b448795de22dc176862910ba0c5431382f3090e129c25b93190a7214dc91d9316890f10cc65d848702ba120c3c7844d202a112c0de8345081a40bc1d185068cc7198c61b4aef940e18a442e8a3d05da284c17c828b086618a4362832102ba1c3c38684890df63f7c2538a3905ca150c31d4acf8a724b0a45bc8b7142f28d42ac8a38919b12dc34048b7959e23345778559116e18a465d8a1715012bbe2198629150a285c45b8488959f0bb45578a618ab22aca50bc5d502ba187431383030f1a1c0c3e191e10c6d2336314885d119a156459f48cd8c522d2442ec4330986217479248b7894e351244ac5b7089d21e617c87b690c7285c530485d8bc220f6241844c906f16dc2d785bd0b864f8a291c4c71d8d12360b4848c8873174c29143c1878210e211cc55d04711fb61ff927a8fcf126c0bc47c987f62f62044d0d301111a8e2b386a28f8f03749a747b380724d823d7c13f26651e9e037932c8f4b15a439344418ca211023c3c5e127111e1604790aa8ebb0e3c3e4475b8ad2093a3acc55923c90b6632a82d88eaf15948ed473f8aba499a395c60711991c9e176824e8db715648d546bf8ace4522358d11917251abe0758c768d5b016483846a784d632922dac5b510c5049e0938dcd07320e541c88dca824f049c353839f07363742353cfbf0742371a093c1271f811a6643c8fae8d03196c902467384da07f2337c4592075198e68190848c87175c45b463f8afe3f3231ec4c5180918ce2b48473049d084e8c182128c5f3e84388906e8bf307cc0dd45df89461c122eec49702c6493229ac5c90a6916865fc8b7914f5167626f855f20461fb22c7c0571c5916268b78ce28afb029c1de4127824e3f2a2bdc2ed0cba0cba2bcc1cb1a0915d60b18b628a4f0564045452389c615cc288423b814612747f6823a86bf13b41134295820e0a52118c35f046237fa28ccc07068d14562ee82d50caa17e2165c3ff22a506ce16482cb04da06ca284d067054d13ce365820a896b072425a44dd898638ea211c3fb084512d639f860d0eda1bbc25a44bf8ac2072c3b49079096b168427a44b38e2a338a257ce0d20e5123e55a890b09030b5480c447383ae076c2b4918688df147c8fb44418bbe12fc1f0c5890c890f7e2e791388337103c0cd43bb9b960f4c6e4437d91063b221afc09f04623aac11a8eb886670454490431981d602c217ec3f5094230241f642df973a1922163c4031d450ae66968196855f1cf42ce84f28207040c8cc42a18abe156c5b8427b81d6099602980ac84c7178493b425d89521d7210ac1c9042a0a7210fc04f13f908762b3865b1fd107ae2ac883c82cf08744c8821f0aae07ac0b3822f8c9e164a10fc21d0b9e2d3c9b9852b169908760f5816714f5085641b84f683ff10d41c3844e83ef0164027815a82cf059c0f5c5cd0b9e2d745b0852b0b9a2d642e6899b0ab2166c0e491e482cf15fc0b341b18ade0914127862923120fc20cec3f507e2066e19f8c0882cf173c593415f8c32189c19741319b8204c472381431add04c60a0813f1ab5049e6e6839d1ba5043e14492fa821315b428340d584224d92061c49b166903062e085b3058d02de45480d4802b0ff40c3876480230f8c9154007a4b23a1a002c00526aa37a2002c015000e036c0af8d3f000a03040088ea907fa0ffc05b8df91bf637940988deb16fa37b2008cde902be34fc1028de51bd200140af8d3f00224eba060c005053e030c6f280c1002a377c00380db02be34fc6f482051f321b1a061c0071d5202de31e8df102be34fc1fe83ff1bf237ec29381fe802306a400380cb03f23abc28f93d71be1001600880b71bca00149db815f1a7e42541328de2800b02dc6f28011000a04ec6f582b3171d001600280151bbe05f40b34005816e37940d880151bbe001c06d815f1a7e018c8718005007a43046f1829f03d502de0088deb064e057c69f80b71bc6067400380db019600440cd81090cfa43640f4829f018637a413d93c4818702dc6f1819d0336042433e90d903d237ac008800701b6057c69f8063021e1d9419380c2821302dc6f1815f1a7e00f40cd8015000e036c7cc8076816f00540af8d3f1f3202da061c093001a379c17e81e8816f066c00380db1bd202dc18e86810336049a05bcde90336004400a8ddf000e032c0af8d3f018604240c28df91d52049c343873b016e37c410f8dfb0c860c5a05bc007002a377c75481851bf205f46f0819b0192031c0af8d3f016e2ec45d7843b03ee08541dd8dee842b017419e8035088206ba0fbc0071d52057c9f48d3e824f001c75480db02be34fc9f4807c821337a400a8ddf02be442469f40c3802a377c00380db02be34fc04980b91bce0bf436340119bd2030c0af8d3f0022081c10282151bc606a46f24011800e036c0af8d3f00c600546ef8ded0306042488f914d21fa049c6f282a3043a004470a41eb8352001c06581f6824f030c00a8ddf1bda060c0af8d3f00c6001c06d81090eca19f40f58def01963f4c0938de28213030c6f680151bbe001c06580c9016e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc21681c7037e199231dc2ed05b5146e25e861d156e2e7c0b68a5d1556058c94f8efa8697414c9a641538bd60b6a07bc16302ed03ce31382ed02a6187431484db069203dc06980f3094e04ec55b8be1091d0b16228834b089d034e09a85e900de01c4069844f062e170c16640f382a6187431484db069212ec0c580f705da0d1c0b6863b0f4e04d4253813b058a056428d831701b222ec17c80f31d11146e30e862721e6054c31483490c3a136c25d818b01ee18ec17683470f4e0b143de8251019e18a40ac816d026a0a7c0c5813b173a146c4b882f713aa1b1c1718e7d1d7e36b47c787cd1eb51b1e7538d851dd2360c10286c693ab3be41718f8492e33c247de8e891d8a3e5c6e28f750f9b039401d820513a91ef630e86270f6f09bc2c942c582a6187431484db069212ec0c580f705da1e9c09a85e902b61ef4162844f25d609b42da42c5858a00841c08086858b04d417687b703ee01fc02592bd03ea25c416247bd826a17a40c5831701b24bac951802d1a2e113a3dbc0cf255e2f2a3d3c2ed02ae1e9c18b8cc704da420c14987b68f4f055c09a86230c2a4b9495192a50f4e1ede9af8f15048918ee0a980f70c3a1204314834909b6129c5d78a89099e2a1a12dd1b3062d03de0a986290c3a136c25d84a706920d1c0b6813b05da188c30a8b9f0f6e43bc0ab815102b203dc12d8a891a8a281a12dc4a704b603cc51e82f31e123ef47628dc50492039401d90290d063c7403c938d1f760e347dc843b18020cf429687ad1a6a0dba079c2f919c63c247de8ec51b8a1c3c386809101e62bdc07286fb1fbe18ec83183ff0b3634ac12f82e484b7394c74482f905e6058c52440f782da297455b8a1306063c247de8e891b8a00ec07283030baa0a3c3e6906301ee05f412487bb0f7a40a437d86f50d063c7417282a700ee4e347dd825b04063ee481f8d391e8221e602e850517091ede30e8b9f0c52136c253834902da189c43c8a1114ca1edc5334a11943a28445078be1a3c2133a50ecd451542369489f4879943a21e4179913f1e124c642ba4879943a21e452481631b4a3c2243cc87905f2291c0b18f08943b2f8450e8a1b0f6f4a7c3db4be1956e343c55a4bd98242056a5cfcd1d173d2f4e8219394979717a486e8cea976f03747404af782fe05f4762415395ee18b41a3811d118a12ec0a9806d08862f2c74b806902da394c03682ed0c52188c30a86270452453c33a901b18fa0c5c74e80db1ace38dc00283fb1cfe00e40bf8257172e05845db8e9a979705b408e862d05da453c63e8bcb062e38da3d8c1151235054e57b862d05da054c959819082a70d1c462816d0976047457b82ed0c52188c30a8627045219d406d80ed01d638dc5e58e531c9639fc6b3815304ae39dc1518205183a1ec25e5c8b705f22ee608a890a82a7188c30a8e531c9639fc74e8d67000a05fc032825700722e5c74d8bb71da205843c98e9f07f61a3474b90fd274e054a5dbc3cd07ae1b4c7484b9787a62e5a57bc6290c3a136c1a384bd15ee2a225cbc3f902c105de24b81770d6e1acc824905119a52bde25e8bb525fe2cb2563c4a719652316314861d09b51ac682590028cf7045449243478c3a18a47e8834682eb05d4362443185e632da1a3cac70bd2172c176834708621ac457b85fd0c52126c3d4913d118a4e9433d84a7197605744678a5c918b17f49d288c4886329fc56385e905da10c41a386b10bca2bdc59a8b31146619e44c24af7966e4a1c55b849b1b4a0d0a563c43105da1ac41a384330c522bdc24484a7172e2d2c3588433032a2cdc544860309361e04387875f0f322adc5449085158e48ec09a8285241d2ed608a89269763180c1798342972f2bdc5cb86290866122417683470862129c2fe80c30c3a189c95a91e124912e5e314843315ee1224253834705da17f45cb8bab0f021eec82e8baf8ae22e7630e9300972f18a42198af70912129c8988bb3068e45ca57bc34702ba2bdc2538b97173a45cc176849b155a2ecc7d38bd325912e763588b9d175b126c59b4b9d8d622a2430183471c3a06f40ae8cab041e1eac35c8179013e09125cbc4310d622d2c57b84a702ba10c417683470bfa030c3c087a90f7644f45438b93956a0be496392d895ef120c7004971998e0912218c83d0d6210c241ec5db086634f425b883c88630bb41a3843112e22a2430e8bb3068e17f4306871505da297420c896b140d25c630e860312e212048ec8e1d0c1a1c5429b8ac712ce07245574ac799c6369419049718c0647644b8860d0e2a04544938ce3121525c6145905b1756126c4458b3692db2eac17c8bb288630bb41a385310861121e14581c90eb110c630e86291fa214f462183c10bb610cc1c58449089e129c241903d075a121c55b8bab25121ea47ef8431096a2ac485f8537158d121e1d6848712da2a1485f8a8292db0eb498c82f912da42fc2e98b33093619ea4b6ca3712d712040ca4487a5122a2459b828b0936416c1a18115124e12046d2443192d625c4903896c868f0d1c57b84b705da187431385930a661ac49538196868f2bdc24385e9086618a430e8627172604d42278347207a10c467f4347898217a421986230c2a3e1c1a387ac97270bb457b84b703292e3e597855916652df648f855912452d8e2f5853e96c32ac42b98ab2969f45ec9644af7890e) (ReplayFast.packedGroup 6 0x1b9489e905102c606d4909878908fe129c2a486490535102e3018b2f130a2e3c25a43d98a72066a14dcb491652058c964419b8536066c1a380d3242605d4077861d15de0f645188b2d0bd217cc70387a105e21d8c99043d9833605d414d8163051617cc8bb8799037a1ad437d87e705d6027c981429b82ea034c1a3829b02c62c8a14dc175068e034c909819b07b20bc45a7828b0c0603bc30e8b2314662cdc2f48649094e17cc71187990df61d2c14d82ea87b3233c8b886fc833705d4069834703362c8c0b183d90f1e233c37e879b130a07242f78b2f0b9e14ac59843d98336034c089811702ea03bc2f592c30bd2187417882f905ea48ec3338229068e034c9098b231126225c0b1861d0c92129c10c8179013e034c1a38b2302c6484c30183d91c3a4c1465543d98c3a192425380d3068e2c8c0b192130c4618541ec8ca7036a1c040de8751048a11ec135842b27c50f661078245037a42843729051053711f42a48b3284330a2c30186b70d661aec8249051227a1834850847b08fa0bac2168549033e08620cdc0ef0bd6034c96185e9068e484c0ba861d08aa2b740b186c52476071c10582f10c92129c0cd87e70e921adc2cc90068337129c1a38add02c6034c909828b013e066c269875f20f21bec850930505d5066e04f86290c4e0f6456983f503360fc2147c70f0e261ad43a587630fce11f426980e1172d082e8408320838f180c70e860d195606f435d820f048a027c3f3417585da29740ba80ef140e082c1a38a7d0c02034c53f8a8b0c3a388c0e38fdd0f42381c3b182f119ea199c544420b8ae20d1c53e860105da29740698a7f01de281c2f4817515161874711820b038f29a429c81c684173f743cb87a11c0e3f7c3b182f126da42149228a8882eb034c95c895b02ea4dcc29c8a8082eb05d40e3ca810ab22a120bac0d30a724ae2077c5d10bde03bc30e82ed14ba1e7c3d187790e2a0c8420c82f115121784323857111222a0c542895b01ef138c92f40ef81a60d1c17684311572180c2e885eb01de48dc2f7879915661e042ac8539155d03be069834705da10c430e85d10bda1e843b187990df603bc0b18aaa81df2ae49a6878d05e22ab455b8ac709a1034e1a382ed0996071c06980ef02ea082c179829b0a360a3c28d861d01e60bcc07b879920c10a3e84886fb269a0a3c2e88f1b02c604543a38d450816407a28dc61d01e62d2c33286c4853705d40e3820b05e60a3c30e82ed01a603cc07783470a360a6c372913d269a222c2ba459d8dde1e8c830451b9baa05d2105c1c70c3a0bb406980f301de05d45448a8705f632da0bac0d3038e0d1c1768a070c3a03cc51e8a3102c61b12079c5e102e903be06982ed0c3a176c07780f3147a05d625e82de81e703bc06981c7068e0bb4079861d173e2fe44c782f30a6214dc0ba86f3118e2d745b68163240505d617980f78df64d340b18b2c81e703bc07988c5097a14dc29e8a9914e225940e48e850dd61b343bc80f70a622a6a07bc5d703c6137c2898399041503be314861d01de129c26d40ef838e351406981c701de0be450340ef81a6071c1a380ef140e0a2c518817502c64b6438087030ea21f0c8d7847a81df034c503888b038d034e2ce83470c52187426d851b01ee146c314861d069203bc26d82ed117612ec069818b0b46036228dc59d038e18a430e84db094e03bc298834705da338c387870d0df63f7c7d38665172503be314861d0c4e136c25e84bb01de032c2ee40ef81de04d431186290c4e185433a40ef8c3a18a417680ef229e146c5fc862709b612ec2eec58d0b250b166ae81411c9103be07788c5094e12f430e84810b3a071c1a3866502c644c459640ef8bd203bc225844f097a12ec2e182ed0c3a189c12d82cf00de1874313859304de3fcc63e9001048903be30e88c5097a0bb431380ef25ba0642077c8c5097a0bb430e86270b26421c2ee86270c3a30042c98571027603bc1a385e9118a05b425e84a700e216740e38229059e4a8c0ac874305f222ec16286a316922cb45828b4509c61d3a3a1cf071e0a35fc77a8ee50d8f0954073938d040a40ca077c61d0c4e1edc30a862301de23122eec6290c3a423a07bc5dd01ed19960b18b2a81ef129c25e80f71659177646284bd176916761a3861d0c5203cc2ee848109b612f4917811d16ee22dc29e85370a62256c5408a8314d2137c2ce821514e60d441cd83910d4633fc74a463b8b82456a2eecb9d118a12f45448571094e44ec54342c58bd20b141a28cff255e0d9405490088b47187431385828a830064011806b17b1146e1a4831688bf4af485c41c78c52187426d834705da129c0e38aab14ba242c0b1811502ed071e25e82ed156e0bb41a381c715550d2e0fa92a2838f125c1a5861d038e12041a384bd245e129c176845f0b462ad40b1851b08fa15043c08cab0f7641742a58ab28a830bb430e81c709022ad41a584a70a8e0bac38187c320ba150455945478a922aca28dc2ed0c3a071c2408ab5097a0d2c1a3922f094e1d4c3a887030f821eac653905d0a862aca22fc34b0c3a071c2408347097a48bc25382ed156a173414581630bba11ec3a687530f061c0c653854715650d2e1768a5c838f04ec1a384bd094e03cc1768ab70a3618ec52e84cb142617ac1818aab10be216c4b3845f092e058c3a1834b0f1e)) (q (ReplayFast.packedGroup 6 0x843ef410f89460d22064c4b91a4102de26191a480e3180c2ff8a6c80df130c226406d8ace4022030c3bb1a95006600c8061215d006600c87f680d71dac3a940278b862252011c5d1021d00664388019016e2324458806b004e01bc168882920c22234011849110821e643a5910d115201c4036844f08564c1a037c7d5003204ec3fe8841116211647aa86e680d70064064930f0e9100961008b868047006405b8019004e42243298d0b213e150419585f70c550066013865f0e1a008c00c853b20423d540124019804e14e417680c90032128c0568632804b01bc0358751004a355c1008d58804b080c1038e6a804700643868023023200940ea853910323d543a8453b804e0bb48448019004a315c29d4757822a42723a8c06f00d639546aa82051cb11d3e7358d59040639623a6cf171ec2081c6cf470d831a009a2fbc5670ea117d67608e7e8b4b35ac1008d68885b050c0a08e44846f436433e93ec83330fec1bb40bf846e0d0a013cc2d033202fc3a6802705aa10b440487ff1006472c2e784df0f2e1fac301828b0b4a10ac3a7442d8332227421680bf114510b601388710e9a0b54038806b0bea10b41a883aa8beb1dc43b686ef0f3e234c8e58852833314e443841538ab6459205fc53310e1009e030870d0032009405f88250fe2009c40981d5038609dc0cc402780c202fc412815310f6018401387f0833301bc0368ead209a0a8c78840278e9a17dc2fa870d00c201c403680270032020485c8ecd089e129c0cc84bd1fd621f493781bd03921d5c43b47538c024c2a3a8c539252502fe05f874c82a7054c3a6474f80e201b4973474d9b021d263ea854180da15023a3cdb121e236da3a1c65b0b251c3642c853310ce1c3443585390fde21941ef828b107d1c4e1038da28e1b14f442c46f58b9e17444a746e38ef2497a366ccb925ee098a362c3d30f251aee41786b799fa153a358d17904891aa6026808688f3052c8ac84a308f118d604082468c4f152c7c84547809e151c04380cb1fe606a48da45dd811e025470845a38bd2113c85c85bb0b8615222bac3f907a610848aa80a48a93494c9584547809e06a429c81da8a8b1944984451b889610cc264437d91060df470283d71da514261ff842689a73c549ca850688ff0fa463b447d80aa076a23dc411078911de04d90c288bf0244500442d89be072427b440b9fb63f848c9434788be405217bcc7900090bd6815824885cf024c129911e84330fc437183ea8417082c58b856313f1082e2b0855f13b5071e4ff89f90aba2dba0bcc1c923fe234a0bbc4110da5044e2538ff681a70c44984408181a602041738b35085a034c040834705ce48a430e8229165622bc4598a8702c60bdc10586c5038e28ec17882f5169617a43238649094e105c0bb8117022608640bc809f168e156c0ce8b0285cf034c176861d08160b9c482895b0902281c29b8a81177a2a12238c50906410b9e30e82ed068e034c216847105ce484c2058163038e11dc240853716f911de0b182f70a6e285a205c13b03290b9e23882e7085a0d1c53e8b270a7a2b744c1861d05d6246c240840b146111c61a380d305ce484c2168b2314fe18740b18b310d62045448e848114664c5437e89850dea231a216c34705da2aac040842d05da2ad2216c2ed0c02034c1a38ab912ce14dc5578a610969102e1798f0f118d0f6629b89bc833b18a4313819c85cf0bb4040853107b229941a38ac102c6034c562922905ce2b4420582ed14ca180c65587ab0f521d4431a8c470a962b32173c2ed010214c41ec8a65068e2b040b1828b0c06034c914840b0f5244f445e82e688172b342ac852b15910f6604083470a622a1c33286c5041622f45a542f785e641ac98a42eb822a400c354829b88ae489a0bac5e1067a148c1c54081853605d414586030102034c1a3861d20061b94828913d05d6296484e85990b96059c24b816320b60b9c653847b08fe0bc425385490c922daa175d0030dde1e8c7ee429b810205d480186ed0d72034c1a392131d9e2b74145860320b60a6c29c8b248537400c37686b90ab23b3c59441b18362164a147ca770ab62a5a0dac6490ec6129c842419b88560dd467840ef81da11da040c19b01a60d1c1768081157205d4145860301de17ac30e8aad1556284c0b185e9036a48dc2978ab10b9e17bc3cc86fb0e964cdc46782eb05e2151c147847c836b05d404080d3068e0bb455c8aad155606d414d859901de284c2f4861d1922058c46782f1051e11f43a590748537166417681630516180c2388ab319220bac2a487d6836b0bb404080ef142617a40ba83471556058c0698aad03362ae414586030c3a0a6c3af82f70dfa1c0438187510c1a11fc55985450f0614ac0da42f782c6233c178828f09a10a6e37d874b119e11ec178828f894e12a43248ab6836b173c558419b85da02045578a6126e6259a040c17501a60d1c90983d9081602040e38163164a4dcc4c1408181de0f6450b83d9033604541ec808116f9066e4c38559131502061a380d302ea066c90983d90816044c08b8081164a156459440818bd20d1c06992130c3a08a40b1820b0d8a0bc417a82f7036a06f40e48b3f113a227c450889b0cce19240b684a7051e086419187e7040e080404f8cb9048a02048bc8d78836b428437787a3036a16642f741b5a142) (ReplayFast.packedGroup 6 0x1a0410e83bd0a720b6c707812a851b090c2e886cf051a2adc2f787971fbe2aac556840b26d90a3629586e30ba22ac44b385ef09c60a32371c57104c60bc42e88ab112ce17bc0f1886b0f2d1b3e12180810046128440285d10bde1e5c7ef8ab708164a7c31b440b956e14ac5b042438046159c121865b08ee1a0425385930ae244ec55b4243975617fc2e891650ab22aba0e0c4e30ae6497a011c243004617442f787970de21e6483c81c1177e2c14205897888ef196c079433b8ad22112146c6e30f3d090e8e985ff0ba245942ad8aa6808b46fc8c740238bfe1744011813b0bde1e643cf879720f21de48ec824318da156c02242438486005c59742438bfe4864636801710f906fe2718476808b1ca482c80450a560a2437885ff10fe25e457f86cf051a06fc27191fd0a260cec121440b85f6102a479c9e9245a263a2a5cdbd1b86152c6d3475781ca01e2367caff03c625e2233ce0f049d051e2ff86ce8047008c51c8023028e248a0e0cbf905e232da011c02303822402011c1c10046116c5098a6d1442119c2ac85391469119e2ff8757092229c41a484b7086628f48f58467146d1d5e8b983431c2e28f2233d08b0f2e3f7c3cc90bd0ae62764903879d075a119c615919c838317440e081470eae17bc3cc88fb0df6443c48248eb894e1a023abc1471215097e2e891de8383051c48585d10bde1e6437d90790e5241640de8017137a15b40408fd71209005e2e885ef0f3241e482c8729008a1e5c3788289267e42f42ff855909c2328c7e381c118da467c1468497002d051e2e882890ead008e12f8023120625440a38a188047097c011891111e617442f687970de21e6483c890905e6102a3e9d0790d7b0724742425f84be1af448041478be61e8c38a87a10cee1e6483c8323022a051c14e46bd8d7a17cc3d187150f4219dc12f8949064604544db8147840e051a35ec25f022a1b9c501440b8ba23a1483b82012471097e12f81950d7a17442f6879f0ef21e6483c90590a5623ac19984e324be102c2b887d314f6249a475d0790fa623b235ec5d10bda1e6483c8bb920b119c68fb859284db07f48fb826d04c519ae1028a6088d715a40658837048d097e2e885ed0f3241e412f89bd20b1097e12f846a88db126c711425f8ba217b43cc8769217620bc85e85590f2e1bc437d90790bfe32848ee825e88d717442f6879920f21da4236846b217511b63e9890e88d7072482c811511d5097e0248ca309c217fc2e8828920b2070486a933f066e03d4336866b219e19c4235846d0a9e323c98a825f22d1073e35e81ce95df15742ad89ae8d9f157436748b189ca22c256bc5670b250b062db82c08a7712e429d450981ce1422005c0bb0015148e2f085228bbb02442ee4ad58bfe32c212ec49304b90a9607282a48597096416541eb8bfe07aa0eec25503b9002e05c800a8d27094c3494acb840a3cfa564c6031c392b1e4f389cd08aa277a54dd23f1c452a661a0805b06e12a2e1a989169513116c4934a7789362cca538c4971461186630c861d048d102e2b9840a93ab12744ea4a6d946611644804a67892e2be2532c49d1455231e2fe88c694c309549a14a4f8ba2173c52748bb85da15a445d869a94931e3c1314a298c0617fc4b04a1d9596247a50bc49b093a28a2508c49b146525ee24e849b12f5280693989e10aba2cea4ffc49d144927e624d8b2e93ef126c4c249cf81d6092a4e5c9f71396156c4e749f78aba158c56b49d5892e2c222efc5c90ad6177a4d4c6e50de241124b8c8bb048d259622d891e929f4b84167491da002091a45ec4371179246e188858724e9233e2b688c0910730ac8df8882919312744bc48c78bfe26a2462c497093a2c2a45ec5e925dd22ee8eb824a9163139c1a348af819a065a454c55b075e27da451c55f0ab22c6a44fc49f0c55227624e8afc90ef180c43b489ba56e264a44cc483182d132606684c88c670bb4319489782c62262160c5c30582114a23ec24708fa092a44ac2f11939224e41084171f9922360c587bc8b4704dc2d14883896e47b211dc563047521f624c8afc90f717f42ff8b7090ef17fc54b4871893a2b4a435c6f12471219e018816890cb12dc70048598ab24c4a429c20f0d35210624b8adc907f092c0d7847c905307147f8482585120f7a3d5c64f0f55206607591d69027126c8b248098bc232a2401c21124d11ffe3b3877324d11ff624b849d15a91fde06581968fe303340c844c7898e03623f7c28b0e7d1fae3f587ef07a60f3c71747ef9f520f5c719406180c2353c1e783d71a991fae71a8fb307aa3eaa1f0c5e1098e0f822a2c3110a891f5e0c7878e8d9b1e1c36647d5a652113a23bc57124bd006600c84768b4700642d1454980321522356c0190d59168600c85a08207006408144eb803213aa366c0190d991f3600c91128f83006471547bd80322de23ddc0191bb10dee00c837a8f6f006465f47ab80324dc23d3c01925ed1e3e00c8cb88f1300649574783803231f23afc0191799036600c80d8806b006401a475389724d1480b848a8ea3128442e474b893e21723a4c56f20691c362618820824715bc09145f7837a1e922bec1c909be0a248fe916c8a8329a4570828b12e607243ac8ae28a77006418085670c9e164c2be8cb884d3089c93882690c8d0eee25185670d020ef40758e2d0432))) (q (q (ReplayFast.packedGroup 6 0x399c73e80e3040e1a5452c894282a749645e982d126c5028e295923d014627fc5128a390bfe054a051c52b1e4207ec2b280170b92028c3d2814b04be12448ec88c91b0e23040f1872c84bf12e412f84b9002e028c3d2853902960bb4236852b1e4207ec2b285c90bd636bc16e874d22e6154c582474da06a06340a8806f0949154e29585650b922d145a4923b03c6227c5969217075e1d3225cc52b247a17bc3cc84b912f22efc4c544b98a5648f42f7879f0ef2005c05187a50a72052c2368f2103f617ac6d782dd0972156c5698aff08aa070457d8baf160912e60c692f2814714ac91e80a311922e4c25c40a3a486028c12fc25f1315028e29c80170cba15942958f2103f611b49219173014648f42f58553142e2b1a2a9cf21175e005a051c0b1131e2c144f480a3168911b600b88d50d36083c3d2814b05da14ac91e85ed0f3242f479081fb0aca17244e98b9d0bfe156c2368bcb13122614271889f0aa60ebc4c14bcb83f61c4a5dbc1e316892e76389897893a71c4c4c548d58a5648f446a849d0bda1e64921879b173923564bc88d513a52ebe53d8587173e089c34d4b9f94f602843eb4b9d8e7a203c5cbc5ff1509028e0f181c30146384a46ac5d111aa48b250bc5ef0f3241e49169231142e167c8b24b93a26e48b25c3c56d049d2e1620b8ce68d871b0c5db4b7d83861ca25bcc4910691227e32d889e96ef4b746c440b1a5ba02c2544ca8915cd2dc632f889e935f157c2b089ae92fb157c2b08932927724ec2b1897c8a2f145c85c4b6d89422db25b7c981014625024cecdbb1b3a08046d948f191e219bc4ce4b6d8c0a415a3ffc7ff21752b5610881b9110e2b520dbc605036e09a2263c189098d2dae91e916496bb15a42c94b4f867e471a58dc49713052c1e21991ac93e7126c4f9493f94622b92323c691127e191a081c035020603f4226452fa3a214bc3cc42c3807a0b0a57cc2f71cad2bde53680aa95df12f46674acf892e2772536d2a70e85299e118813d103d29865a38b430ae62d2a3f3cb470fce2a1a1a7c5c3069d29265709385167928c65188b3c9037125c5954815a74a369217fc2ff10362052518c3531605286600b8956913f181c44f4a07892e126c5834919940e37121e0c3c1094234dc01a48ff8aca141a422d3e30489179630986070c22020c9b388448a9703ac1f645298a960782275c5e509d614a2474c8ff03c62462313c8e90c4d21ae4358a19073e0e847cd4a199b6a0e6c6d8486b90d636da4a8c54f12a1281e7de839d1f7120ce4198e8f07263a523f2c7e51ac9280e74c8f0b1d1926de6aa82011aad25468b98a88924f3b547148d749223452c396490f8aca13a428347cf8f9e3662484cf6f02823ad2481cd9d0722366a47bcfc9153e037471a48e991d236841cf8f7891d30e841cd8d9a91cf23d447488e7106223da3e7cf69072e3db2389c713215a1f3c6c947139ec61c4c78c487f9b263d441cb8f4a90fb016c1b745f590fa08142fa487d9cee04f475b486584aa2192435cf9d1f45189e3138da290cf3ccc1cb8f368c4f3dec1ce8f808a97189c102854a8c4f3e0c3138f94908321046d1486581c6081403bc283232e01da422c3f5078d21067bd83931efd20be06581928d6f1adc85d482b807600e400247d1873e0e6462682071e851a6634c87d1211a36fa1a7c5c1069d209e2b786748fcf08444f347d18fa20e3c6dc475381ae0c6a106c6cb04191b3e2f4813510c9153e625845b108114be5df8a66897312744e944778a9a0ef2064c5e3093e12e40648c4108220f14433875288b31da485e882f24a2153a1dec3bd0d010f2e2e785cd1689045e2f1927881e7242c22c8aac802f005c0798a38808b12dc6158433008903ce08b801701e614bc4ff40f3822e005c07983bb15de0f2a152c3fd0549102e29c8e0e81e7005c08b84770b9217ac16d80810cb603cc205855b144a233410e8a31216a30f40b18a0688ef005c08b884508ee14be4668a7088ef005c4ff8844881745cc51e43cba2e611dc51e4117822e005c5084323892e28fa184d0a1141105869b98948822f005c5198845002e17fc2f5811702c2388c8b292c30a5e48f20b0c0170aba26c208bc845002e17ac56780170816211450985f30f461c543d087630f321ad411483cd104e20ac29c8321210a288426a832304ae061c25383fd083e0f2c8be918b0d161b3c08b81610fce05747f183091461211600b85ff146a1564157440b802e285c20585ff002e28942ad801722ca173c2958a368613058c67a83088d9f17cc3cc86b5136e01040bd440b802e285c00b824d0bfe28d4157c4b5129109362ac855b1455090e2f787990f361da4157406f8866178403741bf8c0631b200bc1bf002e17442f787a30e2a0c841798a84837f2acc00bc243002e17442f787a30e2a06fc19084191b4906fe2e885ef0f3e1de42958cb705e20bcc1318a83037e256a011c09b012e093200bc023002e0eec2e885ff081628048b240178ba2090c2f787a30e2a1b3c23b8321002e218a367c0230486102c36746e3837a1ca2367c0810676159c2e885ef0f461c542ff8c6d0ab21ca419081bd08320bc459f93991491102e00b89f8851b20c42a193648487008c14682430a72102c1ddc8cd0775102e2f59237175617fc74589c6851b008c2b385eb0102090c2e4828d119a) (ReplayFast.packedGroup 6 0x1aee1b083670f1116ce0d485b28d2b126c4cf42f7800a0bdc11a8e7a8cbf0a4c976465190661f921e4ce270791180e3c1824a8433159c06c86bf0431127624e8a068b7f10d401a45b3a55a164a2b1cc531e290f465bd8bd707a22f6a262c353154d11661d683510d750efe26283be879700cc8a8424383ae06fa087c10f002d05862b88458821f16cc2ac85ff021e05842e88813177a26120b0c1610b65043e121810f079616cc0b08bbd0ac6263a0b0c55902c1043e2d985590bfe043c2f889b10ba2204c4ef410f8486043c2b185f113d116ce2d98a38879715bc25190a5079516ce8e087288ac7422c2df856305da090c2b785b30f3d17e62b892148b7f158c84587990df641e451c87290d7a06f434d820f26ca25822b1c56321161e642fe90a324e61e042cec49b13bd158e12185630b3315c42a745638486128c2b3908b0f3241e422c85f1031a23f2191c49b06450a5e2fe86011335090e12180c9037a2d442ac87291459090e06481bd08c1044e17881168193032402f824315f9032606481bf002e090c02f889d0bd616fc2b18b3b22e626f42ff8b3f1c46459452485990b9e2ce426e8385164a044c8ca40c9837e005c121805f113a16fc4419265052e1ea42cb87730b3a032459d45bf8486017c2fc459da2e62cfa25cc08105dd090e12184b926e625e225cc5591601090e24e855f26e61674121852f0972256c8b292110b32262c4c49145112e260a064c5990bc6132c32880c902ce0ebc8f18ff68b3b12742af93730abe45cc4c742438486165c2ca82a88b37052c63b83aa8aeb2a2c48a45639efa16542cf909c8a5f13c429744ed806222f212fc65b04bd02c627680b08a9f197456b446b8bfe22a20f5cc1526ad06fe0df85750f4a07ac449891b0f0507ae2ba81bf0d3611ac2b1897b0a9e083c90a85710afe07ac51486f5200a25fa2b1c575037e1a6c107854f039248542b8857f0ffe4dcc2af88a3104a28b22a7c575037e017c23592150afe293c02f8877162217e48b2446b8fe60f2e3eb9214837f15d402f8563037e197c31f84690a9e25ec51485f1242224f20dfc6030ac6017c23583cb12f606fa235c46b26e506fe2f8892f037e24b2235c46b0b3a26ba2b1c57500be197c2b18821094e18fc2cd88010f5623c22cdcb1108d221dc8b2860d0b36173c377923113e9158e02f865f1622158c1e5895f037e25322b1c05f162216fc2e88a2b136a4d745058563159116fe02f84691622459450b85be8cbf15d461f8603973e15d22dfc603138515d632f85bf131e15d4582465f8b7e017c59f463b974a33441038c728b7f16fc32f863b22e64dcc4bd463b8cbe157c31d465f8b7e017c58891730bf3486459d45bf8b7e17e431dca73257625e22fcc5bf0abe4dcc46491728b7f063402f89bd14b22a022d9d2150ae221622bac55f26e5153e23493728a5f0d4c2a0448b83922092235c6bd135d114e138831a879725f449d4313980e389a160c099013a122a12fc49f1fa1028e3958433014506e629282c080bf14ac02f415f8bd204dc21b925a821303842ba40a3857e114a02fc15f1e4206e42f5805f05c2028c040856d0eb6025c0a5812b0796042412f83128797020448e80c114d6091a189c5c90212015c2a4425f88d631da0dcc5390146057c0d9c08103660424357875a82bf057c12f85eb037214e492c41b9a3b2490c2a7415f8aca172402f83cb04be028c29c852f24864a44947815f0bfe0c4c14b8bf90b36173c17881b9150514be92185f30a5e2a6a1e5c2ef113d097e29c805f0796097c05184dd0aa7129417788048a9f388c25cc603172d0f2e12f80a30bc64be4577425f8a72097a189d22f07960a5a12fc25f23b20f2c9218312852f17bc297916484bf097c051865b0aca06cc283854f232a12ec14b4313a512459212fc25f0972490402f80a30fee22bc0fc8c01062512e632d856500be028c5a780830972153e5d485928973196c8ca84d708db0bbc67c43138bd204d493582cc82a736ec4ce8d8e816742cc4a7405f8a72054c051805f0bd614ac92c82d10165054e0518c3f02a615b417682471e4249c490a415f9106153a0a9c5eb0146017c18991d925e6496456392b905a204d414588b103720bc40af81890a0e30c40a943138146017c921818d11062a248b9895110e1097e05185650366141a0cfd241121d017e295805e81630a442fc405f80be028c058856d05da091c12f80b3033d097e168819f9e42037e41782268163028c02f80b1063a3c8411280b30632037a059cf210aca172496085c10526141c26980b3094a4b042de932525464ab471e40b3826a19743868b7702b502c62b280a305a20c7479082250162037c48d8fcd22b20c4c05981f900421c4c6eb812712e502c618e865d0162037e08e8e25274200147338e7d1cfe067c12980df05021b7489286e722d1017e2b2825f0cbe141c274805f05da091c9388592836704d4458405f8b92028c12f85070b8216cc2dc85bf08da06cc09b825f0a0e16e42d985c90b7e028c2e0846d036604d402f446d88da097c051850705a2047402f816d0c75017e236825f0146197c61f811d0a0e139c27480b114da022c02f803511020bfc83f87d888db220c051425f8aca028c61f8a6d18ee1e940518c3f0aca2f4c920865f063a02c4112818d25e238949d08e7f1ace)) (q (ReplayFast.packedGroup 6 0x27e429680c305c74a540e189f6839b2ecc145859d0e7e29da0d0d0df02e302042ce413d822a2452057c11511d9026e09e86c28113022404140678c2615b405780670a0a08f41fa4067815e42d461986150b7a16e42d885bb0ada07341b1836108ce1c2412791790e5a019c04d8607079a004405380830f221f7439883f901ce09548f089311bae1d7c3be88df06720b1c0c08d08815f185434b86130ada14141fa80a70ada184c28283f304520fac1d481710816181c81f9117075a1c2439787310fba02bc875872d12620fec0d084110f7a1c1c171817f06590ea62b691e082e305c42a3893086fb4b7c31542bb8cba246c44982690c8e06ac3c187a4839b172428386110b8906964de810f0cf505de07685268253112422584370dad01ae29b854080c314e429589431396458200dc06b002a1a0403080c902ee1a0432d801509b6018406480ef103206f42f5849f0c264ddc0938dd708a2006c0c5818f025210d422d8729122e24043f582bb1059006e340865b09b618943148061002a0324077801b024e375c01980210a3a10542d081d50c721d32094c2e11f59006e00d802d06d6375c093406b802a21cc340865b09b60054569806115c6156c09480170fae01aa094c65b09b6127c00a80610d0203245698ae30a82156c2f5806b0b0e161408b87d70f060f1c44682e10a0a1faa035c49122e62b9a030c0150cb6136c31486130c4a1a049bb857100c206f403580ef025214dc0eb874d041e2b843ff8ae2825304a40bbc50506d104a6094812680d71a04581865b0d0200540bb84f1127e01840de84db093e157c595806b09f22d1a0bbcb3d0cb6136c24f8b2b0cb6136c34081770cf6062c24888b516061e3c5a38b4b08d6493a0bbd2ff150d01860308177167a1a0400a806102ee2b9449f8369034a26340e48f311e8a3d1c29f82e1072a0e8428e81591b1d06960c6818f023a19ec0458e5f1d263a3c7488d5f039207341524177802a15049bb865b09b6184c00a81290d020da409380ed0116056480c41299bae40642ed8031086a11340a882bb0271018629b86810cb614ac00a84db0c52189457280610d5e2ea44a3824f131a21fc0e189e680c3196c26d8625002a141c2738dd7230900561be81290d02196c26d849f00c205dc3578015027625fc06486290c4a132c29c824f034a14f408683a9272a4e1c6ca8f4f1e9a3d4c415840117e90df632d84db0d0201843578015031a25fc3148625019214e4127853d270e386c7968b6f156a09dc4f341298d02196c26d849f00c205dc3578015027625fc06486290c4a04a41be80c9099614e40d2853d021a0ea49ca93871822363c4be8f4886fb196c26d868100c21abc4bf86290c4a093a094c13b071a132c2318741219a2274995824f0a7214f49c38f3502a23aca030c015031604ec32d84db0d0225fc064849f092218a431284cb0a72018429e83ab0b36056412793871e663cec798897b1e71018629c818b01921054030802301b209ac3a6406188a210540c6838d063214f41d39387116a223409487eb02ae01845014129962e46e458e4061827601843f58c5f02a20b6c3e0837d053e19f4078816d21d2318c09440158d02196c26d897f080e1fc43148625002a093c3a6826b0f05005632d84db093e1a044bf84070786114418c8539023a0324265853d074e19ec9c380051406396c72c8e651cd235547318e5f011e2dbc44489db05c20c9c071850d04e6397400a873487871fc429c811d019218a4312853d075619ec076814b21ae0074010824f10760f0c9c38e4d140639a44cd8e628fe314e408e80c90ae2033420a84110fe214f42cd87a50cf6280c0029387162e276c58e8e59045a1ffa4cdc4751619101e340865b09b6127c0bb86af023a25fc064838d0c5218942658539049e14f4478810d0cf64e1c7308e591cca39a46aa8e63080e038c531932a92ff196c26d86290c4a1a0429c81d70e9a06ac938497d90562fd24bdc39126621c943a2846292c3121499e495f94ce0bde17b8af892a3007c9ac493d8a564a9a3c5c60d1fb24592153c5d5054e4a6c3c5471f83c648b413b91008da3157438f4551927a15ea181c3030c8508462ae82110aa2400a11cc277038608e436892b690ff21fc6c883a1072a363a4a7cf2707323cb24a6c55b13b1251e0768c30928b35046a382011a8508ee11d8aa4928717bc84585cf15e524f616e818905b524ee0e981d100691f064158078852b06b414a41af8b8a06bc08587c0925f46a42619254925b0bb43a6491d84aa080488848fd8b8a13fc62944c9889e112c21984c891e30ea497848d59f2e3dd41028dc48b231644823450b8a162b2a45ecb5b148e078c4cc41618cb6128c2b381610b2521662e48858915314349408c448a1b0fe41e7850c88470e3c211489da1d2433420390930fb50fbe0a183ef0282390244bc945128d220e6d68f8d07263e2a419c7d110660e446d848818ad221da162d29d058a050c09f8d70848b4d2c1224877938a093a42cc56b1fd120ce4ce8f268d5719cc8fb86aa904b35f478083971df920067188d49072e38d211dc9d104ee08ea3f2c783049d1f662b6900103f2032c4b847278ada074c054872689d315b427481d10a0d1d364e789708deb383c1f646e78c0e1284091465f8bd2197a36ed34707551afe2fe860116b1) (q (ReplayFast.packedGroup 6 0x38c75a88b100f2046433e8bc31dc5066692c80c320b644d41439083258506063548d9881b7036c9ca4169a2163b8a080c7c726be387a06dc1011ed2010407e80ff1d6a3b8c124902901b6010478e8f6c8203016c6418c8715860cf41b583cd02d23b8c9ca802f020203f475a818109ca457a0c0c33d008233fc1c592bd17523dac06b83f71ee2092423a869f12b20ee411381e082d3016c885411981fe134a084c0690d51036e8168d98818b0924771404180823db2029c14b104e4562020c0410276271402080c51cda014c8058108818b03146cc40418082036c084c9091b3101060208f67027601a43e240db9c3e04ec0848b891cda4b3406d41099c3e0424736865f02d2036a084c0411ece029602d900a808304ec0348041071a0e740458d98808302946cc8f5d1c3e04241eb868d0e721e4c02087ed045208b478982e31ee504266cc813b228e1ecc6d780c51cda016408c8e6d01fa2422052c0a51c3d03a60848718814b04ec034808b074e3dbc0218f6880d3033406587831c3e3d740348e6d014a03a406dc1731dc502960c0868d019603343c18e1f01da366401c81991eda036c61086c5014a3d9c7b583cd0da506060348e6d019603343c18e1f01da366420391470f8e03160a18f6e80d3032c06687831c3e03b46cc8039033203147b880690b6e170c2038f6d018e320c643810102de3b8c0c081af04e606b4356833103b60754278850504523d9c1eb8c210e3a0d62139c0cb019a1e0c70f808f01da366401c8f5d1eda03147b883fd080e036c6d78f130f6623dc11a867f04b21a2c7b986c5014a09cc7b541af9eba032c06687831c3e03b46cc84071eda016402d8daf1e263d9c3d9823522ea30820ccc0c500d2170c7b681991dc612243128629094203ac70f81731cda03b47ae81af00b2016c6d78f13049e3d9c11a83d7126506be03481991dc603ac70f81731cda040409041999f0e01a2074c0690b6e170c0658c83045208b40cc40c59eda03147b381af01da36649c6867d219a43a438b87c91ed2110c75a80e904923d9477193931cda07ae0b78465090a31147b541af81da03147b38f6d1b3206bc7b480cd01961e0c70f83d7056106be2218908818b3db406283ff07f60ea47b9419983d63d5a062cf6f018a01a40768d99033224240a182bf0daa39b20ccc0c51b3203a60348407019a032c3c18e1f0f8e19f487480e91d6a09247c38ee281d301a415f81070272062c0c482b8818b01a42e085b70b86101c7b68c83190e3d940758e1f01da36647ae82571ede03140bf81831dc63ad42218f6905861f1c33e90cd03324cac1988f6b12c206bc1e680e88587050c6128e6c818b366401c808f00d2101c06d8a9f1b5e06b4693406988d603b46cc8f6f00d23db40628f6705862424021836285870b0c0658f5d01da36642039027045208d411683c31e2503161618f5d01da36642038341018a409a1f9c3f91ed50d0616180c700d203b46cc8f6f1eda320c6438909028639b407e8445088610f41a086ad01d23da2161c0691eda0f341e983d71ed64d1c7b342b19eda036c211873922361f22074cf5d1e2603a48ba8040821343343e440699eda3dc403484cd1edd03161148235045a3c4c7ab805d1db901a67b880c51ed203ac70f80ed00d204247b5406981da366401c8f5d00d23db41fe840701b60ac42108ed90e6e36bc3458793045208b417142b19eda03341e683d724663d9a139c3cd07ae11ec19f8f6680d33dcc7ae808f00d23db41fe840701b6096428487350eca117c0c281cd1dc503a66cc8daf05863c4a062cf6d1ee20ff4062840b1ed60d141398e1f01d236647ae825904a6119c7b98f570e7211ec8a380a707c61a9c7b38daf056109ce7b88f6d07fa09cc347873b08cd09ce7b880c507e6102c7b58f6d07fa3d741a2840704b2119c7b9873908f6451c1e687b304e61e4a205cf6d07fa119c39b89591eba3db412c8f7308163114232847502da3b8a062c0c508d703ac70f4467880e3db406d8426818b3db47b883fd080e036c04784671d6a01940c280c488cf3db47b883fd01b603b46cc8f5d00c6119c22f84831dc5119e2038f6d01b61cd4210850907ae3dcc205c10d1ecd04266cc80391eba3db41fe840701960f4c0848ed9045208b46d783c3994a3d5a062c765018a1cd42328421079a0f4c1e144079eda3dbc1d083f381da36621e1c4511ed50ea60868f6886c7110c7b4432da04e0104114822d1e260b8e3538f56839b120c75a41a18e223e820b8c4dd228a496206ac91b01b1030e248921323b2181c0d080d513f2043c061856719ee05c44fb81a101aa27e408780c314221af4375876d1f4214c48fc40d5865a476424882e301862ecc9098607024616740e68bad0342284453b80d50dfa412491689f685c70cb424892130c0e197467c82ed0b3a2ecc0e682e317590cb60d08537002e030a0e6c49110ba484a0d0d1d924260cb44fc86070922068493681cd01850cb653b832d0a5647e2196d2130c0e476424881a124da030c4028bad19f219742b9896d0f3907365c589f6834305c419681a123f227dc0e6862f13f107360d091f913ee0cb48f787a323960732196c1a117560bb45d989f7051616748fc92310dd61bbc3b687a31f42472c4fc81cd8a6e030a0d0c1a117560bb40e6863f175907365d9859d039a) (ReplayFast.packedGroup 6 0x180a052c7990df641e404289df0516428480181bd0d36083c17282f10af60b448f9408594fe08a40428985051648c4375876d0a6214dc90e8b30810b2cd42f88b2f0a562cc42e785ef0f3241e495b898480d30e84795406589460322029cd771dae081476d404b9282269c4b193872595011e33d8a0305ee276a020c081170d00e6014802f0b45004e4c78bb71479002645b829c8003012c02080471b3200241c680011cda00ec7b680e500f21a1c39d801326823daa004c0471b3200247b38039073e3dba01cc0091ece004c7b58039079e3db201cc041000200247368f67122a011c0ad813300263dac01c8f7108060cd46cc803b06ae1c6438b83b5058e119484c8ee2807300247b380471b3200e400080410886056c7b7839f122900267b680131ed600e40868f73080a011c6cc8f6f0742014c7b884cd0011014e023805300720004034844302b6064a029c4cb008e36647b680131ed600e40868f73080a0004736803b00822fd47b740478072040401c83a71ece004c7b58f6d079e3dbc1cd86f515a500e60238f6900263dac0008e6d00823db402990111b321f3c01d80e50071014e7b680471ed2004c7b580691906321c2658065029e014c70f80e107a63ffc1c6808480a7052c02983e908f101967b680131ed63da42008d990f9e00260098f6b000239b4020803b01ca002403c8f670d0e1cec21083cd07a61abc70f40479ed2004c7b58eb500960194023932a8133105c1334047808e3db2032c0011cda03c40098f6b06721004020806919061c84392895920520edc0f787db04924e4c14f8f711dc63d9404c875f03c205ac68a8c8b065219040db404b9eda0f340098f6b07a60f3c70f86af1ecd011e1ca8f6e8027004c70f80650096011c7b88f6f008201a405683e31eda3d9c1cd84cd08ba0004736874121d21ebc0524065808e03147b84047800239b40098e1f1ede01040348c83190e03741e683e307ca0f9c7b68f67008e01946cc938d0cfe1c6c9918f690cea110c0ad406581ba004c70f83e31ece3db41e68f6f000239b403280db1ed102962568eb480cb03740098e1f008e0f8c1f383e5014a3b8c1a28f671ede3db41cd83cd012201a46418c870cea053c75a806502fa0e9c6eb8f5d05963dca023c0131c3e03741f18f671eda0f3403480ab000239b47b780470736010402580551b323c4c9c6867f0e3647d41ad40dd81ba008492340dd8026387c03480ac81b703a499140a581fe004c70f8f6d018a3dbc26683fd000239b40a583cd07c63d9c1cd80db08421ce487e80a481b73db40738f5c8027004c0628f7101b603ec77140db800205cc736401381ba10340008e6d1eda05cc77180db1d6a03fc07083fd0025040603493b281bb3dbc7b48f6d072a0372042cf6f008201a40a7808500a23ac47b340dd9ed23dbc0008e6d00823db407081731dc6036c75a8101020a3dc426680dc820b1214207816b2049040602084cb01ba03fe7b880fb890a05b206ec3fb113a283206dd32920364044082936b19cd03167b780011cda366401d804115d23db2052c7af039900e633080788027023c0008e6d008201a407881851a56094410d4009a71a069c28640018002029475a80fd00123d9c7b7811b1b320e7c01c4001814a3ad40048f671ede000426580410d061d1408d8d99073e118c0528eb50002004c7b4844301fa3c5434080c8814b3db406d8d99014a03fc77180091ece01045e2938c814b00247b38f6f00d202941c6839f030102966128ee3008201a412490290d06037401cc0410201004e01c8e1f014a004c75a40a5824a0dd40048f670002010422584b702de3b8c0cc8f6c80733db47b780091ece0e4400084cb07f604640708eff084100267b680091ed23dbc0208069072a029439c914700723dac0628e1f0f8e03763da8d98818b0f8c13240a580123da40628f6f072a0fec02d80010996010406d8d9901ca02942108e1f079a1f1c1b886830e8a1414064846281b701a43da40c59ede0e541fd833f15da3dac01c8739018a05546cc40c58002132c07280a501f6108201ccf6f072a215a004c0091b320e9481640099eda002470f80391ede00042658041018a0f341e98f6b08a22fd41fe84b71ee103160208f6f07421f1c343873b0cfe1a2c06e8001099610841ff8f73065a3d72004cf6f008201a4853826507c60f347b68f6b07f203146cc80e50742029439c8737228e25649ad807900fa3c4c004823d076e043429440c580b601a41d28086814b3db403482651ede000426580e507420f341f183f30841004e07e935e800303147b38f6d01b6029475a800107f60e8c7b44001818a3d9c02d80131ed200040be816881f70f4c70f4013818a3d9c1d180da80033dbc7b680db071a010400080130cfa1ee43ab8d988027433487483770026450a062cf6d018a3dc41fe8f6f099a010403480fb1d6a06b40c28ee302de11940c984b102aa1d546cc9147271906b67b680fb1d6a036c0208249033240a47b48683271a0e9c6cc40fb80d205240c940c58f7201a406d835101f63ad47b680411b324e3433e90e90e2e07ac06240fb81f634920ccc2f50f91046603483cd07ae099470f4109851226a482c40db81b63d9c7b781091b320e7c2a0811110de3dbc64281990aae036c7b38f6f021236641cf803f10de49640208f5d0292))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c08e83410bb6016c21f82d3201a0b5c09c87230b8e00bc01881070b8a14dc277405b8e46016c1948659201a0b4c2e3809f064e0b1417182e5040a359c6a982a30206015471688190482128c11b8a20820733fc6b18d5f000a0f541f68d650736287a04fc72300b633fc194900d05ae0b4c17181bd053a1bb435c8103013e0154716881902f61244091410394060fb4474405b8bb6403416b8c01067a0344209805b10f20b8a02dc95100b6040a194c5db201a0b5c2e3833525e21cb41a2833d06720ca46834339a01a0b5c97882d31aae39dc73a83a106710d1680682d725e20b4c08e8d571cee39c41cc8339922a050472086d705c614147cf4335a01a0b5c1698339066a0c6448a811d0e5a176c80682d705a6171c7378d571cee39d4738814100863904002832b02521b5c07582e31ff6140c62943359d96213410f8e6b000a0cd411a8e5486730ce41a0c08b13fa03349cf433999fe189c48a8339257a04747378d571cee39d47398e790282133472088a9259a11d4727433980622bb46ab8e7702821b5c72042cb85961c4a155c2890bae1bc438591fd0556144c2158125212d0cd673a80051ce21d747374331938a2e8c127432d9bae4852194c0fd068e4a6218fc31f073e0e6c6ed431f9f8a0e846e743199082240c1cf83991eed0bd63c7859285cb0b946b68db685cb10b42fa42cb85c60fbc165813f0b490b8e3a789b7040e081472a405380a635ec1008d7885970fbc6b642c7a1b636fa161c37527450afe29193d4857708046c642a7851249bc17d8ff904020a9a15cc9b5021e26e2158cc4d0e8d09ce8f483c484e31e1c06a426789be1af40e488388013099c2ac8009120e26f452c4009a2d641e40a382710996065447685eb04e606f494a800884e70bb429c869b110249648bc871284e323e49d08a5884cf17fc89941a183420c7a132c8ed03922414145875912450916564860d037a1c0c5e382468477157c24c84b4846f115c06d42278a7a25ca01cc01d0071086e7af824483d712540f5421989420efa108d0d70c0a4a9c29989fc841b159c23b40a38bd2028a0f7c27116b907ae2ad83da83c3159c1de40678c1e019a0e6c03d046e24720e0c573230106de5b38a4c836b141423f87a4835f087c44041ad9ebe25d434d41a78ab6208a0ccc8671b150646401888725a5063e76592f107e9062e0e48277097e08320c0c3530abe072427d86bc82fb24d44af88ec82df2d5c0e4899882d329ac4b8414f8ae607043df9192823314ac3508f21255903be282834f127502262ad8ac880db28dc4c4922d13c501865678b1b16fa29c200cc5650b92196c00c850500c2128c0368b810c56177c033811880c3159432d806109ae006e00d859280c301840be865b0aca018429c801901de063c8eb808902021ddc8e38cf906561414295814f02d20e2c61587eb0d32272c3fe917315b505a6030865b0aca2e142c940898c0e485c044414f803214e403087770a6e14ac5a1856501de141432d8ce70b264af42b88127026729bc57a89d112ee04c627186d080c3006429585650cb6164c03081d124e204c4536808112e104c603085c90aca020438240618aca172403082ef0e09018632d85650b26006429c80ef0a0a14dc0de87771bae049c0388539029e21c40304083917e221442784951591006629b85650cb6164c00d8083031a062c295865b09ae05bc20b80990266006418c85e508d9006600c81308267020c0b7818b0032159431a83ba8263159431a412b897a196c2f0801b0c890306400882502e63a0a041c5650b92196c29c8169031e020c045818102fa017c03283010b2615c4095857b02660864283806d04de04747168daf018200744738139026104ae0959324826705a4041865b0302017c0328301031e0cbc2bd82190b1e035c466819c810715942e4865b064e0cac44f8593026633e42dc80830a0e48ac1f191c518d106062b2865b0b2614ac0b48539031e022c5a18571030209ac137869b1b5e269c47a894112c6138c08a8210830305a4295817d02662e142c6417d82de1f5c61f814482df15943a141698cb615942c9852b02d205ae099834882d315945368190829f25dc038823b15b1052e537937515d504ce26b801a823717a496b41198ace1414295927d00aa2bda003c13d000d041690089a5038627ea080c5c9119d03fe70385f305e206d43d040fb83c60002078c4a32341036e07880db165d03c64c281c9018646e459940dd843e21da06dc537010902960b1878c810b021459a80a5146617442f7879f0ef2030c59b91731666036c59881c11309021659a80a51466174404289df01ba155c0788b2f0b9229fc07d87290bde06f43cc86fb08622ab481a84a11646058c4298ca681f703c459780a514662cd4371805e81e32cd4052810e81d315ec16e80e583121b32052ca7f014a2ab45998b350186039459b9173209e150c07040e581ca03742ab822e81bb2ccc2ff8b35018645942e78b310a560372072c0a5155a2ccc2ff8b35018615c40708b3701ca45942e7857f1661039614580e1166e178c599808513be2e3c2ad85c915f614ac3278b310b9e2eec2f7842b0f3206dc83c8081214206f434b40e185f21e7206ecb2f26e62612052ca7f166a02144ef80c5166e029484540db8a562e3a062c56905da224c2f1891b0576) (ReplayFast.packedGroup 6 0x4a629588a4824f043c0818123906a17442f780ca824314ac08cd1cb11490446863884a820f14ac96e41038f321bec08140dda17633f465140cb8196037424b888e81bb3254359913d0205032e4218cad01961d2c06d40cb9172032c048809301ba214443482e90dfa1c0482486b91932232c00c88d711a6201a06ec0dd0207431c42140dd9166025404980dc81e31e0c3c240eb8ef60dca06ec6ff0ef6155429888a48197001445940c786160362060c4a10e9102ae41f8246814715a43a64083a30e093a02dc5691259013e92a83c70822013a02cc2910bd20204134847c809f0a441498035070e06e42754047a52a29d2010c09f0f0e178c01080072466011c026c4c3113221d2023c09f0c9e18140238081094a14d2023c09f0106001c282805f0aca193c30285c90b2614dc27e92a5023201343d588f11a0e19ec023404d813e154a023c2e31319001e010809f014624bc0268117098614e40418537008e09c432786050b9213fc952805b1276013c02c84a519f20bbc19581890d32001a051c0470a56008404f85650c9e18142e4830d097233e42c984ff0132028c252404d89ce4a5a023c5390106027c0108047061a193c2f18605097233e402688750949013609a8194808f193c2f1890f04d21e1c2b2850709ce0f142e0853700be246c29580c124ea0b3416792d70ae204dc06280ab0f6e049c02689c5008d03060fc8ff3121d0086327852b0a721e1c1c58033004215940ba84e70a0e075404086050a6a246c2c992710f064da204fc08304e214ac2b287870c9e14e404f8175071633fc019802109ce0fb428380a703a9027e48d809f0f0e1e0a04fc537018226342f187870106030404f83670c0a172427e92a502421aec8d685050c9e0104323827101da031c4108189087a05f2063c64f018214e44b98787013e178c28280410c8e036c22a80ff1c4a271a060c787013e14dc04180c1018e141402089e704e203b40e1887e8183031c04182710a561e1c32785e30c0a172404f83670a0a13f435d8041254a1cac2a486470242426491a80ed0082030c06082b710fe112c25380db03861be44f140c7810615943c3864f0a7218142e48593013e0d9c28284fd00824a940908691139a0bdc09e87ab15462b8c11c8a68815704cc5a1409f8aca246c2f186050b920bf41fa83ed0c52389c1a688370495020e04180c70aca18142e480ab061a2084704821705a2027a055c8ad10c2178c055852b0aca193c29c80cb257203fc06d40cb812e036c45387fb10e6173c11c84551c7e205c0de8081049d02ae29b88b48107426c05585370a56020c45a40ab85fe022e04087e88107030c423805f037a45942e7808280b718142e492a50bc61e2401a85c503524b5c167843d1041014e0878a1c805f0e0c99c85bf089d00765f18be50c5500160028537201a0b5c00e82d3023a02bc0178531131225244c390590dd61b943b68053126a15842bc4053a01a0b4c4a489871312137c3fc87f50bb60b5c476831d04520204373856f130618048fe82ab066e10bc0f281e70a7a25cc06e83550e4619b407886e1046e09f473f402fa01a0b5c00e811d11da02bc0178bef1d22261c8828935010215bc0788237044d00be80682d7003a0b4c08e80af06a223c43918531131225244c3905909be441437589350eda048c27b83e90bed007629b853d201a0b5c169811d015e23244a48979130e0da47fe855f17da44d2002c5310a7a403416b82d3000a016c00e821f00a600bc282805d0c66075a029c01d00aa014c28289f080a7403400e82d7043e016c169802f866604f405581e30c4d0076045805b201a0b5c017805305a60ccc00e80ab822a240200ed00d05ae271416981e30e5a020407586d7264e007402180ad047e03c2045c0530102196480682d7005e271402d811105a60b2c199890103c61cb404587750fa626f42b688b10a6a141c1f486ae8117403416b811106660b4c01789c500b60b2c48085d703c6403416b802f138a016c396833300a603ac80682d70ad214dc09482c31379014e80682d7005e271402d811105a64e8402982cb0155014e716801d0dad00be3d2805b0222403416b82d300a600bc08182cb011627f4065801f0441040e9d080ab81561bac9168900805f014c80682d30dae00bc112405380b6403416b82d3020e014c08193a080a74b3448286d7003a27f4389814300a605cc4a24107a01a0b5c9d08e25046204fc4828103a56e1bac055c76d06663e841ec405b8222403416b82d30d5625d40fd8f5f03fa007c01780cb13fa010c09c821b176a0ccc9d0895f22ce241427185730da100162ed900d05ae0b4c2e380050d5647dc4ba81fb1ebe07f400f802f0066254406580d702720e2c881844f089610cc917804304360bdc567809f0aae41b489a89ac808702ac05680810d2d00162ed900d05ae0b4c2e3832900b604744eb8723000a05ec08182c5251a113c0838042858b10dc169900d0dae403416b811d0e46171c22580eb013d05ee80682d7023a275c171400585a6403416b85db13ae171c00241298bb6403416b82d30b8e027c09441038a0615a40eb409f86563fea021c8fd2519001608e82e30e46001409c8437020e23f2002c2e3000a1c8c22785c3013e010c328891480870b941028d5f1ac2359c0218d64813f14145e7405ba01a)) (q (ReplayFast.packedGroup 6 0x122c5584065824e00645578967025a04cc09c86571562284c0f181c90bae08a426f885b025201943e98ab700e61b2c37987750412415492f8259060a15dc06f4139826615a429e89d71216259c551807500322abc0968ab109be072409e8139027e0e445dc8214827f00646c787951772358209cc01919fe04fc1e5833d027104fe32d8ebb0b2504f600c8d930f2a2ee46b341398d4604e2099c019155e271c0e58133156a04b455889671f421dc4377922d053a284c32b8bb8827313146c64133955e271c2b0812d156220a44b3412d8a562abc0998a5d0a622ad4022879920f204b485041338a562abc0878531156904b60e489668253137c2eb87d30de61dd482a925724bd02ee3c385c701022db405d41278a7a2a8a079ca5d051604ec0948ab501e6049c2998ab10b9e2ee446d412792ce049c06d412992ce297406d853d024f0bac55141018946019c0804121808a1e643c091731529046622a80da808b046432d8127008a159c34088cd03c212ec2c18782808b04a409681212116049c08c804524362c145a4852f241504b609081190032422c59f41298a66049e09081238bde173c8458b448243046400c85f30bde173c2e585950b2e4be43a59285002a12f457785410d02259422d88c50aea228c1544119823217cc2f785cf211617ac91d85331689046606d80c3004217cc2f785cf08aa15042998b39131246ec5a041118f1616542cf913882172d1c0858ab50222036c0a3870f23f504465438019167a1fbc5a3410b84522d1c2ae8a870fce042c37e86ff20921dec088830d147648b44c6411197ba22442b88fe71685042e145865325a64de417888090cc9000e00181d88207000c54f40f9800634aa078c00301f103a6001912c81bf000c87a40dda28207e206bc0c501d1032e5268a5b04ba291a05ec0cb09be001405e922501ae158406e925d05122854317894a81bb037454882d50c5a02341c68531017a489406580d70ac234143b886ef05320a1c06990a109e2075c002812b14be037c13b894f0315037e47784571321037605e92250196035c2b08d050ee21bbc14e90a109e2075c0028f2d15220b5452f8277022a23ba06bc0bd13b9034e32685d90c0a171c15f40cb8a62001405e862d011a13c455e89ed0396075c4ca818b04ee01a479640bd8ad202e400680bd05da1fcc2a785850b0e1eec3c181891a32020c06f40bd8c5a02e4046838d09e21e1c05dc00d0ad21fdc3c1819d049e0f2c90482fc801b176497c853b001a0c0489080d8817304ac3028081094a2ffa05bc00505b102d63b691c281631b9430482aa811b2cb404680b10a8214f45af8b571332005491491ba816314e40358aea812b15741458ad4802b29ec25e8014811b02542a080b1151a14cc54785cf011a023a059c1c912d102c61458b25130614cc0e483df164d025629c8adc8127075c06440919d0a0c22047c5ef0f3241e48508a7c811b07244ae406583c61f4c0e484f280ab0adc954404f89421b62008ca9100de0ad405b400f97f62dec0a08bd0801b15a40538d968007000c06588ab19461dfc3cd908b001a019445c400d812a024c0618cdc8007032c006800311c6422c3cc86b511ae006464c88ca801b000c065800d0efe1e6c84585ef11b2173c094400d8196000c00688a50a5623648b580dd0122024c37d82e91095003606580950126173c2aa85ef11b21e6400c86b519322342001c0030196037418e801700170064010400380061e6437d81108007032c06e831d002e17bc2f985cf114a019400185eb02e1000e06580dd063a005c2f785cf114a17ac05a800f017a02e405d80910126013c00180b1011a002c9ed800d1dd63bbc15b82e106fe3a8409d9068801b032c06e831d002e015430b80388017032c06e831d002e17bc2e7829f012a024c00690b300aa185c01c903f1d7a002c7ac400d8196037418e8017053e003405d8091012a023c0498e0b1de23b84008903f03e23bb47778ef304261b22046c0cb01ba0c7400b85ef0b9e22942f18091012a024c06b83110b1607d405980d31de1000e06580dd063a005c2f1917900060ec418880b2800745e402780cb01ba0c7400b85ef0b9e229414f808d04460d7c001903f23124632001c229001a000c05d8091012a3b7c77381f11dee1b0410081ce811b032c06e831d002e17bc2e788a5053e02d405e80b90176024404a80d70622162c32580d31dbe3bdc773800b04023a9409684431e19013e06580dd063a005c2f785cf114a178c027808d035645e4967901d24e229ac11e80d701661774069d03f23224632046c64f011900e601c9098811b032c2f785cf114a18140488095011e024c1f08055186a382c77882410eee302202ac0cb01ba0c7400b85ef0b9e22941f085e30c0a025404990b32132042c99c8031086e40fc1c28caf0f59013e06580dd063a005c2f785cf114a186c069901d02da188406580dd063a005c2f785cf114a178c302808d0122025404780931c163bc402a83e5009e0f22032c0cb01ba0c7400b85ef0b9e22943a58bf906921514220816d00ca434407840dd8196040c09080dd0272048a06ec0cb024e040c42f810f01ba422c08c88e2824f04840658127026604e606581032116048442f88d9023318fc08c41338392072c06581032116217c40680c50fc1048608181210195) (ReplayFast.packedGroup 6 0x14142b885ed0f321e7c83c8779013a0a1c04b80931c4502762e485c5246a10dc01a4097a46227944d880f700d9024e49a855d1315022691f85eb25e64b0c563855d18d9021e329860510b20c945fc406f802a006400a804f0a56002c91f849d24862daa029c76109a1005600a804f0c5a01bc1c6808d0c02014c02280c50f32036c249809280a7022400a8087021e293c08785eb00a606942f6879920f246c2044c015009e18b4037838d011a18040618089008a03143cc809394021e02044c14501c9005600a806e810f14cc037cb6300de15fc90a824280df2d8c2bf854e80cf18141898c0880bf42848db8a0a809f130c02f80671042043c02780c9037a1ca451a40678ca612843a482c10b5a169c10c84890c921e9c8978d1880bf013c3a88092809f1724329870d161e01bc26188990ea2017c7018295160d010674290a1140900b617c80810489008e0c280f8800f00a401880230a0a00640168007002d00b60148019006214ac29b8023009e028c90f8b43037a3d7c16d80010082283c517808914ad00a629b8031004606f429580291ebe0b6c00b80011686010452d8a1b25d2283a014c019006214dc027802309fe07440e981bd0a5600a403383ad005a2d0c90f9289010e1bac37790790ef618343878097013a2c842ad8b72813b02744a6809f155102766718acc812f2a74550894d14f1021e8508a9d154229e44a6855b01d500b60de85c902461e6483c8299050e1cac45783c6805300a401680cf01ba0c5c0438097050e046a043cb4310aa2394470809f10d9019e0188537004606f42958067050e0a4c0778375012e2d2c5a182990dd61de45308086812f316c09140878ba6143c2718acd25d22a72033c52b009e008c0e880810fb214dc018856d02364acc0b4404f810e008c0de804f00ce141427f81d103a6172405682870a92025c04e83ec815b316c02240a38a0a001a043c537150e14ac29b8b43009e00c40118505037a14e400c90a10dd61b943bc8fdf010e2a94566896f158a138c17589130146174c2b992071092143c253819a814700640038ad0813f174c0e040878a6e008c0de90a120f21c3c0278019013e338c5a5404f8a6e00c4011852b1ebe0b6c00b804e8083078c144896f25c6258a011c02301021d6a011c0870152025c01188ff0f6e14e4020852b09d9008e040808707d2010404b86bb006214dc01180670a5633e430c9001198e046a020c5391c1e14ac2b680a30a6e008c018801712ae14ac5a18315003214e41148017008248ec9619237131a053c5a340419b8a1c4c7cb8f751f7a018c4b989ab12a625bc4cf825501c6106c33184ab01d1008e32780870ada02040208023014e0bd2043c539010e00c400c81b30329021e29b803105b615b429585390146021c70780408147400423786190b25021e29c801900be14dc2958001036e021c0008b4303c6288c517841d058d021e02f85371319013e0008b43131a078c51d4031803215b42e487f305da19740278031010e02b405180c7094a0df2051c56d1c7a028c49e40ad8ada38f402780ad1a32029c8c487a50a0a0fb2056c0310fe6021c00c80c70af60b440c940878ada38f42b880310a72028c29b804f0cba0bb400c85c9019a105404180670e4e18ac04381b509d249c434d81bd015a0b4481840ad8af61a64178814b0f3a2b9a041c97124e2007c05680828063485429b80c1014600c4135831b0af5032e70787a48183028c018852b04d6013c00c80c10ea618e2060c7f30aa24574060405b84d647142c640318ada24b434d85390a0a028c29b852b035a15b4176824b1c1e06f400c80db009e1fcc18e85c90452019c68c80c31c7a15c48ae8031213224ec02d84150f9a163412885190b96111c63181930276035c313886b01b2246449382a3019604bc2f686a50f421b843b18281083e135206cc45524760c7c25488bc81af25cc51080d724763a1439486e5168629bc378830281af235457391b72701016e02780a30ada38f400c915d0a6e016a018c56d0a7238f400c80a3009e457429b8031065a016e229857b25b60b72027c5390cba15b42e482ed0c0e013c051805b020e22ea02dc65d0b920bb4303805b03de013c099405b8cba0bb430385c9009e016c06b826b2429035e2b6865d05da181c2e4804f1c7a016c29580a301ae130431c40d78ada00642bd8e3d0a56028c3f992a701834c9c96280d88147197406b880901ae172406082ed061e14e409980a281af1fcc36680190b924c7c176856d094a346405380830a6e29ac06b413394d640740cf412d8cba0bb42b685c90d3603243d280670c560fa427492711c79049e9168d1320dd03ce3008be880e7259c0398aaf0a6e037e06f80171569037e06f806512ce01cc0108aae81bf037c55a8ab701e606f494a8a5c81e7019406d8ab701e612a455584a701be2ad40968127002e2abc2f4805f0a7212847f184831021049e0968ab71566037c55a85fd00ca030c55891cb237a1e62079c0df156a2adc0968b612275037e4b38537155e01ce0e4812d156201cc509810f156a037c74286e50de2259c2eb881520a9037e0968ab10252259a039c073156a195403280f3091d01ce022879920f2428452e406592ce006455781c900ca2ad40398a13008a1e643b48019155e42ec559407380ca2ad400c8aaf025a))) (q (q (ReplayFast.packedGroup 6 0xe8c1c0800f1a223344698803f005631cc31d80cf06f21a1469486e104fe02643ef8cb51012016a015ccd100aa14cc1c685c90c2e187c0eb85b3045219ac64d400f80aa0e8c2e481ed001e00fc024856317d5003e0f68055074614cc56f86170c3e026c2e480370cfa43a401581d718a616cc11480c11e2a003c5ef8bf70d8e2f5a015c02b00aa0e0430b861f0b2615c4299801d094e172431185c700ee02643ef880900b6091c9c38079a276041203bc02b03da026c00e8bd5180605041249311185d00de02a838d0b9201e409d8141001e303c3ca80cf019900ae30b861f0b2615c402a83a30a662b7c04d801d08260e3431085c90c46171c1f580bf006e1a84800826f0056012412387390b1a451c0109387019900de0f6805515be0e342e480770e72451c01b807900f604ec0078795004900de01b8048817f007425386210b8e030c12f834924fd00ae02a83a30a66185c30f8593003a104c1c685c90c46171c350900104de091c01592a700424e1c637938318c901de02a8adf071a172403b81d7045200dc06080bf00aa0e3466692d51991030602a838d018100de30f862107d607b42e48623006e00fc239827b17d50306662866b191902fe3358c9325aa325a03bcadf0092009403b80c7018201541c6802500f61a14370867d21b2307c6358c9302820734349826110ca0a7c657836d19f501de02a838d15be0124012807b0cfa43646628b75191a319460d82550cd609840a080bf00ed030602a838d15be009403d86870e7619f486c85c90b8e031c96a8c9718de308c12a866b04c207340a08077045232dc9c3409b8886007202ac0c100aa01ac04d83990742346a060c05500d6026c30b861f0b260434686409b80aa01ac30b861f0b262e841ca839b173604345cc4055974a00742e480c1082603746688d1106d2466c19e8ba708860f345e4887d2412309c5fd809b00aa31ca06ed28300d5030668f806b072e34c204dc525004901de071807680ab08d404d401d80aa00745d24055803a185c30f85930b4e16b456f80c101ca34c406e85c700d603bc1d18cd11a7633b468883fd05ba015401f82b5193603ac68040ef8b4e16b42244003840a000a075c18704ae081408140e99912081466040e5803a34c4060813502ca00742d385ad01ca01ac2248fef02a206241bd40e58c2e187c2c9801d0b4e16b406ec39d1a22043422440d997aa2f7c0e68bd6818f33345c68379199103062d385ad089900762d385ad003a0494226401d8182007456f80e71719030661180c103da2fda060c0fd018e341c06040c7829a33a2060c6210b92188c2e3861f0d3a0ecc6748c6f24fa093c17081bf270d007600e8b7f03da2dec0a4811c803b03741d080e501b21ce48a3914d018204ec4aa801d02ae05445e8401d8c42188c30b861f1826052400e40c1874201ac2d385ad089a11240f680c1197a498c9c780fd0d3a00fc0678c5c81830e8430b861f0b26171c16e8055053e031c0608bdf03ba2f5a063c025018e0a92072c3a10c2e187c2c985a70b8e16b466a8c2901ca33bc22482dd03da015414f813717fa327c34e81cd18e903961d0806b0a660394677813b19aa185c30f814d05a22ff4338803b10ca327a072c5af0b8e33bc16d82b5056e0b3206ec5c7063a03746148cef02a20b8206ec6170c42136c26680da81b313341fe85c9084e10941c683a107360f349be40c7807600f40638bd481af008439481e9024641ec0d1402581ae00945c1820518a10096103802481af2e3462c820318fd033e103931c819b316407185c727da01e4628813b0282317416e82b71805031e0ab811c815b07b45ef4049815a2e640248b82818317240a68794815b00fc01e8c648147055493140a192ae043c431409fa70e2f5204ec2f90685013e14482fb03921ba2011c1e3241a417c02782a70fc6042413a82790aee03d401140978ba6078c144808785f611c2038c2fb068501ae03585410032030c04b808700e2027402287990f022b8c2ae89cc813b025c51085d10bde1e6483c89cd245a25ca04bc54100322bc424d808713a225cc0e18a6f1592157457a4087800e1502033c12b00422cf404b8073010e019c1c68a350186261c2f085311672078c38f89e101762bf459d855b0bfe138c15587a8812f00840028b3c80cf00840338b3c810f008459e864d09022a0406d891f130e008459e82eb00cd01860108b470c9a01842408021168e036c27891671246262c0e4829d0dda19dc14d80678a7a1502030ca3900422d1c4c581290a622d02010c06700420184022879920f2030c04387810ab2262c4698a84810f17fc8e0806e8043008400a8061008a1e8c38a879f0ef2021c03385e101b601cc59d88a116720c8427185cf05e2193c93a811701fe15c450e85110a1e09c426e813503be0dd42809036811317ac14c87290dde4b0c88a4087810e0086033802100c1021e03385330a82046400a85e101b601cc32780fe80df1824088406780c2019c2f092f91236159c3a587831b2d019e5bc80c9037a019c00c84690221019e2b4816b0e85018600a8016809f15f43048266802b013c0188014809f005400580150a72005403780a1009e17842e4878700ce01842a586cc80c3005403780a1010e013c2f08061247e194c323856b0c0a0d841b380890a5619c42a7923d09fa) (ReplayFast.packedGroup 6 0x1ec44458904807f036c023804b00aa2cb408a888b007e016c035895d022a0724930829a80b714f4023403f822a222c01f4055808e014429b862d017a02345a6892913260bac01f40518096011c29b80510a2a29041448537132614c45a985d703c611c4179803e80a3011c32a848100a241e43878047017a2cb40258419165a012c6718a0880a3014404881c91295014635e898280970094028804b1219014601280470a6e2aec05e8b2d0bfa2ae455f8559022a02cc58a404b804a011c29b8abb017a2cb42fe8ab9157e156430686ef0caa12044b486bd1429011e0238049804a01ca023c0db14fa0a2c02390a10dde1e8c0248045001e14e40444049808e48a40248ac9007b00f45ab4047808e05bc024d2290a562d0c0248b2d0c9e2d7c27185e1012a001c4f7404989660be42e987c30c6e418c2b98b68808f011c2958021024616245964047801e01142c4804708aa0232023c0450f461c543d087630b1242141908b2d094e044a007c025001e043c520402580a2036c02380051656009400a8b2d00320154022879920f2428c44d8a8c808f00145958015165a012402d80c9037a1184023404980ba01240028b2b002a2cb4546804b14b1016e02488eb00b501760028b2b0092040406481bd002a2cb42e6808e80b700145958015165a17e489d405593d6270495d893680a3132c024c00516560054012804901860482024c60b000a2cac00a8b2d0bfa2ca48e7855d164a00c44ee403f8a6e2a3201ec55916bd0096012803d021e29040288b4d002a2cb4394908b009206f43cc869b0df6083c01f4051807a00940878a411baa012e08a818d125101264f58015165a173435f87292116204c3cc82330df600fe9b28a8c807b00940028a4716ae26645de8b5e804b00940028b2a804b005459685cd0bfa00c400c853900d600f4394908b13ba070c0128798807b0c8c51f89b3148a1154894403b88aa14e403540378a6e24a2019d21504221cc2015c1c525a1009649b89970032051c4c8401d85422c6485d8b1e801f0a7c00b400380ee000c0078631003a07b4012800f0006172431185c70c3e31cc9c38669049d007600e8025001e000c2d385ad074e42dc00185c90c46171c30f89c5023a093c04f4025801e000c0ac80ed0c42172431185c70c3e0cc44e287c505c20fd4121401d801e05dc001400f801e000c2d385ad074e0074227926301fa047a00ec0a30005003e674801d19c2003c676401d99d201ac00e838f19bd007600186210b92187c028836906de0cfc70783f0801f000c08683a719be0e6c03540038006003c2d385c70b5a00742278025056a0c9c16d4025972232f42d3800f0b5a0154227800300660e340248cf300c6000200ec01d0006015429980988007000c01985af0b8e009408d802a804b000c6608033191209545ca80e301d201541c685c9063a0a0c36f914727da306403e803b18c204ec3ca8be68007188c00e86210c2e187c01287870986098c2c3803d00060cbc3c183f1006e031404d4037803a171c16e8689098d000e012801d098600f402a80370066003c1c685af0b8e046c8f382db15be33a465e8c3b0002338467283f904ae05fc001402580aa188c00785c90b8e16b401f83ab004a0f2c629939d00ba11cc9af917f00964dbc0c68a188097012c30b861f0b2615c412f800f003a129c2d385c70b5a4a34106829f063a016c0f68bb5099e19ea02dc03307a1009601f8033004a01ec0c6805a80f716bc01985c70236225a02dc033004a01541c686230c2e171c19782dd023a02bc14f80d916f500fe02a8037001e16ac2d380330a66007431085c90b5e188c2d486170c3e00fc167813700f60eac704836506ba164c01a8417060e4e2c02d84730375026e01985c90b8e075c1218025131901ee30b861f0b2600dc0078055003a18842d484170dba0c1a01fc623001e169c30b85c70b5a00fc19782dd00f30544227403d875a007430b861f0b26105c2b880330b92188c2e3802118120f2c8c48025048e268c4d393870d6d00de00e8037001e169c2d687d4806f015403c80370c42172430f807b006600941a88037041e0154299801d0c2e187c2c98571082e00f4010863880f70f2c8bf83f1273900f62e485c7134e1b6c4d140378c4217242d680770ae200f404d801d094e188c30f8b83048e00da025c0ad19a100f631180550a66007430f8077013215c425380a1048e00f401b8c58807b00f402580be807b00ec01e8c2517a9012e12a86230c3e091c019802500aa2b7c0ae8533071a007425385c90b8e01ec33e90d9006e035c02540bf8066009402a838d191231ec12b8c51007a08ac9a140a18c4217242d6809b98a6123484c4079801e0eaa03bc6170c3e164a031c4090a1501260078d1f17e226ec670403f8b92171c0504033801e01541c6801d094e172431186170c3e164c29986a10ae24ab43389001048e007c0198037170631bc62c8c671f9e315462e806307f6094c15b82b3180631840c182e701e2446c1e683710f92319201bc5c90b8e00fa007c055003a129c2e486230c2e171c30f800f0a66164c2b880370d4240045c18247007f4e1c0108078806f185c30f80550b2614cc00e8099003a169c2d78429001e2e9431186170b8e479c197922105b900ae16d8cda801f01541c6801d0c2e187c2c98adf0a66)) (q (ReplayFast.packedGroup 6 0x129c2518ce6802b15a402a802f035e0054064869b0f4a00fc8bc80a9122200ca00dc5690012009c540865b0036019200ac1bd0cb600842f583cb002a00fc29f8ad70ae2160444a879c802b422c3cc8769004e275400e81108013036c84587990df6009c24d8009146a00d454040098012003430384330bd202042b48063002a20bc0234009895219bc00f8008806b0a34407401d804e007494a828e805f009c4c3803512b600e425781bd005e41cc3d18799096601cc4c58147025a24d201cc021131d00d601d802f81b600640138986804714e40114025894a0092013c10f008a1e6401a81bd20f2009c230802e806b009c064402fa14229ca015c56f049e18740d84027804e043c022879920f21da485d90a11509009e010810f008a1e643cd81c9118e262c2ac873d02c2030a00dd1e101c1005600f801b09ae136425d80150042063436781350bd200ac013856701023fac01f844f04b643e2015c0c903ae02042b4825b00b9006e00f80270ad2196c00d4027803e075c1dd80c8803f007c0218015026a00d4013802b23e216d499d8285094e014c035402b8086005409a813b057a00ac7618f930a2e149428f803d1f6200e47db8f0304b210247da80e71bb900ae0f982bd026a17a408c802b00d603449bd8389082e00bc03f83ab2206056c1b28050804f012c09a8cd70dee009c951404b86160d2a01ac01f0086008400a81350bd21fdc18b82c925464bac148828500d64f6c67884a700a5009e9ed8026803f010c0108015026a0b442f488af018601143d08763003e3804253802b09a2036a00fc5e9003e170c92d401f9ca21fdc18b85e9006a007c2f3819727b6132201ac5e903fe1e240af85e703e600d2021c08900861fdc0fc802100861fdc18b8015115e021c022879920f204d42f482cd0a0216f414387832392012a044c0430fee008400a8291011206a418b82cc8113010c3fb88af010e0204064856f0fc9010e043801505a20624044801f0522420c80085fb00861ac2044c01505a2021c09a808903ee0204064856f0152093a044c01505a2022414992c0811300540448021026a17a401a843503b603241e0925a8113022c043c021002a021c2f889e9126a4aec4df4087808a1e6483c89e1130e01a695b8a8080a7030c08c805301b500560878a35021e01a4299801480d3261c0108b3f167219e4540402b804204640358285070a146a008c0110256036a008c00500e614dc03385310256021c11b80c303ae193400884810056278c09489b08057158413b90130d9601a40154011800a14dc03385310bb20b6447d892100223e842b0800d0ed603ca043c1c900cd01f6797838d017602e201bc56f094600da03dc83d001901de03b807b00fa08ac7a183991e8d01f67c48399110501ee03b839f0726220c1158f4a80ef01ec03b822b1b5a0e446d5407b9b1a08ac6d440779b1e0e446c9407186321c4c0a988330fa20e4415d406d86a607aa001c003062500e6001803880c7000c055405f8006146202ec00306f9016e001859080ab000c44f405180062a62025c003108901260018520808f000c9f1403f8006087201ec0030e5500de00188c0804b000c3154023802a14ac03580150032046406d800700424a2452a85ed0032030c5b580930f3241e403680231472051c4d840238f3e1de43cc90790042078c479922d0872279200ac017004a008c00a810f15022cfc2cc8830804b043c51a40238486043c0358023004a03240de803708aa1ca45254037819206f400a810f006e46dc5294037819206f408790730f3241e402f4025804601ac06d8003023200540878b3f0ade0bb401b8025001900de83987a10ec633d2012c6070942330a011c10f002a2cfc00182ed021e008c2b78b71001a009484587990df60294540402580060bb4011856f16e2003425188c1021e282c0b18709252a06f40654023821e005443d80c9037a1ca45288a65049a1e2a007c5fd00e1003601f800d02562cb2006c03f0032003c0068b57006e195c02e853116a6175c4c981e30512021c024400d807e01240068037001e008c4cc8657017a252c5968297163601c2011c023001e2caa011c1c90092003401b803f0cae02f42988b2d0bfa008c521807124de23ac4624023807e00dc32b800d04ce05e4504400d806e00fc012800d0046195c01e80470ac22aec52081271325011e006803d007e00dc0118657004a27ac4d989c9017a14c459689ed012e24da01ec00d0a6e008e007803f13de158402a400d801e00940068ac100c600942ac8abe801b003c00680510079003629b803f001a00dc32b8023008e14c45a98a430abe0a9c4758b0a804700fc0068023008f264c2ac8996804700dc01f8657008e012c50480231519003659680bd001a2c242ad8b54809700fc01b865709660be42e987c320c6129c340804b00ba157c513404b8ba60be4145804a80470724011404b83c611c201bc00f008e249401b804704c9003e010800f00920114596858914f9003e01f8019001d011e025805b008e023408a8c0b1305018e29b8aba80bb14dc520405b808e01ac29e8047011a0094560811511162a4a02ac01916ad014600c803e808f011c595803f0996059c22d92fd14f9012e01f80191649011e08a80250a6e01cc59280bd165a222c53e403f80aa2cb4028804b007e) (q (ReplayFast.packedGroup 6 0x3c0068007096a157c4458a72800f000c4bc853d0a62001c4c4400d800a01cc007800d1116256a006c0150c0212d42ab8003000a0724251811d09e214f4132800d031e15341fa8bc11aa9003e08a82648003003c000401580f6000a009c12b0ab22d22007c01101b600140018073001e157c0098a2512f214c404b8afe801f001403985fd001e0aba009c559000a01cc34084a71a8a28e2008c003000a004426580150003000c2ed80010a6228f44c78b4500261af426f80b104cd004600280110bfa01cc4c58559013a256a008c00500e6132c02780110006001400ac65512d500468dd8a38801314dc0014005800a000a003c55f0a5e4e42001c003003600c401e800703860022003c0010006005400c80310122019400380108013030c0038ac9005d000e0398009000600f40038001007217f43c0870f20de006a004c02f000201942b48003000e00b401c4007800e009c0044007800e00f42ae8016803b0a242ea8470802b063400280688023000c58a400d80ea01aa005c067167d000e00d80c30136005c00181c5007a01fc04380c30ade020402a4003800601fc04380c309c200bc00592e901bd002e0178607063a153c00585710da1002e01e803700e5000e06180870e9600e2000c0010082002c008800300160104095864f0a7a024c00b8009012200343338fcd23720bc4045808903420232006c003003a181402d82ef0a7a000c00580090122010404980151a0a1dc437785e30c9e00343d5801e803b000c0058491003a14f4050401f80d20a7200ec04100160046095864f0a7e120416981948007000400380410256007c2ff8021012600242ac801d0006008c042823b0035000e0038009000612842b48011045e029c2b8927d08b20fc200ec007004a04ac0108009003e01748dc81bd0056029c00e4025825615a4327860501020092011c03502f2008a010c53d018a001c2b480410256193c302808117fe016405d80d31e5e129200fc0070256193c00b853d00d6018400b8a9713422d94175848112550076040833b04e100462f1863d01a9003600b80090076007401440038052005c01f8008800300042ec80b7000214f400f85d90082193c302901905be008403c80010c9e40640ac80010a7a1764020806b003e14dc302864f05be008403e8647086a075c25386ab00060034300812b00660dbc02b8011126a389440f83a103ae030c712881f0732020c49c8a0120c900ce21d8071056201dc49a402180be4af200fc0050001000e000853d00021d4400185d90082193c3028b0f003e0132001c5d90c0a000c139401180221c4a00fc05f1d7500760e590a10dd61b943bd913d05160642000c0410c9e00048fb86731871000600f80070256030c0208093003e00c416d80010012008400e80278ab2005a010c1e30066121c023401f802e010404984e30256193c06185e1003e009c04a8020803f178401e80410126138c00f8567008600cc11c8131008a15c471e40438082024c32785d7245a1bac37287790de2415417888c324bd007e02080930c9e007c011803500a2010c07d82db0062012c91686e50de2190c17880170bc2230c0984043808209b200fc01f000e026401e401f8012157c021809100a6072400ec031004e00745d8801e808700242af8041012647fc00480430d7a0122021c0090abe010404984df09ea1db40958043004e126483e4049a14200ca020c12b0c9e15fc46e8891013e14ac024830d0a6601ac051853100de00240eb8091161e005c006806324aa138485d87670ede1dc43b987330dde01041a983af034e01b479483dd045a023c0c082b88147012429880308093193c2bf852b16ba0122029c12b00a5020e78f8e19045a3c9a024c533009214c40eb8091013e01ac051894701063cc2051c5310122027c0eb812b00d614c479b8199011e14946d7404983ae224446e86050a6214cc04882e105b601ac156815910fe10ec02440a1801202448dc8016813f159c2bf822e807f121c01f40318062002400d81c9013e1dc437790a1005d027e01880090036072485d801681370064004c00916790266004810a812700245a1409180124e1a047c009254102360048694811700244f940898012488a043c0091035020e0048a3080ff00248ea406f8012082a034c0090cf50196004924a80c70024589405d801248a2029c009243d01460048a2e809700244ed40478012295a022c0091435010e004899e807f0024405403d8012279a01dc009103900e60048b4a806b002453c40338012283a017c009150d00a60048854804f00244b1402380122602010c0091281007e004896e803b00244a9401b8012263200bc009168d0056004800b038d002600a80230011005600b8009008a1e6483c8015018600bc00e92b7038601bc01880450f32030c00d401d8012005c01880450f320054061802113ca17fc00d828b0a5601143cb8fdf0f3e1de44f489e30b9a138c90385731776143c253842b06ea1f2a00dc01d0f01005e0108009003600bc0148017008a1e6483c801d256e01cc2c489e8803b26fc2ae8a848037008400b80450f32006c94487808037030c00ac019001300840178009004e2cfc84580270f3241e403489e0801300840048027167d00260138b3b010215a400480210036063400a87430a6615c4536913b0106) (ReplayFast.packedGroup 2 0x10186125c00a40018002001c004800d000a000c0058073146a0bec2988b3903c60072006c003000a19540058073090226f44458a80800f00040018537130d0006001801101b604ac0008657000e004c4c78bb503920a7429886eb016a2d12003c0030cae001400a860100e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32677 : (runProg 6 (evenMask 217) (s32677,get4 s32677 0) p32677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h42 h64 h78 h79 h80 h84 h88 h90 h93 h104 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4168 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,Z5312,Z971,Z971⟩,⟨(R u7 Z1990 7),Z6172,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6906 u88 88),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z185,(R (R Z4516 u42 42) u106 106),Z185,Z185⟩,⟨(R Z1206 u56 56),(R (R (R Z5545 u42 42) u93 93) u106 106),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2332,(R Z6408 u88 88),Z2332,Z2332⟩,⟨Z3353,(R Z7128 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4803 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1565,(R (R (R Z5713 u42 42) u106 106) u117 117),Z1565,Z1565⟩,⟨(R u116 Z2598 116),(R Z6586 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3595,(R (R Z7357 u28 28) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z720 7),(R Z5146 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1793 107),Z5968,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 Z2857 120),Z6772,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3806,(R (R Z7623 u104 104) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4316 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R (R Z5444 u42 42) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2052,Z6212,Z2052,Z2052⟩,⟨(R u126 Z3205 126),(R Z6972 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4568 u42 42) u106 106),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1352,(R Z5586 u93 93),Z1352,Z1352⟩,⟨(R u126 Z2382 126),Z6440,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,Z7176,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4863 u42 42) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5752,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z6644,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3644,(R Z7508 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5179 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R Z6010 u104 104),Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R Z6813 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3863,(R (R Z7714 u88 88) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4382 u42 42) u93 93) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,Z5482,Z1119,Z1119⟩,⟨(R u107 Z2232 107),Z6260,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3256,Z7040,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z315 7),(R Z4636 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1381,Z5630,Z1381,Z1381⟩,⟨(R u107 Z2438 107),(R Z6498 u88 88),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,(R (R Z7244 u88 88) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z555,(R Z5071 u84 84),Z555,Z555⟩,⟨(R u65 Z1694 65),(R (R (R Z5779 u42 42) u106 106) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2722,Z6717,Z2722,Z2722⟩,⟨Z3725,Z7533,Z3725,Z3725⟩⟩,⟨⟨(R u26 Z873 26),(R Z5227 u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1902,Z6068,Z1902,Z1902⟩,⟨(R u121 Z2962 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3885,(R Z7799 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4432 u42 42) u106 106),Z88,Z88⟩,⟨(R u7 Z1146 7),(R Z5515 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2266 u42 42) u43 43),Z6366,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3317,Z7088,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R Z4716 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5666 u42 42) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6542 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7320,Z3550,Z3550⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1744,(R Z5834 u117 117),Z1744,Z1744⟩,⟨(R u62 Z2790 62),Z6741,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3760,(R Z7582 u88 88),Z3760,Z3760⟩⟩,⟨⟨Z922,(R (R Z5271 u42 42) u106 106),Z922,Z922⟩,⟨Z1956,(R Z6128 u88 88),Z1956,Z1956⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6885,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5423 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z6184,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3181 62),Z6918,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z191 u84 84),Z4545,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5550 u42 42) u93 93) u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2344,Z6414,Z2344,Z2344⟩,⟨Z3372,(R Z7141 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4822 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1579,Z5726,Z1579,Z1579⟩,⟨Z2613,Z6604,Z2613,Z2613⟩,⟨Z3611,(R Z7366 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u80 Z801 80),(R (R (R Z5152 u42 42) u84 84) u106 106),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u107 Z1808 107),Z5980,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2868,(R Z6795 u88 88),Z2868,Z2868⟩,⟨Z3823,Z7660,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4330 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5457,Z1076,Z1076⟩,⟨(R Z2056 u56 56),Z6222,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3209 126),(R (R Z6987 u88 88) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z292,(R (R (R Z4574 u42 42) u106 106) u117 117),Z292,Z292⟩,⟨(R Z1364 u28 28),Z5606,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z6460,Z2404,Z2404⟩,⟨Z3433,Z7185,Z3433,Z3433⟩⟩,⟨⟨Z514,Z4877,Z514,Z514⟩,⟨(R u80 Z1642 80),(R (R (R Z5764 u42 42) u106 106) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2665,(R Z6658 u108 108),Z2665,Z2665⟩,⟨Z3651,(R Z7516 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5189 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1860 116),Z6020,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2950 121),Z6821,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3873,(R Z7742 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4394 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1125 u88 88),Z5487,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6276 u104 104),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3260,Z7044,Z3260,Z3260⟩⟩,⟨⟨(R u71 Z319 71),Z4654,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,Z5641,Z1390,Z1390⟩,⟨(R Z2451 u79 79),(R Z6510 u88 88),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3506,Z7266,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5785 u42 42) u106 106) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2729,(R Z6721 u28 28),Z2729,Z2729⟩,⟨Z3733,(R Z7547 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u26 Z879 26),Z5239,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1922 u117 117),(R Z6086 u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6857,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3915,Z7820,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2299,Z6376,Z2299,Z2299⟩,⟨Z3322,Z7092,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4754 u84 84) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1471 u30 30),(R Z5683 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2542 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z7328 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z5119 u84 84),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R Z1759 u106 106),(R Z5848 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6750,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3776,(R Z7590 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z938,(R (R Z5276 u42 42) u106 106),Z938,Z938⟩,⟨Z1968,Z6136,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6890 u88 88),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4200 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z5430 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z6192 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),Z6926,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4560 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5562 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,Z6424,Z2348,Z2348⟩,⟨Z3382,(R Z7148 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4834 u117 117),Z440,Z440⟩,⟨Z1597,Z5732,Z1597,Z1597⟩,⟨(R Z2635 u52 52),(R Z6614 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3616,(R Z7490 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R (R Z805 u78 78) u79 79) 80),(R Z5165 u84 84),(R u80 (R (R Z805 u78 78) u79 79) 80),(R u80 (R (R Z805 u78 78) u79 79) 80)⟩,⟨Z1820,(R Z5990 u28 28),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6801 u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3835,(R (R Z7691 u28 28) u88 88),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4344,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R (R Z5465 u42 42) u106 106),Z1082,Z1082⟩,⟨(R (R Z2105 u42 42) u43 43),Z6240,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨Z3230,(R Z6994 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4582 u42 42) u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1370,(R (R Z5612 u42 42) u106 106),Z1370,Z1370⟩,⟨(R Z2423 u43 43),Z6472,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3447,Z7208,Z3447,Z3447⟩⟩,⟨⟨(R Z519 u43 43),(R Z5060 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1659,(R (R Z5769 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6674 u104 104) u108 108),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3670,(R Z7523 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5212 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,⟨(R u121 Z2954 121),(R Z6831 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3877,(R (R Z7750 u28 28) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4407 u93 93) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5495 u117 117),Z1129,Z1129⟩,⟨(R (R u107 Z2240 107) u108 108),Z6350,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3293 126),(R Z7058 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4671,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1426,Z5652,Z1426,Z1426⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z6518 u88 88) u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3519,(R Z7274 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z5098 u84 84) u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨Z2741,(R Z6727 u108 108),Z2741,Z2741⟩,⟨Z3739,(R (R Z7557 u104 104) u108 108),Z3739,Z3739⟩⟩,⟨⟨Z897,Z5256,Z897,Z897⟩,⟨Z1926,Z6102,Z1926,Z1926⟩,⟨(R u57 Z3022 57),(R Z6864 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z3990,(R (R Z7843 u104 104) u108 108),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4474 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5531 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,(R Z6384 u104 104),Z2306,Z2306⟩,⟨Z3327,Z7100,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z389 1),(R Z4762 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z5691,Z1553,Z1553⟩,⟨Z2560,(R Z6560 u28 28),Z2560,Z2560⟩,⟨Z3572,Z7337,Z3572,Z3572⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5126 u84 84),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1763 u106 106),(R Z5859 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2825,Z6755,Z2825,Z2825⟩,⟨Z3783,(R Z7594 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z943,Z5292,Z943,Z943⟩,⟨(R Z1974 u104 104),Z6142,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6894,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4230,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z5439 u117 117),Z1046,Z1046⟩,⟨Z2031,Z6200,Z2031,Z2031⟩,⟨(R u126 Z3201 126),Z6952,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4564 u42 42) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5576 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2362 62),(R Z6432 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,(R Z7158 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4854,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1604 u79 79),Z5742,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u116 Z2643 116),Z6632,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3632,(R Z7497 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z5170 u84 84),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1827,Z5998,Z1827,Z1827⟩,⟨(R u57 Z2940 57),(R Z6808 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3859,(R Z7705 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4356 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5469 u42 42) u106 106) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),(R Z6252 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3234 u64 64),(R Z7005 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4587 u42 42) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1376,Z5625,Z1376,Z1376⟩,⟨Z2430,Z6484,Z2430,Z2430⟩,⟨Z3456,(R Z7227 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R Z540 u79 79),(R Z5066 u84 84),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u1 Z1672 1),(R (R Z5774 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6688 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3691,(R (R Z7527 u28 28) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),Z5220,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,Z6048,Z1895,Z1895⟩,⟨(R u121 Z2958 121),(R Z6840 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3881,(R Z7772 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4422,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5505 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,(R Z6358 u88 88),Z2261,Z2261⟩,⟨(R u126 Z3303 126),(R Z7084 u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4691,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5661,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u80 Z2490 80),(R Z6532 u88 88),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3531,Z7308,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z5103 u84 84) u93 93),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1735,Z5827,Z1735,Z1735⟩,⟨(R u62 Z2777 62),(R Z6737 u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3756,Z7572,Z3756,Z3756⟩⟩,⟨⟨(R Z913 u84 84),(R Z5264 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1940,Z6120,Z1940,Z1940⟩,⟨(R u121 Z3045 121),(R (R Z6874 u104 104) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4020⟩⟩,⟨⟨⟨Z163,Z4494,Z163,Z163⟩,⟨Z1199,(R Z5540 u93 93),Z1199,Z1199⟩,⟨Z2316,Z6400,Z2316,Z2316⟩,⟨Z3339,Z7104,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z404 1),(R Z4770 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1557,(R (R Z5709 u42 42) u106 106),Z1557,Z1557⟩,⟨(R Z2585 u58 58),Z6576,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3589,(R (R Z7349 u88 88) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R Z5138 u42 42) u84 84) u106 106),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1788,Z5956,Z1788,Z1788⟩,⟨(R Z2848 u56 56),Z6766,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3789,(R Z7607 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R Z966 u84 84),Z5301,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R Z6152 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3120 u108 108),Z6898,(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R (R Z4151 u42 42) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4170 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R Z5418 u93 93),Z973,Z973⟩,⟨(R u7 Z1992 7),Z6178,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6909,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z188 u84 84),Z4528,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1207 u56 56),(R (R (R Z5546 u42 42) u93 93) u106 106),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2334,(R Z6410 u28 28),Z2334,Z2334⟩,⟨Z3355,(R Z7130 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R Z4809 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R (R Z5715 u42 42) u106 106),Z1566,Z1566⟩,⟨(R u116 Z2599 116),(R Z6588 u108 108),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3596,(R (R Z7358 u28 28) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1796 107),Z5974,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 Z2858 120),(R Z6774 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3818,(R (R Z7633 u28 28) u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5452,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),(R Z6214 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3206 126),Z6973,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4570 u42 42) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1358,(R (R Z5588 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u126 Z2388 126),Z6448,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z7179,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z4864 u42 42) u106 106) u117 117),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5761 u42 42) u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2648 116),Z6652,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3645,(R (R Z7512 u28 28) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z825 1),(R Z5181 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1847 116),(R Z6012 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2947 57),(R Z6814 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3864,(R (R (R Z7723 u88 88) u104 104) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,Z5483,Z1121,Z1121⟩,⟨(R u107 Z2233 107),Z6264,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3257,Z7041,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z316 7),Z4644,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,Z5631,Z1384,Z1384⟩,⟨(R u107 Z2439 107),(R Z6500 u88 88),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3501,(R (R Z7253 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z561,(R Z5072 u84 84),Z561,Z561⟩,⟨(R u65 Z1695 65),(R (R Z5781 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2723,Z6718,Z2723,Z2723⟩,⟨Z3726,Z7539,Z3726,Z3726⟩⟩,⟨⟨(R u26 Z875 26),(R Z5229 u93 93),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1919,Z6076,Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z6847 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3886,(R (R Z7808 u104 104) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4440,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2267 u43 43),Z6368,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3318,Z7089,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R Z4719 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R (R (R Z5668 u42 42) u106 106) u117 117),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z6544 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,(R Z7322 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5113 u84 84) u93 93),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1750,Z5837,Z1750,Z1750⟩,⟨(R u62 Z2792 62),Z6742,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3762,(R (R Z7584 u88 88) u108 108),Z3762,Z3762⟩⟩,⟨⟨Z926,(R (R Z5272 u42 42) u106 106),Z926,Z926⟩,⟨Z1957,(R Z6130 u28 28),Z1957,Z1957⟩,⟨(R u121 Z3057 121),Z6887,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4184 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5425 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6186,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3191 62),Z6920,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4552,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5559 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨Z3373,Z7145,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4828 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1584,Z5727,Z1584,Z1584⟩,⟨Z2632,Z6608,Z2632,Z2632⟩,⟨Z3613,Z7367,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z802 80),(R (R (R (R Z5153 u42 42) u84 84) u106 106) u117 117),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1814,Z5984,Z1814,Z1814⟩,⟨Z2869,(R Z6796 u28 28),Z2869,Z2869⟩,⟨Z3824,(R Z7663 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4331 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,Z5458,Z1077,Z1077⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨(R u126 Z3210 126),(R (R Z6988 u88 88) u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4575 u42 42) u106 106) u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1365 u28 28),(R (R Z5609 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,Z6464,Z2411,Z2411⟩,⟨Z3437,Z7203,Z3437,Z3437⟩⟩,⟨⟨(R Z515 u43 43),(R Z4890 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u80 Z1644 80),(R (R Z5766 u42 42) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6660 u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3661,(R (R Z7517 u88 88) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R Z5192 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6026,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2951 121),Z6822,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3874,(R (R Z7743 u28 28) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4399 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u88 88),Z5488,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6280 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3263,(R Z7049 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u71 Z321 71),(R Z4659 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,Z5642,Z1391,Z1391⟩,⟨Z2454,(R Z6512 u88 88),Z2454,Z2454⟩,⟨Z3509,(R Z7267 u104 104),Z3509,Z3509⟩⟩,⟨⟨Z574,(R Z5094 u84 84),Z574,Z574⟩,⟨(R u65 Z1703 65),(R (R Z5788 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z6723,Z2735,Z2735⟩,⟨Z3735,(R Z7548 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u26 Z882 26),Z5247,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1923 u117 117),(R Z6088 u108 108),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,(R Z6858 u104 104),Z3018,Z3018⟩,⟨(R Z3918 u93 93),(R (R Z7823 u104 104) u108 108),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4462,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5524 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2300,Z6378,Z2300,Z2300⟩,⟨Z3323,(R Z7096 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4755 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1472 u30 30),Z5685,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2547 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z7333 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5122 u84 84),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1760 u106 106),(R Z5849 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u126 Z2815 126),Z6751,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3778,(R Z7591 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z940,Z5286,Z940,Z940⟩,⟨(R Z1971 u104 104),Z6138,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3071,(R Z6891 u28 28),Z3071,Z3071⟩,(R (R Z4134 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4206,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,(R (R Z5433 u42 42) u106 106),Z1038,Z1038⟩,⟨(R u71 Z2021 71),(R Z6194 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3198 126),Z6946,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4561 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5564 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z6426,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,Z7149,Z3384,Z3384⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4836,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5736,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2637 u52 52),(R Z6616 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3618,(R Z7491 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R (R Z806 u78 78) u79 79) 80),(R Z5166 u84 84),(R u80 (R (R Z806 u78 78) u79 79) 80),(R u80 (R (R Z806 u78 78) u79 79) 80)⟩,⟨Z1822,(R Z5992 u28 28),Z1822,Z1822⟩,⟨(R u120 (R (R Z2928 u88 88) u104 104) 120),(R Z6802 u108 108),(R u120 (R (R Z2928 u88 88) u104 104) 120),(R u120 (R (R Z2928 u88 88) u104 104) 120)⟩,⟨Z3837,(R (R (R Z7693 u28 28) u88 88) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4346,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1083,(R (R Z5466 u42 42) u106 106),Z1083,Z1083⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6244,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3231,(R Z6995 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4583 u42 42) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1372,(R (R (R Z5613 u42 42) u106 106) u117 117),Z1372,Z1372⟩,⟨(R Z2426 u43 43),(R Z6476 u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3451,Z7209,Z3451,Z3451⟩⟩,⟨⟨(R u107 Z523 107),(R Z5062 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1663 1),(R (R (R Z5770 u42 42) u106 106) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6676 u104 104) u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3677,(R Z7524 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),Z5214,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z6034,Z1888,Z1888⟩,⟨(R u121 Z2955 121),(R Z6832 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3878,(R (R Z7754 u28 28) u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4414 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z5498,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2241 107),Z6352,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3294 126),(R Z7064 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4674,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1427,(R (R Z5653 u42 42) u106 106),Z1427,Z1427⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6520 u88 88) u108 108),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3521,(R Z7278 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z580,(R Z5100 u84 84),Z580,Z580⟩,⟨Z1724,Z5823,Z1724,Z1724⟩,⟨Z2744,Z6731,Z2744,Z2744⟩,⟨Z3741,(R Z7558 u104 104),Z3741,Z3741⟩⟩,⟨⟨Z909,(R (R Z5258 u42 42) u106 106),Z909,Z909⟩,⟨Z1928,Z6108,Z1928,Z1928⟩,⟨(R u57 Z3029 57),(R Z6865 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z3996 u93 93),(R (R Z7845 u104 104) u108 108),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4476 u42 42) u106 106),Z160,Z160⟩,⟨Z1183,(R (R (R Z5532 u42 42) u93 93) u106 106),Z1183,Z1183⟩,⟨Z2308,(R Z6386 u108 108),Z2308,Z2308⟩,⟨Z3328,Z7101,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4764 u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,Z5701,Z1554,Z1554⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6566 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3574,(R Z7338 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1764 u106 106),(R Z5871 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2836,(R Z6759 u104 104),Z2836,Z2836⟩,⟨Z3784,(R Z7596 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z958,Z5296,Z958,Z958⟩,⟨Z1975,Z6144,Z1975,Z1975⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6895,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4240 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1047,Z5441,Z1047,Z1047⟩,⟨Z2035,Z6202,Z2035,Z2035⟩,⟨(R u126 Z3202 126),(R Z6955 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4565 u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5580 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6434 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3390,(R Z7159 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4860 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5743 u117 117),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u116 Z2644 116),(R Z6634 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3633,(R Z7501 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z811,(R Z5171 u84 84),Z811,Z811⟩,⟨Z1829,Z6002,Z1829,Z1829⟩,⟨(R u57 Z2941 57),Z6810,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3860,(R (R Z7707 u88 88) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4364,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1102 u30 30),(R (R Z5471 u42 42) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 Z2226 107),(R Z6254 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3235 u64 64),(R Z7017 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4588 u42 42) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1377,Z5626,Z1377,Z1377⟩,⟨(R u107 Z2432 107),Z6492,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3458,(R Z7228 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z546,(R Z5067 u84 84),Z546,Z546⟩,⟨(R u1 Z1674 1),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2706 116),(R Z6690 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3696,(R Z7528 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z859,(R Z5223 u93 93),Z859,Z859⟩,⟨Z1897,Z6052,Z1897,Z1897⟩,⟨(R u121 Z2959 121),(R Z6841 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3882,(R Z7778 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4429 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),Z5508,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2262,(R Z6360 u88 88),Z2262,Z2262⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7085 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z334,Z4692,Z334,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),Z5662,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6534 u28 28),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3545,(R Z7309 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R (R Z5105 u42 42) u84 84) u93 93) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1738 u42 42),Z5830,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u62 Z2780 62),(R Z6738 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3757,(R Z7574 u108 108),Z3757,Z3757⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5266,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1945,Z6122,Z1945,Z1945⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6875 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4030⟩⟩,⟨⟨⟨Z164,Z4506,Z164,Z164⟩,⟨Z1203,(R Z5541 u93 93),Z1203,Z1203⟩,⟨Z2318,Z6402,Z2318,Z2318⟩,⟨Z3341,(R Z7107 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4774 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1560,(R (R Z5710 u42 42) u106 106),Z1560,Z1560⟩,⟨(R (R Z2586 u52 52) u58 58),Z6578,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3591,(R Z7353 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5141 u84 84),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R Z1789 u43 43),Z5958,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2849 u56 56),(R Z6768 u88 88),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3801,(R Z7608 u108 108),Z3801,Z3801⟩⟩,⟨⟨(R Z967 u84 84),Z5302,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6154 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3124,Z6900,Z3124,Z3124⟩,(R (R (R Z4152 u42 42) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4171 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,(R Z5420 u93 93),Z976,Z976⟩,⟨(R u7 Z1993 7),Z6180,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6911,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z189,Z4536,Z189,Z189⟩,⟨(R Z1208 u56 56),(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2336,(R Z6411 u28 28),Z2336,Z2336⟩,⟨Z3357,(R (R Z7132 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4816 u42 42) u93 93) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1572,(R (R Z5716 u42 42) u106 106),Z1572,Z1572⟩,⟨(R u116 Z2602 116),Z6592,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3608,Z7362,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),Z5976,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 Z2859 120),(R Z6775 u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3821,(R (R Z7639 u88 88) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5454 u42 42) u106 106),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2054 u56 56),(R Z6216 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3207 126),(R Z6978 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z270,(R (R Z4571 u42 42) u106 106),Z270,Z270⟩,⟨Z1359,Z5596,Z1359,Z1359⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6452 u88 88),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3428,Z7182,Z3428,Z3428⟩⟩,⟨⟨Z493,(R (R Z4866 u42 42) u106 106),Z493,Z493⟩,⟨(R u80 Z1635 80),(R (R Z5762 u42 42) u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2649 116),(R Z6654 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3647,(R Z7513 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z828 1),(R Z5182 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1848,(R Z6014 u108 108),Z1848,Z1848⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6818 u88 88),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3866,(R (R Z7737 u28 28) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1123 u88 88),(R Z5484 u117 117),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u107 Z2234 107),Z6268,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3258,(R Z7042 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u7 Z317 7),Z4648,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,Z5636,Z1388,Z1388⟩,⟨Z2441,(R Z6502 u88 88),Z2441,Z2441⟩,⟨Z3503,(R Z7261 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z5088 u84 84) u93 93),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u65 Z1698 65),(R (R Z5782 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2725,Z6719,Z2725,Z2725⟩,⟨Z3729,(R Z7541 u104 104),Z3729,Z3729⟩⟩,⟨⟨Z877,(R (R Z5231 u93 93) u117 117),Z877,Z877⟩,⟨(R Z1920 u117 117),Z6080,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2964 121),(R Z6852 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3895,(R Z7809 u104 104),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5519 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3319,(R Z7090 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),Z4732,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1469 u30 30),(R (R Z5670 u42 42) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2535 121),(R Z6546 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z7323,Z3563,Z3563⟩⟩,⟨⟨Z615,(R (R Z5114 u84 84) u93 93),Z615,Z615⟩,⟨Z1751,(R Z5839 u117 117),Z1751,Z1751⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6743 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3763,(R Z7588 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z932,(R (R (R Z5273 u42 42) u106 106) u117 117),Z932,Z932⟩,⟨Z1959,(R Z6132 u28 28),Z1959,Z1959⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6888,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4187 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5427 u93 93) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z6188,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6921 u88 88),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z194,(R (R Z4558 u42 42) u106 106),Z194,Z194⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5560 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2346,Z6418,Z2346,Z2346⟩,⟨Z3375,Z7146,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),Z4830,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1586,Z5730,Z1586,Z1586⟩,⟨Z2633,(R Z6610 u104 104),Z2633,Z2633⟩,⟨Z3614,Z7377,Z3614,Z3614⟩⟩,⟨⟨(R u80 Z803 80),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1818,(R Z5986 u88 88),Z1818,Z1818⟩,⟨(R Z2877 u117 117),Z6798,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3830,(R Z7669 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4332 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R Z5460 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2100 57),Z6232,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,(R Z6992 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4576 u42 42) u106 106) u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1368,(R (R Z5610 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2415,Z6468,Z2415,Z2415⟩,⟨Z3443,(R Z7204 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R Z517 u43 43),(R Z5058 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u80 Z1651 80),(R (R Z5767 u42 42) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2694 116),Z6664,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3663,(R (R Z7518 u88 88) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R Z5208 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z6825 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3875,(R (R Z7744 u28 28) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4400 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,Z5492,Z1127,Z1127⟩,⟨(R (R u107 Z2238 107) u108 108),Z6284,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3291 126),Z7054,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4660 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R Z5648 u117 117),Z1392,Z1392⟩,⟨Z2459,(R (R Z6514 u88 88) u104 104),Z2459,Z2459⟩,⟨Z3512,(R Z7268 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z575,(R Z5096 u84 84),Z575,Z575⟩,⟨(R u65 Z1704 65),Z5817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,Z6725,Z2738,Z2738⟩,⟨Z3737,Z7549,Z3737,Z3737⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5248 u42 42) u106 106),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨(R u57 Z3019 57),(R Z6859 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z3934 u42 42) u106 106),(R Z7827 u108 108),(R (R Z3934 u42 42) u106 106),(R (R Z3934 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4464,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5528 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2302,Z6380,Z2302,Z2302⟩,⟨Z3325,(R Z7097 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4758 u42 42) u84 84) u106 106),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u126 Z1541 126),Z5686,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7335,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z5123 u84 84) u117 117),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1761,Z5856,Z1761,Z1761⟩,⟨(R u126 Z2816 126),(R Z6753 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3780,(R (R Z7592 u28 28) u104 104),Z3780,Z3780⟩⟩,⟨⟨Z941,Z5287,Z941,Z941⟩,⟨(R Z1972 u104 104),Z6139,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6892,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4212,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,Z5435,Z1041,Z1041⟩,⟨(R u71 Z2022 71),(R Z6196 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3199 126),(R Z6949 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4562 u42 42) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5565 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2356 62),Z6428,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,(R Z7153 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4839 u42 42) u106 106),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5739 u117 117),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u116 Z2640 116),Z6620,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3619,Z7494,Z3619,Z3619⟩⟩,⟨⟨(R u80 (R (R Z807 u78 78) u79 79) 80),(R Z5167 u84 84),(R u80 (R (R Z807 u78 78) u79 79) 80),(R u80 (R (R Z807 u78 78) u79 79) 80)⟩,⟨Z1823,Z5994,Z1823,Z1823⟩,⟨(R u57 Z2938 57),Z6803,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3854,(R (R Z7696 u28 28) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4347,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z5467 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6246,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3232 u64 64),(R (R Z6996 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4584 u42 42) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1373,(R (R Z5615 u42 42) u106 106),Z1373,Z1373⟩,⟨(R Z2427 u43 43),(R Z6478 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3452,(R Z7217 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u107 Z529 107),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u1 Z1666 1),(R (R Z5772 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2700 116),(R Z6680 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3689,(R Z7525 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),Z5216,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z6036,Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R (R Z6834 u88 88) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3879,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4416 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),Z5502,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,Z6354,Z2259,Z2259⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7082,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4676,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1430,Z5655,Z1430,Z1430⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6522 u88 88),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3522,(R (R Z7283 u104 104) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u80 Z583 80),(R Z5101 u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1728,(R Z5824 u117 117),Z1728,Z1728⟩,⟨Z2745,Z6734,Z2745,Z2745⟩,⟨Z3753,(R Z7567 u88 88),Z3753,Z3753⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5260,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨(R u57 Z3031 57),(R Z6869 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4010 u42 42) u106 106)⟩⟩,⟨⟨⟨Z161,Z4486,Z161,Z161⟩,⟨Z1187,(R Z5534 u93 93),Z1187,Z1187⟩,⟨Z2310,Z6390,Z2310,Z2310⟩,⟨Z3333,(R Z7102 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z396 1),(R Z4766 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1555,(R Z5703 u117 117),Z1555,Z1555⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6568 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3575,(R Z7344 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u14 Z659 14),(R Z5130 u84 84),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1765,Z5923,Z1765,Z1765⟩,⟨Z2839,(R Z6760 u108 108),Z2839,Z2839⟩,⟨Z3786,(R Z7601 u108 108),Z3786,Z3786⟩⟩,⟨⟨Z961,Z5298,Z961,Z961⟩,⟨(R Z1976 u104 104),Z6148,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z3106 116),(R Z6896 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R (R Z4149 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,Z5442,Z1049,Z1049⟩,⟨Z2041,Z6208,Z2041,Z2041⟩,⟨(R u126 Z3203 126),Z6959,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4566 u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5582 u93 93) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6436 u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3422,(R (R Z7163 u104 104) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z4861 u42 42) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1606,(R Z5748 u117 117),Z1606,Z1606⟩,⟨(R u116 Z2645 116),(R Z6636 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3641,Z7503,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R Z5172 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6004,Z1831,Z1831⟩,⟨(R u57 Z2942 57),Z6811,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3861,(R (R Z7708 u88 88) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4368,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5472 u42 42) u106 106),Z1108,Z1108⟩,⟨(R u107 Z2228 107),(R Z6256 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3246,(R Z7018 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z310 7),Z4624,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1378,Z5627,Z1378,Z1378⟩,⟨(R u107 Z2433 107),(R (R Z6494 u28 28) u88 88),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3489,Z7232,Z3489,Z3489⟩⟩,⟨⟨Z548,(R Z5068 u84 84),Z548,Z548⟩,⟨(R u65 Z1689 65),(R (R Z5777 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6700 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3703,(R Z7530 u28 28),Z3703,Z3703⟩⟩,⟨⟨Z864,(R Z5224 u93 93),Z864,Z864⟩,⟨Z1898,Z6056,Z1898,Z1898⟩,⟨(R u121 Z2960 121),(R Z6842 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3883,(R (R Z7787 u104 104) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4430 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z6362 u28 28),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7086,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4704,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5664 u42 42) u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2507,(R Z6536 u28 28),Z2507,Z2507⟩,⟨Z3546,(R Z7310 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z599,(R (R Z5107 u84 84) u93 93),Z599,Z599⟩,⟨Z1739,Z5831,Z1739,Z1739⟩,⟨(R u62 Z2781 62),Z6739,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3758,(R (R Z7578 u28 28) u88 88),Z3758,Z3758⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5269 u42 42) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1949,Z6124,Z1949,Z1949⟩,⟨(R u121 Z3048 121),(R Z6878 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨Z166,Z4510,Z166,Z166⟩,⟨(R Z1204 u56 56),(R (R (R Z5543 u42 42) u93 93) u106 106),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2319,Z6404,Z2319,Z2319⟩,⟨Z3351,(R Z7114 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R Z4780 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1562,(R (R Z5711 u42 42) u106 106),Z1562,Z1562⟩,⟨(R u116 Z2589 116),Z6580,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3593,(R Z7355 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R Z5142 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),Z5960,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2850 u56 56),(R Z6769 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3803,(R Z7613 u104 104),Z3803,Z3803⟩⟩,⟨⟨(R Z968 u84 84),Z5305,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),Z6158,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6903,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4175 u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R (R (R Z5421 u42 42) u93 93) u106 106),Z982,Z982⟩,⟨(R u7 Z1995 7),Z6182,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6912 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4540 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1235,Z1235⟩,⟨Z2342,(R Z6412 u28 28),Z2342,Z2342⟩,⟨Z3359,(R (R Z7133 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R Z4820 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1574,Z5725,Z1574,Z1574⟩,⟨Z2611,Z6600,Z2611,Z2611⟩,⟨Z3610,(R Z7365 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),Z5978,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 Z2860 120),Z6794,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3822,(R Z7646 u28 28),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4329 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5456,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2055 u56 56),(R Z6218 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3208 126),(R Z6983 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z289,(R (R Z4572 u42 42) u106 106),Z289,Z289⟩,⟨(R Z1363 u28 28),(R (R Z5598 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z6456 u28 28),Z2401,Z2401⟩,⟨Z3430,(R Z7184 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z499,(R (R Z4867 u42 42) u106 106),Z499,Z499⟩,⟨(R u80 Z1638 80),(R (R Z5763 u42 42) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2658,(R Z6656 u104 104),Z2658,Z2658⟩,⟨Z3649,(R Z7515 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5188 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1854 116),(R Z6016 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2949 121),(R Z6819 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3868,(R Z7741 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4392 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1124 u88 88),Z5486,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u107 Z2235 107),Z6272,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3259,(R Z7043 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u71 Z318 71),Z4650,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R Z5639 u117 117),Z1389,Z1389⟩,⟨(R u107 Z2444 107),(R Z6508 u88 88),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3505,Z7262,Z3505,Z3505⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5089 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1700 65),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2726,(R Z6720 u88 88),Z2726,Z2726⟩,⟨Z3732,(R Z7542 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z5237 u42 42) u106 106),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1921 u117 117),(R Z6084 u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6856,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z3903 u84 84),(R Z7818 u104 104),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4450,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5520 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2297,Z6374,Z2297,Z2297⟩,⟨Z3321,(R Z7091 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R Z4753 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1470 u30 30),(R (R Z5671 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2541 121),(R Z6548 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z7326,Z3564,Z3564⟩⟩,⟨⟨Z625,(R (R (R Z5117 u42 42) u84 84) u106 106),Z625,Z625⟩,⟨Z1757,Z5845,Z1757,Z1757⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6744 u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3775,(R Z7589 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z935,(R (R Z5275 u42 42) u106 106),Z935,Z935⟩,⟨Z1960,Z6134,Z1960,Z1960⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4196,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5429 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z6190 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3195 126),(R Z6922 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4559 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5561 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,⟨Z3380,(R Z7147 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z436,Z4832,Z436,Z436⟩,⟨Z1588,Z5731,Z1588,Z1588⟩,⟨(R Z2634 u52 52),(R Z6612 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3615,Z7489,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5156 u42 42) u84 84) u106 106),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1819,(R Z5988 u88 88),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6799,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3833,(R (R Z7678 u104 104) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1080,Z5462,Z1080,Z1080⟩,⟨(R u57 Z2102 57),Z6238,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3229,(R Z6993 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z296,(R (R Z4581 u42 42) u106 106),Z296,Z296⟩,⟨Z1369,(R (R Z5611 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2417,Z6470,Z2417,Z2417⟩,⟨Z3446,(R Z7205 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5059 u84 84) u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1654 u88 88),(R (R Z5768 u42 42) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 Z2695 116),Z6672,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3668,(R Z7522 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z847 65),Z5211,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z6030,Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R (R Z6829 u28 28) u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3876,(R (R Z7749 u28 28) u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4404 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u88 88),Z5494,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6292,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7055,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4666,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,(R Z5649 u117 117),Z1393,Z1393⟩,⟨(R Z2475 u64 64),(R (R Z6516 u88 88) u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3517,(R Z7273 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z577 80),(R Z5097 u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1706,Z5818,Z1706,Z1706⟩,⟨Z2740,(R Z6726 u104 104),Z2740,Z2740⟩,⟨Z3738,Z7554,Z3738,Z3738⟩⟩,⟨⟨Z887,(R Z5254 u117 117),Z887,Z887⟩,⟨Z1925,Z6100,Z1925,Z1925⟩,⟨(R u57 Z3020 57),Z6860,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z3978 u84 84),(R Z7834 u104 104),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4468,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5530 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2304,(R Z6382 u104 104),Z2304,Z2304⟩,⟨Z3326,Z7099,Z3326,Z3326⟩⟩,⟨⟨Z387,(R Z4760 u84 84),Z387,Z387⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5689 u117 117),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R Z2556 u117 117),(R Z6558 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,Z7336,Z3570,Z3570⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5125 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1762 u106 106),(R Z5858 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2818 126),(R Z6754 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3782,(R (R Z7593 u28 28) u108 108),Z3782,Z3782⟩⟩,⟨⟨Z942,Z5290,Z942,Z942⟩,⟨(R Z1973 u104 104),Z6140,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6893,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4216 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,Z5437,Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z6198,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),Z6950,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4563 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u26 Z1296 26),(R (R Z5573 u93 93) u117 117),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6430 u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3386,(R Z7154 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R Z4849 u42 42) u106 106),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R (R Z1603 u79 79) u93 93),Z5741,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u116 Z2642 116),Z6628,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3620,Z7495,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R (R Z808 u78 78) u79 79) 80),(R (R Z5168 u84 84) u117 117),(R u80 (R (R Z808 u78 78) u79 79) 80),(R u80 (R (R Z808 u78 78) u79 79) 80)⟩,⟨Z1825,Z5996,Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z6806,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3858,(R (R Z7701 u88 88) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,Z4348,Z35,Z35⟩,⟨Z1089,(R (R Z5468 u42 42) u106 106),Z1089,Z1089⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6248,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3233 u64 64),(R (R Z6997 u28 28) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4586 u42 42) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1375,(R (R Z5616 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u107 Z2428 107),(R Z6480 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3454,(R Z7223 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u107 Z535 107),(R Z5065 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1668 1),(R (R Z5773 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6686 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3690,(R (R Z7526 u28 28) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),(R Z5218 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z6040,Z1894,Z1894⟩,⟨(R u121 Z2957 121),(R (R Z6835 u88 88) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3880,(R (R Z7765 u28 28) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4420 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5504 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2260,Z6356,Z2260,Z2260⟩,⟨(R u126 Z3302 126),Z7083,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4679 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1439,(R Z5659 u117 117),Z1439,Z1439⟩,⟨(R u80 Z2484 80),(R Z6524 u88 88),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3524,Z7307,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z5102 u84 84) u93 93),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1734 u42 42),Z5826,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2772,Z6735,Z2772,Z2772⟩,⟨Z3754,(R Z7568 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5262,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,⟨(R u57 Z3033 57),(R Z6870 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4012 u42 42) u106 106)⟩⟩,⟨⟨⟨Z162,Z4490,Z162,Z162⟩,⟨Z1193,(R Z5536 u93 93),Z1193,Z1193⟩,⟨Z2313,Z6392,Z2313,Z2313⟩,⟨Z3337,(R Z7103 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z4767 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1556,(R Z5704 u117 117),Z1556,Z1556⟩,⟨(R (R Z2584 u52 52) u58 58),Z6572,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3579,(R Z7347 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5136 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R Z1787 u43 43),Z5954,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2842,Z6765,Z2842,Z2842⟩,⟨Z3787,Z7605,Z3787,Z3787⟩⟩,⟨⟨(R Z964 u84 84),(R Z5299 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z6150 u104 104),Z1977,Z1977⟩,⟨(R u116 Z3115 116),(R Z6897 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R (R (R Z4150 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4252,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u93 93),Z5443,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2048,Z6210,Z2048,Z2048⟩,⟨(R u126 Z3204 126),(R Z6961 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z247,(R (R Z4567 u42 42) u106 106),Z247,Z247⟩,⟨Z1341,(R (R Z5583 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u126 Z2377 126),Z6438,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,(R Z7169 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4862 u42 42) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5749 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),(R Z6638 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3642,Z7505,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R Z5176 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u57 Z2944 57),Z6812,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3862,(R (R Z7713 u88 88) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4370 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,Z5481,Z1112,Z1112⟩,⟨(R u107 Z2230 107),Z6258,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3254,Z7037,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z314 7),Z4632,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1379,(R Z5628 u117 117),Z1379,Z1379⟩,⟨Z2435,(R (R Z6496 u28 28) u88 88),Z2435,Z2435⟩,⟨Z3498,(R Z7234 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z550,(R (R Z5069 u84 84) u117 117),Z550,Z550⟩,⟨(R u65 Z1692 65),(R (R Z5778 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6713,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3706,Z7532,Z3706,Z3706⟩⟩,⟨⟨(R u26 Z866 26),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1899,(R Z6060 u88 88),Z1899,Z1899⟩,⟨(R u121 Z2961 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3884,(R Z7798 u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4431 u42 42) u106 106),Z87,Z87⟩,⟨(R u7 Z1145 7),(R Z5513 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2265 u42 42) u43 43),(R Z6364 u28 28),(R (R Z2265 u42 42) u43 43),(R (R Z2265 u42 42) u43 43)⟩,⟨(R u126 Z3306 126),Z7087,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4707,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1445 u84 84),(R (R Z5665 u42 42) u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7314,Z3547,Z3547⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z5109 u84 84) u93 93),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1741,(R Z5833 u117 117),Z1741,Z1741⟩,⟨(R u62 Z2789 62),Z6740,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3759,(R Z7581 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z917,(R (R Z5270 u42 42) u106 106),Z917,Z917⟩,⟨Z1955,(R Z6126 u88 88),Z1955,Z1955⟩,⟨(R u121 Z3055 121),Z6884,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z182,(R (R Z4515 u42 42) u106 106),Z182,Z182⟩,⟨(R Z1205 u56 56),(R (R (R Z5544 u42 42) u93 93) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2320,(R Z6406 u88 88),Z2320,Z2320⟩,⟨Z3352,(R (R Z7124 u88 88) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),Z4802,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1564,(R (R Z5712 u42 42) u106 106),Z1564,Z1564⟩,⟨(R u116 Z2590 116),(R Z6584 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3594,(R Z7356 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5144 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),Z5962,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 Z2856 120),Z6770,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3805,(R Z7614 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z969,(R Z5308 u117 117),Z969,Z969⟩,⟨(R u7 Z1987 7),Z6170,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6905,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4166 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32677 ok32677)
