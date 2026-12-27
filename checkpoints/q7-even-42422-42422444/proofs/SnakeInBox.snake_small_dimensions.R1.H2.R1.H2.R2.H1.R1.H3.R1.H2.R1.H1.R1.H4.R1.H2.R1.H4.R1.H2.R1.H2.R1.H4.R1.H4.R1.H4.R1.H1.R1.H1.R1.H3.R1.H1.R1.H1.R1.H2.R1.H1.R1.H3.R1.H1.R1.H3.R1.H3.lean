import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s30335 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035913683047514123) (lf 90117) (lf 90117)) (node (lf 10805829789) (lf 7527082324569524437036) (lf 10805829789) (lf 10805829789)) (node (lf 106115691421881) (lf 116555346788436) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 7010555458514021908492) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 918834388870463542) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 8043600170231632674868) (lf 11879637129) (lf 11879637129)) (node (lf 56630687948871) (lf 1103500665089097736) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856929895) (lf 882806692369694746) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3422724115) (lf 1035944469373550603) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 900819986804178998) (lf 1450033) (lf 1450033)) (node (lf 43985633050636) (lf 134706147213392) (lf 43985633050636) (lf 43985633050636)) (node (lf 7986667575) (lf 1071953475720249392) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684649324680) (lf 7084324429206577840156) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642742935) (lf 8855464081656258527296) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775720983) (lf 7453277314084833198088) (lf 52232775720983) (lf 52232775720983)) (lf 3162395))) (node (node (node (lf 1335431) (lf 954857684640038923) (lf 1335431) (lf 1335431)) (node (lf 3422904355) (lf 7822284272944942678060) (lf 3422904355) (lf 3422904355)) (node (lf 3615931174303144902723) (lf 9150666041026793046100) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 9003074083391570215076) (lf 891789699013197836) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 900825487919087680) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 900818887292551220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 134700107169812) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407076245678) (lf 891800692518862880) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29139004465157) (lf 131950455947350) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686381) (lf 8412670160794827784246) (lf 16174686381) (lf 16174686381)) (node (lf 6375989323) (lf 630578721601978376) (lf 6375989323) (lf 6375989323)) (node (lf 2105589) (lf 111063023288394) (lf 2105589) (lf 2105589))) (node (node (lf 18143888236557) (lf 7527091322972686172188) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 8855392028460266979400) (lf 12953526453) (lf 12953526453)) (node (lf 1549304248486494280) (lf 8191237149027105013768) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 819754091852234759) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275589) (lf 8486421102795223040044) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 8855464095949909688410) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 8781442893991406600212) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 954873077803057163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 8412670159695316156468) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745161) (lf 1103478676869480486) (lf 57730333745161) (lf 57730333745161)) (node (lf 140753663525040) (lf 891802891542118436) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117110136348821) (lf 125353386131556) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 1026920777712959542) (lf 12148170915) (lf 12148170915)) (node (lf 101553901283135817486237712) (lf 5903651732698609958920) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248952513) (lf 972885278631592004) (lf 17248952513) (lf 17248952513))) (node (node (lf 846763051944411276) (lf 8486403079600620503068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103366039781530) (lf 9150611991234194735176) (lf 103366039781530) (lf 103366039781530)) (node (lf 50033282596890) (lf 999873891047030792) (lf 50033282596890) (lf 50033282596890)) (lf 3195211))) (node (node (node (lf 581639) (lf 1035926877187244043) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 8486484153190006341676) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 9150666050922397696102) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004680) (lf 891795196571336726) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2214731789) (lf 1117002667811340360) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 1026919678201331764) (lf 3154468903) (lf 3154468903)) (node (lf 120410416455883) (lf 1103512762401538096) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 8781442906086034505770) (lf 1859763) (lf 1859763))) (node (node (lf 12416458903) (lf 1117019160485757030) (lf 12416458903) (lf 12416458903)) (node (lf 9002839869819446395028) (lf 9150503900445091135552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 7453223270889304653832) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 1071975465952804952) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 1080949679992782876) (lf 14966595743) (lf 14966595743)) (node (lf 4362592303) (lf 112157300277324) (lf 4362592303) (lf 4362592303)) (node (lf 122610177917086) (lf 7453205258689818394636) (lf 122610177917086) (lf 122610177917086)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 85771235967004) (lf 286731) (lf 286731)) (node (lf 1319069) (lf 8855247897879028072492) (lf 1319069) (lf 1319069)) (node (lf 106115557171377) (lf 981901274113589332) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 8781442889593360089100) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 981884783653765174) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 8855256909476329340980) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 1103472078054785036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 7453376403172240179226) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 116557561544788) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 900819988146356278) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886822541) (lf 5682227753418909384712) (lf 130305886822541) (lf 130305886822541)) (node (lf 136356019617974) (lf 891820490707484740) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10404098780955983101962) (lf 8486276978811053899804) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 1116998268758081600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 891813890416492552) (lf 52232641372183) (lf 52232641372183)) (lf 3211553))) (node (node (node (lf 1597579) (lf 981879286095626284) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 7527172396562072010796) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1035953265466703958) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 8781559983183671934988) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 1026926274868150283) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452195) (lf 8855337974269622157364) (lf 11745452195) (lf 11745452195)) (node (lf 44535120453641) (lf 1103478675795738646) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 828755800930730020) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147925139) (lf 136348770959446) (lf 12147925139) (lf 12147925139)) (node (lf 16174817457) (lf 9150539923744552026166) (lf 16174817457) (lf 16174817457)) (node (lf 7449862223) (lf 666607517010395144) (lf 7449862223) (lf 7449862223)) (node (lf 2007229) (lf 130854232637544) (lf 2007229) (lf 2007229))) (node (node (lf 17594132414476) (lf 8486322014807327686684) (lf 17594132414476) (lf 17594132414476)) (node (lf 16711622837) (lf 1035937872303800392) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 7969885227341442498568) (lf 14564368585) (lf 14564368585)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 864790093830291508) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 954857684774584364) (lf 12148056227) (lf 12148056227)) (node (lf 55530505150469) (lf 9150621008329054142554) (lf 55530505150469) (lf 55530505150469)) (node (lf 9076870067985174806694) (lf 7010456384819777716246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 1026930672914726919) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 9150539922645040398388) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514207752328) (lf 1103512761730449446) (lf 110514207752328) (lf 110514207752328)) (node (lf 811091) (lf 855785095410728998) (lf 811091) (lf 811091))) (node (node (lf 47832447049751) (lf 1080989262411497483) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 9150620988537844842550) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 7305604282303086018568) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 999907975236288582) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 8486421093999130017820) (lf 2214846487) (lf 2214846487)) (node (lf 1548461) (lf 1080973869248757832) (lf 1548461) (lf 1548461)) (node (lf 122060489244874) (lf 7969660049559096819724) (lf 122060489244874) (lf 122060489244874)) (lf 3244369))) (node (node (node (lf 1630343) (lf 98965375500340) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 8486529189186280128556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 1103464381204840456) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320979018) (lf 7305631313796454940698) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 3288473609) (lf 981896878281670732) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 8855473082258443518004) (lf 7449468967) (lf 7449468967)) (node (lf 927853687049044106) (lf 16443179112) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 891806190077001770) (lf 2007269) (lf 2007269))) (node (node (lf 14564139159) (lf 131948912394251) (lf 14564139159) (lf 14564139159)) (node (lf 30239992635415) (lf 8486457142587358347328) (lf 30239992635415) (lf 30239992635415)) (node (lf 48384216547396) (lf 7305658325498614562824) (lf 48384216547396) (lf 48384216547396)) (lf 3162383)) (node (node (lf 12819095703) (lf 1026906484061798428) (lf 12819095703) (lf 12819095703)) (node (lf 12953575583) (lf 9150566957436944203852) (lf 12953575583) (lf 12953575583)) (node (lf 17248755873) (lf 7305649320498383061004) (lf 17248755873) (lf 17248755873)) (lf 774704907143184412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478555529244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 7822239236948668891180) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 1026937270387376212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57181383442500) (lf 101164465651724) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1155085) (lf 1035927976698888203) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 7822284277342989189172) (lf 96768164659336) (lf 96768164659336)) (node (lf 927851487757353094) (lf 1103490769752735756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 110620845065368920025317422) (lf 7453250305681208459296) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 1080980468130512980) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 918834385313693750) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1062962225558880396) (lf 6272523563778688778248) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121139304) (lf 999906881764573252) (lf 8121139304) (lf 8121139304))) (node (node (lf 10537361555) (lf 7084360458003596869660) (lf 10537361555) (lf 10537361555)) (node (lf 12416639157) (lf 8412634141893413404744) (lf 12416639157) (lf 12416639157)) (node (lf 4353827965996922093590) (lf 1071957875511640072) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 1035922481624170540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 8412616112101741101100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 126450951569494) (lf 14161633475) (lf 14161633475)) (node (lf 4353927054535982596166) (lf 7969687075554907602964) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 7527046286980976582794) (lf 105560230330379) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 8043699249423435006004) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852101) (lf 1103478676466827296) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129789599792) (lf 765702103586127908) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 10537312389) (lf 119853881704459) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 1080963973643943990) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 6272568599774962565128) (lf 14966972615) (lf 14966972615)) (node (lf 7919747166) (lf 104460584615998) (lf 7919747166) (lf 7919747166))) (node (node (lf 88521223397517) (lf 7379562406379015110684) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819341467) (lf 8412697192288196706376) (lf 12819341467) (lf 12819341467)) (node (lf 2040025) (lf 909801896888844296) (lf 2040025) (lf 2040025)) (lf 3277107))) (node (node (node (lf 13221601413) (lf 954862086109429812) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 954857686116761644) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289283) (lf 1035953265735155812) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642343) (lf 7305631311597431685142) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695883) (lf 1035937874518523976) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 98963160743988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 134701583564842) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 101166210678822) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 1117018061242564708) (lf 12282224791) (lf 12282224791)) (node (lf 29140480991253) (lf 7527172407557188288576) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 828750301493461000) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 999907975907491910) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 8412670146501176623132) (lf 4228112411) (lf 4228112411)) (node (lf 12953559197) (lf 8043735291414593568844) (lf 12953559197) (lf 12953559197)) (node (lf 999919527894007962) (lf 828747003226963980) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342687))) (node (node (node (lf 9740205138888510980100) (lf 1080962875944468532) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 9150620983040286703660) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 1103475376321282056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177957) (lf 7305649328194964455450) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 1080976068271767563) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 9150666023434607001652) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 134703328591940) (lf 1679437) (lf 1679437)) (node (lf 991351) (lf 93465468338218) (lf 991351) (lf 991351))) (node (node (lf 14563844233) (lf 136347495776267) (lf 14563844233) (lf 14563844233)) (node (lf 531458844581576726) (lf 1035933474257289280) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 119311307530437) (lf 8191102041038283653128) (lf 119311307530437) (lf 119311307530437)) (lf 3293455)) (node (node (lf 35736342749213) (lf 8855473069064303984668) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292319) (lf 9150611993433217990732) (lf 12819292319) (lf 12819292319)) (node (lf 17181687968) (lf 828755799320117260) (lf 17181687968) (lf 17181687968)) (lf 918820095219302428)))) (node (node (node (node (lf 1335429) (lf 900814488306286603) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 819749697295401004) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8855473099850629562452) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 7453340366678639755276) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000833945388945089052676) (lf 1080963975456096310) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8855301945472603127860) (lf 1400875) (lf 1400875)) (node (lf 1035941177349128326) (lf 1103473178103300116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957436235950) (lf 101165807829024) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1220629) (lf 125353654517846) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 918834386655871030) (lf 16174686383) (lf 16174686383)) (node (lf 5436465223) (lf 7305541231908302716936) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315284664) (lf 108863999836230) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 8486313007608072929308) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184567) (lf 8043735289215570313288) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 8781505937789120135176) (lf 66526426882133) (lf 66526426882133)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 1080958477897957420) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 9150485875051465343020) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412128323) (lf 136347495776342) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726941383) (lf 7969714097152671875092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 1116998270033264704) (lf 253963) (lf 253963)) (node (lf 26391299309580) (lf 8855355988668131672116) (lf 26391299309580) (lf 26391299309580)) (node (lf 57729259970569) (lf 1103489671851704356) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153054011731837104) (lf 8781442902787499622436) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295408773) (lf 1117012563415990362) (lf 14295408773) (lf 14295408773)) (node (lf 3691405331) (lf 981884781439172662) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418185) (lf 675614716265152520) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249018097) (lf 8191246189211708604484) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914654638221) (lf 7527172387765978988572) (lf 103914654638221) (lf 103914654638221)) (node (lf 12013887643) (lf 9150566955237920948296) (lf 12013887643) (lf 12013887643)) (node (lf 52232909840411) (lf 999873890375827464) (lf 52232909840411) (lf 52232909840411)) (lf 3227975))) (node (node (node (lf 1105927) (lf 981883684142137396) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 1026915279752052780) (lf 15369281669) (lf 15369281669)) (node (lf 125907840344261) (lf 1117018059967381604) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 972878684648833046) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433759) (lf 109960491778120) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 981883681927544884) (lf 3288719403) (lf 3288719403)) (node (lf 58829979607107) (lf 1103492971191943216) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 91266445082662) (lf 2023651) (lf 2023651))) (node (node (lf 10134659209) (lf 1080990363466727526) (lf 10134659209) (lf 10134659209)) (node (lf 3557064724) (lf 8412616123096857378880) (lf 3557064724) (lf 3557064724)) (node (lf 14295916691) (lf 720650714149552136) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 118754235842640) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 9150539909450900865052) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 8855392030659290234956) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 8781343810401557757964) (lf 6376054863) (lf 6376054863)) (lf 3342697))) (node (node (node (lf 13490004101) (lf 900819985864507399) (lf 13490004101) (lf 13490004101)) (node (lf 11879637157) (lf 7379517383576880857140) (lf 11879637157) (lf 11879637157)) (node (lf 47833655337027) (lf 1103489669972656136) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676909) (lf 7305676349792728727578) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 981901276328181844) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 8855301946572114755638) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 134703731048522) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 7305793455477668479024) (lf 974951) (lf 974951))) (node (node (lf 14564139169) (lf 1117024657037197323) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091735) (lf 981890278997311552) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 7305676339897124077576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227927)) (node (node (lf 1297071879269629980) (lf 9150666010240467468316) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4362584112) (lf 9150666036628746534988) (lf 4362584112) (lf 4362584112)) (node (lf 7181475939) (lf 7453250294686092181516) (lf 7181475939) (lf 7181475939)) (lf 85771235803164))))) (node (node (node (node (node (lf 155653) (lf 1035913685531148316) (lf 155653) (lf 155653)) (node (lf 1319071) (lf 7822230229749414133804) (lf 1319071) (lf 1319071)) (node (lf 106115691421873) (lf 1080980466318360660) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789603) (lf 7305703363693911605260) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 954863182198259719) (lf 221195) (lf 221195)) (node (lf 12416508041) (lf 8412535051706494795828) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 1103503963624030216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211051) (lf 101165405372442) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570207763) (lf 1035944471856726100) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 8043681236124437119030) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871749) (lf 134704670769240) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 891817192172601406) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878685320429704) (lf 7527046286976412385308) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135802505322647) (lf 9150611986836148224064) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 8781442887394336833544) (lf 48934106488855) (lf 48934106488855)) (lf 3195163))) (node (node (node (lf 1597575) (lf 954857688331354156) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 864785692227010604) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 119853881704534) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 909804095912099852) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95118293049477) (lf 918839886428602432) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783047434250) (lf 8412616116499787612212) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 40136939708425) (lf 1103503964429336596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 891800694129475616) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509573) (lf 131950724382806) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607917) (lf 8486457137089800208438) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731147) (lf 8781280757807751200776) (lf 7449731147) (lf 7449731147)) (node (lf 2105581) (lf 12348883024) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 7822239228152575868956) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 9150539933640156676168) (lf 12953526453) (lf 12953526453)) (node (lf 14564368585) (lf 882780300735184904) (lf 14564368585) (lf 14564368585)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 819754097288069172) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 918828889097732140) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 9150612001129799385178) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 891794095449096212) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187979) (lf 954873081494143048) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 8486457135990288580660) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 1103490771497566246) (lf 119310502125765) (lf 119310502125765)) (node (lf 974947) (lf 891802893152731172) (lf 974947) (lf 974947))) (node (node (lf 117110136283269) (lf 125351439925259) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 8855464076158700388406) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226540220432) (lf 6125012661583527231496) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2105537) (lf 1071964470836527172) (lf 2105537) (lf 2105537))) (node (node (lf 846764701413179532) (lf 8855337961075482624028) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 104465551409306) (lf 1035937872572366920) (lf 104465551409306) (lf 104465551409306)) (node (lf 423388398255423514) (lf 6124985642184786214924) (lf 423388398255423514) (lf 423388398255423514)) (lf 3244363))) (node (node (node (lf 1122439) (lf 1035926879670681652) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 981879283881033772) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377247941) (lf 1117024657037197418) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860044872) (lf 82470352060438) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3288473613) (lf 1117002668079775816) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8855464075059188760628) (lf 4228243499) (lf 4228243499)) (node (lf 120410282221763) (lf 134703329247300) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 1071957877793341482) (lf 1728691) (lf 1728691))) (node (node (lf 14563942551) (lf 1117019159478976523) (lf 14563942551) (lf 14563942551)) (node (lf 9002857884217955877012) (lf 954868679890862144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369429) (lf 8191093033839028895752) (lf 48933972369429) (lf 48933972369429)) (lf 3195149)) (node (node (lf 10671579287) (lf 1116978477548617756) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 1080976068271849548) (lf 4362592287) (lf 4362592287)) (node (lf 17248805081) (lf 7969714092754625363980) (lf 17248805081) (lf 17248805081)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 1080949681536499740) (lf 548875) (lf 548875)) (node (lf 106113677893777) (lf 9150395803058917769260) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197695665) (lf 8855419056655101018196) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139264549) (lf 882806691430170636) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1269899) (lf 1026920777309929479) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 9150404814656219037748) (lf 12416589961) (lf 12416589961)) (node (lf 113812943986883) (lf 1103475376589717516) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449960495) (lf 891797393983979546) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 1080980466318344199) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 8855337975369133785142) (lf 62125695672337) (lf 62125695672337)) (node (lf 129756131049668) (lf 5903588682303826657288) (lf 129756131049668) (lf 129756131049668)) (node (lf 2039929) (lf 909834889216999492) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 774704904928591900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 9150666030031676768320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907479) (lf 909828288926007304) (lf 65427317907479) (lf 65427317907479)) (lf 3244321))) (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 7822320301741961707564) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 125351439925334) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 76972793921548) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6346382602072256233604) (lf 1026926277485690944) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 9150485879449511854132) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57730333745223) (lf 134700241387542) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454063665) (lf 7010528450110397169700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408787) (lf 1026940571136852058) (lf 14295408787) (lf 14295408787)) (node (lf 16174686353) (lf 981884780365398070) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 8191020976244990836744) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 7305793463174249873470) (lf 1941693) (lf 1941693))) (node (node (lf 15944663597068) (lf 819740901202378780) (lf 15944663597068) (lf 15944663597068)) (node (lf 1581241) (lf 109958277021768) (lf 1581241) (lf 1581241)) (node (lf 16711885013) (lf 8191246156226359771144) (lf 16711885013) (lf 16711885013)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 900818890580885556) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 8043735273822407524396) (lf 15369281699) (lf 15369281699)) (node (lf 112713432342723) (lf 1080983764853407834) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243941) (lf 7305604289999667413014) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 1026930675263766600) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 981883680853770292) (lf 103915460010125) (lf 103915460010125)) (node (lf 972888033719779464) (lf 1103478677137915946) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811059) (lf 891813892429758502) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 1080989264223535204) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466531) (lf 1080963973644107830) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 7453178234893030866952) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 108858631127110) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 918820093004709916) (lf 4228128799) (lf 4228128799)) (node (lf 1548445) (lf 1117002666804592712) (lf 1548445) (lf 1548445)) (node (lf 122060489244826) (lf 8781316788803793485836) (lf 122060489244826) (lf 122060489244826)) (lf 3342673))) (node (node (node (lf 1122313) (lf 1080962874132037639) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 1026915280154820652) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167502018) (lf 1103469878763061256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 60480320978986) (lf 7453205266386399789082) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 5435957257) (lf 1026932871938015243) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 9150620987438333214772) (lf 7449600047) (lf 7449600047)) (node (lf 981897982156300426) (lf 134706147819630) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 891806191687614506) (lf 2007253) (lf 2007253))) (node (node (lf 10805747849) (lf 131950724382826) (lf 10805747849) (lf 10805747849)) (node (lf 34638307581975) (lf 8855392024062220468288) (lf 34638307581975) (lf 34638307581975)) (node (lf 48384216547348) (lf 7453232278088559411208) (lf 48384216547348) (lf 48384216547348)) (lf 3211535)) (node (node (lf 14966579351) (lf 8855464061865049227292) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 8486529206778466173004) (lf 106115691372719) (lf 106115691372719)) (node (lf 17181688024) (lf 7453223273088327909388) (lf 17181688024) (lf 17181688024)) (lf 810733704162213916)))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 1106053) (lf 1106053)) (node (lf 1319057) (lf 819749695953223724) (lf 1319057) (lf 1319057)) (node (lf 9445602264933595480224) (lf 8855464092651374805076) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57181383442468) (lf 999900281742016524) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 42333143932933) (lf 1035927979182309430) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166211170440) (lf 864790090273521716) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486430125394151096454) (lf 134699570298892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058063) (lf 855785095008075808) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 8043699250522946633782) (lf 11879702701) (lf 11879702701)) (node (lf 129756131000460) (lf 6493884492663606050824) (lf 129756131000460) (lf 129756131000460)) (node (lf 8121139288) (lf 107764488405060) (lf 8121139288) (lf 8121139288))) (node (node (lf 120407060603027) (lf 7527082315773431414812) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 8486421118188385828936) (lf 12416639157) (lf 12416639157)) (node (lf 4353854987594686316566) (lf 7231979435594699227144) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3227941))) (node (node (node (lf 872488965) (lf 94565113888779) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8486403088396713525292) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1080990361923141718) (lf 15235375299) (lf 15235375299)) (node (lf 4353927053985891008550) (lf 8781343814799604269076) (lf 4353927053985891008550) (lf 4353927053985891008550))) (node (node (lf 7527046286980775231620) (lf 105562445267008) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 8412634130898297126964) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 134700912672800) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129386946608) (lf 7010555471708161441828) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 12147990677) (lf 119856096428122) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 1116992771199778870) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 7231799291609604079624) (lf 16040714439) (lf 16040714439)) (node (lf 7919747134) (lf 8781623061066245931070) (lf 7919747134) (lf 7919747134))) (node (node (lf 86322065875085) (lf 7822284264148849655836) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684976283) (lf 8486484168583169130568) (lf 12684976283) (lf 12684976283)) (node (lf 16711885001) (lf 8191264170624869285896) (lf 16711885001) (lf 16711885001)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 954862086377865268) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 8855392013067104190508) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311491) (lf 8855473108646722584676) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 7453205264187376533526) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302663) (lf 1035937874786959432) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486540) (lf 1080962874132316212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 58829174317131) (lf 134701583761450) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007267) (lf 1071957877524906022) (lf 2007267) (lf 2007267))) (node (node (lf 100615985488019) (lf 126452897759334) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557179428) (lf 7822320312737077985344) (lf 3557179428) (lf 3557179428)) (node (lf 6107586627) (lf 7305631303900850290696) (lf 6107586627) (lf 6107586627)) (node (lf 3350935) (lf 8781650087062056714310) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 8486457122796149047324) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 8412670172889455689804) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 7305604284502109274124) (lf 1826911) (lf 1826911)) (lf 3178857))) (node (node (node (lf 1188989884648439812) (lf 1116991671687872519) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15503646887) (lf 1080958476085968940) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 1103478674856214536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177933) (lf 7453223280784909303834) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 1080976070084001868) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 7379562420672666271798) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921925) (lf 134703462613062) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 972878686393663536) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139157) (lf 136348770959466) (lf 14564139157) (lf 14564139157)) (node (lf 531454995955236886) (lf 1080969471202082880) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 119311307415701) (lf 747672311913824264) (lf 119311307415701) (lf 119311307415701)) (lf 3326223)) (node (node (lf 35736342732817) (lf 9150620974244193681436) (lf 35736342732817) (lf 35736342732817)) (node (lf 864796144030826654) (lf 8855473095452583051340) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17181638816) (lf 7010528436916257636364) (lf 17181638816) (lf 17181638816)) (lf 954848891969896476)))) (node (node (node (node (lf 1597573) (lf 900814492802809900) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 8855256905078282829868) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 9150621005030519259220) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 7453367388276404027404) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 81000834017446539126980612) (lf 1116992772206690358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 9150449850652492824628) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646665) (lf 1103478675661520916) (lf 1646665) (lf 1646665)) (node (lf 1080995317645164718) (lf 972878685319921696) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004465171) (lf 126450683002891) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 9150503894947532996662) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376005711) (lf 7453115184498247565320) (lf 6376005711) (lf 6376005711)) (node (lf 9445854497302812229816) (lf 108864000032838) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043492070650799079562) (lf 810733701947621404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515703) (lf 8412670170690432434248) (lf 1515703) (lf 1515703)) (node (lf 66526426882121) (lf 7305793433487435923464) (lf 66526426882121) (lf 66526426882121)) (lf 3260711))) (node (node (node (lf 1409392645) (lf 1116987273641295879) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338053) (lf 7822338316140471222316) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530505150531) (lf 1117024657037197398) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 8781370836397368541204) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385035) (lf 918844284475113544) (lf 385035) (lf 385035)) (node (lf 24741830492172) (lf 9150503893848021368884) (lf 24741830492172) (lf 24741830492172)) (node (lf 57730333810761) (lf 1103490771363348516) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507124990128) (lf 909828290805055524) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295670933) (lf 1117012563684425818) (lf 14295670933) (lf 14295670933)) (node (lf 11289650596080848748562) (lf 8855419040162426601526) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 44535388905489) (lf 7969669054559328321544) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105593) (lf 891820485338775620) (lf 2105593) (lf 2105593))) (node (node (lf 720662262378037388) (lf 7822320292945868685340) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466222563498) (lf 8486529204579442917448) (lf 104466222563498) (lf 104466222563498)) (node (lf 51683154083914) (lf 74773770665992) (lf 51683154083914) (lf 51683154083914)) (lf 3260743))) (node (node (node (lf 73735) (lf 1026919680147488820) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 94565114232876) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 9150666049822886068324) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738633) (lf 101165136936982) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 1080973870792310856) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 8855419039062914973748) (lf 3288719399) (lf 3288719399)) (node (lf 99739700883462732043010058) (lf 134701986218032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 7010555475006696325162) (lf 2023635) (lf 2023635))) (node (node (lf 12416376981) (lf 1080990361923141643) (lf 12416376981) (lf 12416376981)) (node (lf 99517816152213) (lf 8486403099391829803072) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 6272631650169745866760) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 122052770775120) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 1026906483659030556) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211759) (lf 9150539935839179931724) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913148743045081579550) (lf 6272613637970259607564) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3285391))) (node (node (node (lf 1187977) (lf 900819990092513334) (lf 1187977) (lf 1187977)) (node (lf 12416508069) (lf 7527091336166825705524) (lf 12416508069) (lf 12416508069)) (node (lf 47834058006599) (lf 1103490769484300296) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906480301) (lf 7453250302382673575962) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 1026937272333533268) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 9150449851752004452406) (lf 12819226791) (lf 12819226791)) (node (lf 43985633099844) (lf 134703731245130) (lf 43985633099844) (lf 43985633099844)) (node (lf 974935) (lf 891809488611885104) (lf 974935) (lf 974935))) (node (node (lf 14564139145) (lf 1117024658312331376) (lf 14564139145) (lf 14564139145)) (node (lf 101717107859607) (lf 8855419045659984740416) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 7453250292487068925960) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277079)) (node (node (lf 1297071879269629968) (lf 6715425585324827770924) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4362584096) (lf 981901273039814740) (lf 4362584096) (lf 4362584096)) (node (lf 6778806307) (lf 765688907835981836) (lf 6778806307) (lf 6778806307)) (lf 981870490002604060))))) (node (node (node (node (node (lf 286725) (lf 85770967531548) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 8412526040109193527340) (lf 10805813393) (lf 10805813393)) (node (lf 106115691323553) (lf 1117009263874195540) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 7453277316283856453644) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 954863182198259723) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 8486322028001467220020) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 134699302060040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 8191210137324945391642) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 116557293109332) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 8412616117599299239990) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713566560397) (lf 134706147213416) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 972881985465417790) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878685320413320) (lf 7822194192156302082076) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 7010591510958326464662) (lf 8855473088855513284672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641470487) (lf 855785093397463048) (lf 52232641470487) (lf 52232641470487)) (lf 3277083))) (node (node (node (lf 1204363) (lf 94567328825388) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 8043645201829859950636) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1080983764853276758) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8191264172823892541452) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 954868683447631936) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745468587) (lf 8486403092794760036404) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 134700107366420) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856913489) (lf 87967910199328) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 136347495612423) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 954863183674900534) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989319) (lf 5534689829625983565832) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 1071975470918910040) (lf 2105533) (lf 2105533))) (node (node (lf 18143888187405) (lf 819740899860201500) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515701) (lf 981894675970048072) (lf 1515701) (lf 1515701)) (node (lf 16711885013) (lf 7453376393276635529224) (lf 16711885013) (lf 16711885013)) (lf 3244331))) (node (node (node (lf 9463472261) (lf 819754091852234763) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 8855355984270085161004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 1035947768177016922) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 891794097059708948) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 109960223178824) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 954862084163272756) (lf 103915460059277) (lf 103915460059277)) (node (lf 118760746303684) (lf 134701315129382) (lf 118760746303684) (lf 118760746303684)) (node (lf 974931) (lf 90166933454884) (lf 974931) (lf 974931))) (node (node (lf 7822230220957683957892) (lf 125353654567012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499315) (lf 9150611981338590085174) (lf 1499315) (lf 1499315)) (node (lf 12396716465226540187664) (lf 6272586614173472079880) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3187075) (lf 909835983359918150) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 1302559) (lf 1302559)) (node (lf 1581245) (lf 8855473093253559795784) (lf 1581245) (lf 1581245)) (node (lf 122610245066955) (lf 6272559594774731063308) (lf 122610245066955) (lf 122610245066955)) (lf 3260747))) (node (node (node (lf 1237127) (lf 98965107064884) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 8855419034664868462636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 1103458883646619656) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 6272613645666841002010) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 954875280517398604) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 9150611980239078457396) (lf 7449468971) (lf 7449468971)) (node (lf 120410416439491) (lf 134703463465030) (lf 120410416439491) (lf 120410416439491)) (node (lf 1108019663920054450) (lf 7453367404769078444074) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416376969) (lf 1117019160754192486) (lf 12416376969) (lf 12416376969)) (node (lf 9002857885867424645268) (lf 8043735284817523802176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 6272640657369000624136) (lf 46734814781461) (lf 46734814781461)) (lf 3244301)) (node (node (lf 12819095707) (lf 9150566931048665137180) (lf 12819095707) (lf 12819095707)) (node (lf 12953575607) (lf 1117004865827684428) (lf 12953575607) (lf 12953575607)) (node (lf 14967054497) (lf 6272631652368769122316) (lf 14967054497) (lf 14967054497)) (lf 94567328481287)))) (node (node (node (node (lf 286739) (lf 1080949681804935196) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 7084369473998944649260) (lf 10805813393) (lf 10805813393)) (node (lf 141300197630113) (lf 9150566961834990714964) (lf 141300197630113) (lf 141300197630113)) (node (lf 55531981545509) (lf 891813890684928012) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1400971) (lf 1026920777309929483) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 7379562419573154644020) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127007083520195) (lf 1103478675124649996) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449927759) (lf 891797395594592282) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 1080980467862077524) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 9150485880549023481910) (lf 62126769446929) (lf 62126769446929)) (node (lf 112713499443340) (lf 6051162634893771505672) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528440295513) (lf 107764488208452) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10404368998033136959498) (lf 9150359765465805717532) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651826838) (lf 7822338331533634011208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 101164197216264) (lf 65426780905495) (lf 65426780905495)) (lf 3277089))) (node (node (node (lf 1597587) (lf 1026915282369413164) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 900814489246040108) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 1080989262411497558) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 6272586620770541846548) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7526974222789667537028) (lf 1035933474257109003) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 7822338320538517733428) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 134700241584150) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129789796432) (lf 7305676355290286866468) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 117108525670547) (lf 1035947767908483083) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607889) (lf 1026920777310191670) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972619) (lf 666607518621007880) (lf 14966972619) (lf 14966972619)) (node (lf 140753864851644) (lf 7453376422963449479230) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 17594132365324) (lf 8855256896282189807644) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711688377) (lf 1080973869248593992) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 891787499989942280) (lf 16711885001) (lf 16711885001)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 900818890849321012) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 8412670155297269645356) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853827) (lf 1117012562409242714) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 7453178242589612261398) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 1026930672914726923) (lf 1302667) (lf 1302667)) (node (lf 6936768500368374268044) (lf 1026919677798563892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118760746303624) (lf 1103489672254357546) (lf 118760746303624) (lf 118760746303624)) (node (lf 679987) (lf 909828290939273254) (lf 679987) (lf 679987))) (node (node (lf 10256777031044682629126) (lf 1117018060974129252) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466515) (lf 1116992771199942710) (lf 1466515) (lf 1466515)) (node (lf 5704933443) (lf 693629114774667272) (lf 5704933443) (lf 5704933443)) (node (lf 3293443) (lf 8191327255104513048646) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 9150503880653881835548) (lf 6375612447) (lf 6375612447)) (node (lf 12953559221) (lf 9150666034429723279432) (lf 12953559221) (lf 12953559221)) (node (lf 122060489179290) (lf 6125012663782550487052) (lf 122060489179290) (lf 122060489179290)) (lf 3277145))) (node (node (node (lf 1188959098322862084) (lf 1080962875676033076) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 8855464070661142249516) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 1103472077786349576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320782378) (lf 7969714100451206758426) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 3288604689) (lf 112157300195339) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1080962874132480052) (lf 11879702699) (lf 11879702699)) (node (lf 981896882577490058) (lf 1103490773510832196) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 909820588586516522) (lf 2007221) (lf 2007221))) (node (node (lf 12416458901) (lf 136347495776263) (lf 12416458901) (lf 12416458901)) (node (lf 279253416822489110) (lf 9150539929242110165056) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 46734747664404) (lf 747672310303211528) (lf 46734747664404) (lf 46734747664404)) (lf 3244303)) (node (node (lf 14966841503) (lf 9150611967044938924060) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 1026932872340865100) (lf 106115691372703) (lf 106115691372703)) (node (lf 14899937440) (lf 738667311682322444) (lf 14899937440) (lf 14899937440)) (lf 819740903148535836)))) (node (node (node (node (lf 1138821) (lf 810742500255236140) (lf 1138821) (lf 1138821)) (node (lf 1581217) (lf 8043600165833586163756) (lf 1581217) (lf 1581217)) (node (lf 9445602263833815416992) (lf 9150611997831264501844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 55531914428452) (lf 101164465848332) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 42334217805837) (lf 100064887128118) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275464) (lf 8412580087702768582708) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035937878814244998) (lf 134699570495500) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192058031) (lf 891813892027105312) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 8412634131997808754742) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 828739306377019400) (lf 1695823) (lf 1695823)) (node (lf 8121024600) (lf 1071964475802632260) (lf 8121024600) (lf 8121024600))) (node (node (lf 14698127515) (lf 7822230220953321111580) (lf 14698127515) (lf 14698127515)) (node (lf 12953526455) (lf 9150503904843137646664) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 7305766411889671651336) (lf 1777753) (lf 1777753)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 94567328989228) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338083) (lf 900814490588217388) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 1117019159478976598) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 6272613642368306118676) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139275) (lf 1080969473014235200) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 8486421107193269551156) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 1103475378200330276) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192107185) (lf 7305703376888051138596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295474325) (lf 1080983766665396314) (lf 14295474325) (lf 14295474325)) (node (lf 3557187619) (lf 8412697182392592056374) (lf 3557187619) (lf 3557187619)) (node (lf 16040845519) (lf 7305586267904576503816) (lf 16040845519) (lf 16040845519)) (node (lf 7919616062) (lf 891820483728162884) (lf 7919616062) (lf 7919616062))) (node (node (lf 103914386186381) (lf 8412580074508629049372) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819259547) (lf 981894677043822664) (lf 12819259547) (lf 12819259547)) (node (lf 1794139) (lf 909801898499457032) (lf 1794139) (lf 1794139)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 98965106901044) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 9150539918246993887276) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182403) (lf 9150621013826612281444) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 720658409120333846) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433735) (lf 109960223342664) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 1116991671688151092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 58829040083011) (lf 134702523875376) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007251) (lf 891803991053746214) (lf 2007251) (lf 2007251))) (node (node (lf 819742003734659206) (lf 126450951569419) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557179412) (lf 900825484362317888) (lf 3557179412) (lf 3557179412)) (node (lf 14698586323) (lf 720650712538939400) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 1071965570348154950) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 954848890023739420) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 8486457149184428113996) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 7453178237092054122508) (lf 6376087639) (lf 6376087639)) (lf 3211625))) (node (node (node (lf 1188989885118226438) (lf 1116991672695062580) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 127005875298467) (lf 1116987273641803820) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 134702523547656) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177901) (lf 7305658335394219212826) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 1117004867103031372) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 7822284278442500816950) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921869) (lf 134703462809670) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 1071957878195994672) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458889) (lf 1117024657037197319) (lf 12416458889) (lf 12416458889)) (node (lf 531458844581478422) (lf 1116998268757917760) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 1098997070630109380) (lf 8781397851398063046664) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162391)) (node (node (lf 10625612834976808796176) (lf 1080949679992946716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 9150621000632472748108) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7231889365801174908940) (lf 1859683) (lf 1859683)) (lf 954848892238331932)))) (node (node (node (node (lf 1138823) (lf 918828891043889196) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1080980466318524500) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 7453376395475658784780) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95118293082253) (lf 1116992772475125814) (lf 95118293082253) (lf 95118293082253)) (node (lf 58826892337187) (lf 7527172400960118521908) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120453701) (lf 1103486372243030036) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957436039342) (lf 101165808025632) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46731190509587) (lf 9060565078) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953460909) (lf 954863182332723254) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 630578719991365640) (lf 7449747535) (lf 7449747535)) (node (lf 1121531563521802424) (lf 1071965575314260038) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1286173) (lf 9150395794262824747036) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 8486457146985404858440) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 7453367386077380771848) (lf 66526426865737) (lf 66526426865737)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 1116987274648551468) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 918828887755554860) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 8486529214475047567450) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 6494019607249497178132) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647179) (lf 954873077803057159) (lf 647179) (lf 647179)) (node (lf 26391299260428) (lf 954862082821095476) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933703852041) (lf 134701180911652) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153054011731837104) (lf 101166076461092) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339626117) (lf 1035953265466703883) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 9150566945342316298294) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 8191029983444245594120) (lf 62127843418129) (lf 62127843418129)) (node (lf 17249018049) (lf 972885277557784644) (lf 17249018049) (lf 17249018049))) (node (node (lf 846764701413228692) (lf 900805693153017884) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 104466222563482) (lf 1026930673317609544) (lf 104466222563482) (lf 104466222563482)) (node (lf 51683154083866) (lf 8191327221019652587528) (lf 51683154083866) (lf 51683154083866)) (lf 3293511))) (node (node (node (lf 188423) (lf 1026919677798285323) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 1080958476085805100) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 1080990361923174502) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 8191210135125922136086) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695919) (lf 1080973871060746312) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 9150566944242804670516) (lf 4228259887) (lf 4228259887)) (node (lf 99740291233317385788735498) (lf 1103500667773452336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 7305703380186586021930) (lf 2023603) (lf 2023603))) (node (node (lf 14563860629) (lf 1080990363735162982) (lf 14563860629) (lf 14563860629)) (node (lf 9002857885867424759972) (lf 8855337980866691924032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 130849266532432) (lf 3293449) (lf 3293449))) (node (node (lf 10805829783) (lf 1035913683047989276) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211743) (lf 981896874993303628) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070927) (lf 828750301761896460) (lf 14967070927) (lf 14967070927)) (lf 3342703))) (node (node (node (lf 1646729) (lf 900819985864507403) (lf 1646729) (lf 1646729)) (node (lf 11208532105) (lf 7822239241346715402292) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 1103492968507588616) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080994217999302828) (lf 765696604417376282) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1543675923) (lf 1026937269984591883) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 7527172402059630149686) (lf 16040452263) (lf 16040452263)) (node (lf 43985633099788) (lf 134704670638160) (lf 43985633099788) (lf 43985633099788)) (node (lf 974903) (lf 8781541988576371720240) (lf 974903) (lf 974903))) (node (node (lf 828750302433935496) (lf 6641602571436743295004) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642841255) (lf 9150566950839874437184) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070629994644) (lf 8191120055436793167880) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3293463)) (node (node (lf 1297071879269613584) (lf 7084360466799689891884) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 35738289045536) (lf 1026937269984608340) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181492323) (lf 8191120057635816423436) (lf 7181492323) (lf 7181492323)) (lf 1026906486007955484))))) (node (node (node (node (node (lf 548869) (lf 85769020735499) (lf 548869) (lf 548869)) (node (lf 12953329821) (lf 810742498040643628) (lf 12953329821) (lf 12953329821)) (node (lf 141300197744817) (lf 8486484175180238897236) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 792710507210866700) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 954863185889493046) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 819754095341912116) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768226848774) (lf 1103512759717183496) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449960551) (lf 7305793443383040573466) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 116555346771979) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 8486403093894271664182) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871693) (lf 5534653800828964536328) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781943) (lf 104465953521726) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 8412490002516081475612) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 9150620994035402981440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 882806691161735176) (lf 47834326425623) (lf 47834326425623)) (lf 3178785))) (node (node (node (lf 1335435) (lf 981879282806915083) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 9150449846254446313516) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1117012562409111638) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 909804097522712588) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 981890281211904064) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234467) (lf 900818888634728500) (lf 11611234467) (lf 11611234467)) (node (lf 57729796874311) (lf 1103512760522489876) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856913457) (lf 828753601907441700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537312403) (lf 136348502523990) (lf 10537312403) (lf 10537312403)) (node (lf 12953460881) (lf 8855392018564662329398) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 7305577260705321746440) (lf 7449731143) (lf 7449731143)) (node (lf 2007277) (lf 122058139566174) (lf 2007277) (lf 2007277))) (node (node (lf 17594132414484) (lf 8412535038512355262492) (lf 17594132414484) (lf 17594132414484)) (node (lf 16711622837) (lf 1026930672914841672) (lf 16711622837) (lf 16711622837)) (node (lf 1777877) (lf 891787498379329544) (lf 1777877) (lf 1777877)) (lf 3260715))) (node (node (node (lf 10000343173) (lf 819754097556504628) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 9150503889449974857772) (lf 11611185315) (lf 11611185315)) (node (lf 46734412128261) (lf 8855473103149164445786) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365720617126) (lf 81370840432660) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 981894679258415176) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 8855392017465150701620) (lf 97318390243469) (lf 97318390243469)) (node (lf 972888033719779464) (lf 134701315325990) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974899) (lf 8781442903887011250214) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1080989263955099748) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 8855473083357955145782) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 7231817306008113594376) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 972886377069412422) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 8412634117704157593628) (lf 2214846491) (lf 2214846491)) (node (lf 1548469) (lf 9150620998433449492552) (lf 1548469) (lf 1548469)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (lf 3178833))) (node (node (node (lf 1368199) (lf 98963160465419) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 9150566939844758159404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311429) (lf 1103463281693196296) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830516477995) (lf 828750302701420570) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 112159514869836) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1035926877456089140) (lf 4228243495) (lf 4228243495)) (node (lf 8043708269824413548682) (lf 16443179088) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 7453376411968333201450) (lf 2040053) (lf 2040053))) (node (node (lf 14563860617) (lf 131950455947370) (lf 14563860617) (lf 14563860617)) (node (lf 1499191) (lf 8412670166292385923136) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 7231871349203642138632) (lf 48933972254741) (lf 48933972254741)) (lf 3293453)) (node (node (lf 14966579355) (lf 8486529180390187106332) (lf 14966579355) (lf 14966579355)) (node (lf 12953575599) (lf 981896876067078220) (lf 12953575599) (lf 12953575599)) (node (lf 17248805025) (lf 7010501415318493364236) (lf 17248805025) (lf 17248805025)) (lf 131950455947275)))) (node (node (node (node (lf 548899) (lf 1116978477548142599) (lf 548899) (lf 548899)) (node (lf 12953329821) (lf 7379517379178834346028) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545776) (lf 8486529211176512684116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139018789) (lf 909828289194442764) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 1026920779927552054) (lf 1663115) (lf 1663115)) (node (lf 101166882275492) (lf 7527136372163099492404) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007486189767) (lf 1103489670241091596) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 84669375315994) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 1080980466318344203) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 7822338321638029361206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 129756131049612) (lf 6124949611188743929864) (lf 129756131049612) (lf 129756131049612)) (node (lf 66528373178456) (lf 972885284000301124) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10671595675) (lf 6715425576528734748700) (lf 10671595675) (lf 10671595675)) (node (lf 9076653868811560468630) (lf 918844280918343752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 4353854988144777773126) (lf 101164197412872) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3326241))) (node (node (node (lf 1597603) (lf 1035922479140667399) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 8043681230626878980140) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 1117018059967332438) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 1035933476740448320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 918833285802065972) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 134700510019610) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129789796400) (lf 7453250307880231714852) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 117110136283283) (lf 1035947770391609434) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 1035927976699150390) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714443) (lf 5682272789415183171592) (lf 16040714443) (lf 16040714443)) (node (lf 7449862207) (lf 891817185193279550) (lf 7449862207) (lf 7449862207))) (node (node (lf 88521223397525) (lf 9150404801462079504412) (lf 88521223397525) (lf 88521223397525)) (node (lf 2039993) (lf 1117002666804428872) (lf 2039993) (lf 2039993)) (node (lf 1777865) (lf 8781541966586139164680) (lf 1777865) (lf 1777865)) (lf 3244337))) (node (node (node (lf 11074117765) (lf 918833289358835764) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 8486457131592242069548) (lf 12148121765) (lf 12148121765)) (node (lf 125907571876035) (lf 9150666044325327929434) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 8191048005539336503318) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 1026930675532202056) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 1035926877187522612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118760746287240) (lf 1103490771766001706) (lf 118760746287240) (lf 118760746287240)) (node (lf 64877763379250) (lf 972878685722574886) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12282159251) (lf 1117018059967332363) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 9150666024534118629430) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 8191047997842755108872) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 972886378143219782) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 954848888681562140) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 954875276960628812) (lf 12953559213) (lf 12953559213)) (node (lf 120410617757850) (lf 6272586616372495335436) (lf 120410617757850) (lf 120410617757850)) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 1080962874132037643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 9150611975841031946284) (lf 12282355879) (lf 12282355879)) (node (lf 8412634141899923931268) (lf 1103473177297993736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 58830449360938) (lf 6272631660065350516762) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 5436088337) (lf 112159515033676) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1116991671688314932) (lf 11879702695) (lf 11879702695)) (node (lf 981897982089117834) (lf 134703328395332) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 909820590197129258) (lf 2023543) (lf 2023543))) (node (node (lf 14563942549) (lf 136348502524010) (lf 14563942549) (lf 14563942549)) (node (lf 531458844581576742) (lf 1026926274868330560) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 48384216432660) (lf 7969741112153366380552) (lf 48384216432660) (lf 48384216432660)) (lf 3260687)) (node (node (lf 1318945) (lf 1035913683316555804) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 8855464088253328293964) (lf 12819292335) (lf 12819292335)) (node (lf 140752388292768) (lf 7453232280287582666764) (lf 140752388292768) (lf 140752388292768)) (lf 900805696709787676)))) (node (node (node (node (lf 1204357) (lf 864785690750451723) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 8412535047308448284716) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 1035944469642133588) (lf 1597507) (lf 1597507)) (node (lf 57181383196708) (lf 1071957875780075532) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 80999653353768227677749252) (lf 1080963975187660854) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 864790091615698996) (lf 101166882259080) (lf 101166882259080)) (node (lf 1035941177416278150) (lf 1103464382010146836) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131957436235982) (lf 909828290536620064) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7748434236364146507923) (lf 119856096297046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 8486421108292781178934) (lf 12953460911) (lf 12953460911)) (node (lf 5436465227) (lf 7010393326728413020168) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284696) (lf 909835988728627270) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698143899) (lf 8412526031313100505116) (lf 14698143899) (lf 14698143899)) (node (lf 12953526455) (lf 954873077937373256) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 7453340364479616499720) (lf 48934106603593) (lf 48934106603593)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 1080958476085461003) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 8855337969871575646252) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 131948912394326) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 7453205263087864905748) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 1116998269764829248) (lf 253969) (lf 253969)) (node (lf 26391299309604) (lf 918833287144243252) (lf 26391299309604) (lf 26391299309604)) (node (lf 57730333745221) (lf 1103478676735262756) (lf 57730333745221) (lf 57730333745221)) (node (lf 140753663541484) (lf 792723701350400036) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12147925125) (lf 1117012562409111559) (lf 12147925125) (lf 12147925125)) (node (lf 3557187603) (lf 8486484158687564480566) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434573) (lf 7453160220494521352200) (lf 62127843434573) (lf 62127843434573)) (node (lf 7382745150) (lf 7969885260326791331908) (lf 7382745150) (lf 7382745150))) (node (node (lf 88521223348365) (lf 9150449837458353291292) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819194011) (lf 8855419050058031251528) (lf 12819194011) (lf 12819194011)) (node (lf 52232909905995) (lf 972852292208951304) (lf 52232909905995) (lf 52232909905995)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 98965375336500) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 981879282807259180) (lf 15369412773) (lf 15369412773)) (node (lf 117111747322053) (lf 1080989262411546724) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642341) (lf 8781370837496880168982) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 109958276907019) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488437388) (lf 8412697181293080428596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 58829979623499) (lf 1103490772168654896) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 891803992664358950) (lf 2007219) (lf 2007219))) (node (node (lf 10805764245) (lf 126453166194790) (lf 10805764245) (lf 10805764245)) (node (lf 29140413874196) (lf 8043681241621995257920) (lf 29140413874196) (lf 29140413874196)) (node (lf 14295916739) (lf 8191075019440519381000) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 111057654382666) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 8855392004271011168284) (lf 6375596055) (lf 6375596055)) (node (lf 12684992669) (lf 954875278302806092) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 7969687071156861091852) (lf 6376087631) (lf 6376087631)) (lf 3309929))) (node (node (node (lf 1122437) (lf 1116991672963498036) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 9150666019036560490540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1103486371437723656) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 7231889373497756303386) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 116557292945492) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 8412580088802280210486) (lf 12819226795) (lf 12819226795)) (node (lf 42336231399437) (lf 1103512763877933126) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 7305766433879904206896) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942537) (lf 1117024658043895920) (lf 14563942537) (lf 14563942537)) (node (lf 105015777091751) (lf 8486484164185122619456) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109332) (lf 6494019600652427411464) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3211543)) (node (node (lf 1297054836638056464) (lf 1116978477548781596) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 35738356162593) (lf 1117004865827848268) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7305676342096147333132) (lf 6913040483) (lf 6913040483)) (lf 85770967367708)))) (node (node (node (node (lf 1204359) (lf 918828891312324652) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 7379562415175108132908) (lf 6644097059) (lf 6644097059)) (node (lf 5570617411) (lf 1117009263874359380) (lf 5570617411) (lf 5570617411)) (node (lf 1099004218327990436) (lf 891789697402585100) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479126669) (lf 900825487650652224) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 7822320306140008218676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964805) (lf 1103490770289606676) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317645164718) (lf 1071957877122252832) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801122323) (lf 9329000534) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 8043735279319965663286) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 8190984947447971807240) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410180837560) (lf 111063023091786) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 18143888236565) (lf 7379517370382741323804) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 954873079279550536) (lf 16711622839) (lf 16711622839)) (node (lf 1549287205854937160) (lf 882780299124572168) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404677) (lf 8412634126500250615852) (lf 55528357404677) (lf 55528357404677)) (node (lf 46734412161093) (lf 1026940568922259546) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 7453277320681902964756) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 954873081225707592) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 8043735278220454035508) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 134701181108260) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753663541424) (lf 1071957877390688292) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 117108525670533) (lf 1035953267949748324) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482931) (lf 8486529194683838267446) (lf 1482931) (lf 1482931)) (node (lf 12396576851988690042896) (lf 675614717875765256) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105585) (lf 107759119499332) (lf 2105585) (lf 2105585))) (node (node (lf 846764701413228684) (lf 8412616103305648078876) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 104466222497946) (lf 8855464086054305038408) (lf 104466222497946) (lf 104466222497946)) (node (lf 51683154018330) (lf 972852293282758664) (lf 51683154018330) (lf 51683154018330)) (lf 3342663))) (node (node (node (lf 319495) (lf 1026919680415924276) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 1116987273641639980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 1117019159479009382) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960349040712) (lf 891795194960723990) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7600842271574581133446) (lf 1117002666804314119) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 8486529193584326639668) (lf 7449485359) (lf 7449485359)) (node (lf 113813212455107) (lf 134701986414640) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 792726999885283370) (lf 1859795) (lf 1859795))) (node (node (lf 10805764233) (lf 1117019159478976519) (lf 10805764233) (lf 10805764233)) (node (lf 9002857885867424759956) (lf 9150485886046581620800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 981901281160872082) (lf 7010501413119470108680) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326217) (lf 999917871512141912) (lf 3326217) (lf 3326217))) (node (node (lf 12819112095) (lf 85769021210652) (lf 12819112095) (lf 12819112095)) (node (lf 4362592311) (lf 1026932871938097228) (lf 4362592311) (lf 4362592311)) (node (lf 14967070879) (lf 7305631306099873546252) (lf 14967070879) (lf 14967070879)) (lf 3252619))) (node (node (node (lf 1138699) (lf 900819990360948790) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 819754093999734836) (lf 12416589991) (lf 12416589991)) (node (lf 56630687883331) (lf 134699301863432) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 8781442897289941483546) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 1026937272601968724) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 7822320307239519846454) (lf 16040583343) (lf 16040583343)) (node (lf 42336164282380) (lf 16442523728) (lf 42336164282380) (lf 42336164282380)) (node (lf 7986798647) (lf 96764003221552) (lf 7986798647) (lf 7986798647))) (node (node (lf 972865490509791368) (lf 6715389547731715719196) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015642841239) (lf 8486529200181396406336) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775721031) (lf 7305703361494888349704) (lf 52232775721031) (lf 52232775721031)) (lf 3326231)) (node (node (lf 10805829789) (lf 7379508371979579588652) (lf 10805829789) (lf 10805829789)) (node (lf 4362469408) (lf 1035944469373567060) (lf 4362469408) (lf 4362469408)) (node (lf 15504023779) (lf 765688909446594572) (lf 15504023779) (lf 15504023779)) (lf 1026906486276390940))))))
set_option maxRecDepth 524288 in
private def p30335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62e041818a831b020c0c6448580c2121204bc081012d120e030848289130184244448780c2121a134c05f04d1053602e814c829701740a544db810e136a04cc08101311d263ef87488f271f7c3c947d18fc23fa23d9c7b30fb91f3e3d987d88f9b1ecc3e847cb8f661f2a3d8c7cf0fad0cee3ed833a8f231f6c3e6478d8fb61e323a3c7e30e8d1d463f1879086771ec419d40118ea200423a6c74d00211d2e3a580108e931d2400847478e8e00427efc05f1fbd412e0e3904a9f630f1c7d842f5811a0bd238fc6e70e3d3e0e3738f829f0b1b9c7c240b3811202ca057c089015d1876374861c86c31bb41b043638dda0d8a274c08f09d113b604784ec84ef019c13b42ab811a0aaa2bbc6eb0aed124e034849282ab01940aa40ad811202b2055c089015502c604480b08c371ba430d46238dd2188a30fc6e90c3d188637486208afb1bac2be45798dd615e22bac6eb0ae915ee375857a86bf1bb41af43658dda0d921aec6ed06b91c6637387188e3b1b9c38e471b8dce1c6a7b7c08b1edd066e045819a892b01a424a449780d2125a827c7030e2d3e3e3768f8e9f1b10ac7c64f6780ce3d9a826c6770e59412e04180ff033e062203ac4bd00e94036074900ca0931cfc3604e379c6e06840cf8dc69c6f37840d18e36854702140e882a303111e9e33d850a893301a424c478583c21782151c2a30f4e1e123c0c7e10f01411e07e814aa08b053c08b5005894e40123d1c7a30545410e37e86cea0830be4350476f8df61cca133c05f04cd03063b780c0a07f16bc2f9503d8aa23dda81dc31701bd40e618c80dea06f1ed43aa50358f061eda036c05b00d93f7e1708fde9ff31edc3e0c7e30f811ee604682ed01bd13ae04784ea8edb0c9406f476981823fe40a6400781821da43b687e10fbe1d543dc8007090513be04784eea0671aa42a2503180ce0bbc06f4759896a14fa03ac75900e9000e1b58002a05f14d42f0502d8e021b3a815d00f0f49409e28b805b083a409a814c05b204f12a424245418f8e1502812c0f70d81001e003806e8ee71dcc06044dd8cca13723e4d00f0f913fa63b480c09fc33f84133400d86d600323acc7590fbe1e2c0fd477d80b61df23d7d00f0f5d1e7602d80748efb00dc036431181ce0b6c001426587ee0c42006c2e70007016c00187cf0f3a099400680051fd1000e02d875d0efa000a7f5c01101823fac3a347a98f9e1ea2811c2f30d411efe3d987be8ed71dac0604f7b818215147bd8768a0430bcc35b501f987a135c5f5429f810a0a7a3d3c7db0f4d402e2ca85ee8ecf1ea43e78766858f022407b82c72015407610a85f28e8b1d143e5501b8f5200443e7874c8ee31dc4060501987360e1a80bc3df07f140561d5840ea0271934388475381e61d4a3d1c0c11fd61e8a3d0c7e10f411e663ef8798a0231e2c807c7df0eb1403602f900c8f5b1e8c3d6830ea01b00d403647638fc61d8a7eecfdd061d402e02780aaa0131f8c3d15007841e10527ffc05f1ffd1e5607182b5061d1d4e044804501551d3e3df874581821d4c3b940718f2a1e743a2874f0eaa1ef40384ff58eda0302038cff500e1401606084850eda400e3ef87b8a0031e743e787bc9fff08741334ffd883a1624244400380da000c0a54ffb8ec61eb63f187ac9fef3fdc06047798fbe1de27fcc7790fbe1db27fbc76f1f22052a7fac00709091dd63f087749fe7017401b80e71fb701b40608fdb0ea93fc63ed87849fcf3f9c3ca4fef8fc21e523c1c7e30f051ed63f087b49fdb1f1c29f4feb8fc61daa3cdc0c10ed21d143c381f68ef71dec3ed879a9fd3052c03687751fcf1f843aa4f8b811e3e2a7f2c74f0f393f8e2fc86689fc31e74060874f0ee13f7e10e82649fbb03043d58fdb8fc21da27ecc6f90e652fce12b8bf29faf14c42f04fd58de21c427e9c6fd0e653f4619486c09f9f1bac22b85749f9b10dc2894fcb8de21cd27e2c6ed1f893f2618083f89f8f15242b54fc5867a0d7a7e1c6e70e721c6238bc6e70e721c5a7e0c6e7073e1c727dfc22700610ea61e581330dce0cfc1d4835e9f7b081409a81bc9f7715442de4fb9828e05fa7dbc3c7074a3ec27dac6fd0e693ece03e84cc9f631bac19f813b06bd3ebe37387169f5b083c2f94fab877a0efc1a582aa86370cb418d80de9f53027c10681be9f4f0f4439642f585ea0aaa7d2c6e90ae93e8e37e83df06dd3e862cb8f9f8a9215a27cec017005a11b27cdc3bd0782023411282f70555139e21584e69f33023c295842b09dd2fce37683a1079a0d725f7cbef17e6192c32b8bf497e72fe43268bf297df2fc45f7865117d536de7cc8db7094e36a238fc73b0e3d3e667c98dbb0956369a7cbc3c907813e561e7872c9f2712ec2528dac892301a42484f918fb61dea7c7c3c7067e0d72114c0d101ae00c2113c22704521b927c6c0690a5612427c5c52d09dd3e2635b86c105e63e1e29a80de9f0b1cf438f4f838e061c721adc02d084e10a40a2835b0dc93e062d6871e9eff1b9c38f4f7d81f60cba7bdc7e10f8d139e047852b09cd3de637682570c453dde26b85ba9eeb1b8c36d839b04e60e2a2e1c5d70b86148c3984f7389ae170208ac10d022a06f27b8c6db0daa1cec1cf85b10e353dbe08a819a9edb1bdc3894f6b8aae15640184f698e261b1c1a94f6784560bd413b4f658aa216ea7b1c309056d) (ReplayFast.packedGroup 6 0x45f611e82b6a2f71bfc2fe86cea2f304642b551778a721ab28bac08f011617328b9c3ab22e31cf438c516f86020af28b6c215082945ae2ca901ca2d308542085167888a15a28b2c6710e5938b63398e2ca2c7168c2ba51618dee1c428afc253059945761e78089011a0c8c732515b86660d52759c3d10112022c8ad4e3582320702700c2b3055e38026f3cde705623aca716c08f0112143a6edc5f90c2537160468e2d1b8a06840d18e349b8b38b4044808d1b8a067c6ed515b841e06fa8acc4d70cd1455e047808b22a1455608c8354a2a7135c33751518aaa173a732c67505a538b6044808d0116373c73281a51c59421e28f9086925b1bb4496514f804a005437686eb02894536044808b229708240df5149804a03340aa5109879e44226f1c1a31bc5451e02880aea28b1b0c364858ea2871a1c7ec5141845a08bc372513f8dca08bc1e04771810a0b643b8513d810e14843e8513b826e0d9289cc0f7058202ba89bc0fb03be037a281c5030e5944d607d81e101bd125e2998496a267196c32b8bc4a263194432a864d177d44be3428bcca103152c2de4e418cae185a71fc5f90c2938f618483f8890738fc72086651c790dd6840848286db0db436383748c731aa43328638806700cc27a80988313073c0828188a25b023417b80dea2571d1c3ab476980ba1da2815d02b053d44a610e829ea24f015c018512584360acc14f51238c0a448638386e4a23f028416942a185b2086c15782a083c7149c3138484821f078c0878154892714ac249511d867a0f541af511b812a140288cc66b222f0f6488ac29907750ed61da906885930b2407b80aea2270f941a283ba8baf175c3448730a22302a40e1510f8b621c7a886c5f70c25442e2d885eea2130c7420a5107874e0d7a7c2c3ad1f09256e099835e92ab093c1ae493d8e7a1cb2400c6830e6517064aa895b0b82020449e8801010606a40f790d692c71b7c30d45c18b8216c44b151058aaa3f3a881c2f707e544062ee84e8a1ff15542ba493d879617044b186e712aa256c39c893d0e59124e2158492a1fb15242cb856aa1f71ce439650f98102021487bc23d057543d63658614a16719c43604475810e020427f446b88d6006c23a491b80a21414212846c92033ebc36c861c8b83170448d8901218216548598576a1e715542bb491b8de2246c38950f18d961842877c33f078143b62aa857aa1d7020404290a6a1d302a428950e78cfe1cc2872c74121c70ca435c50e188ba15f286fc6f1215543761e6825706c9436e07d85eb03c23e2286cc73f0e59435e39f85f2a1ab174c39850d186660f7c1b850978dbe187430d8057084e11b248dc599123524b61e6872c91230cf41b0486188c618822e0c891125a04640418087010242342e081ab12021b344308800912322444aa90969123434408c8083010206ac4008891032a3f2c2e985ca92ab021c0428954a1a716542f550d18232151c2aa89011236433e2cc856a92ab2554456c6830cd922461ec83cb032a0ef436b83450e5a22443a183df115943361078410a19706542e550c988ba3e92863c6030061431639587250d6d42ce04180870a8e155485950c380fa133a860c6f10e2542fe3a08329082942f622c8512a17715ac362871290c305041aa8860a17304fc2bd50b78c061804018476d8aaa172218ac3150ed9402e0f7900aa16b0f2439650b38b8224b2858c6f50e2542be106820101bd42b62d385eaa157165438950a9826a15da853c3090571429609281aaa14707bc0d450a1886e13fa84fc5990e25427633f866ca13705cc0de50998cae1c3a84bc93d12b5425611282aaa127021c042908ea12307bc209493d810e0214338893d12aa423e2fc866ea11b152c2e0508b80be1ef48018fe51fea002413350898e56142a742c4230986124272ec0510159393e27584ef084a144a724ce49039e3972724ce4f1c92075c7424e4f83aa07440ec8e4e9cbb074c0e88e5ca10f10742579082a10b00e407484b900dd420e2429081a06e01ba83fce290c5e387283ec045015941ee33d8510a0f3032c064869ca0ef16bc2f642278dca089c018860104bd41d61cd81548f5b07541b5814a8c730abc10d87ac8c6b00dc037410b805a042c08684990c6a18e4372507385e20cba7f3c42f085a1b923d1c08505c61e8a7efcfe704cd1dee1b580fd1fbe1dec0a550718a9616ea837c6d90e3141b619e835c88131024396506987e60f2c834506b87e641a61a283c0a0cf0fa406f506583da3e1a831c10702a941860fb80990ec61e2282fcff308e1417629884989f0f0bfc7c3505b8a62125a808d01103ed41662988490a0af18ac713505588461242829c42308d915063e88540a0a3108c24c47678ece025a823c22704bd0b46299842309250b36168872b05991eb616c87ad054140a602780f5059606e60dc80aaa003108c2384ffda05601ba7f9c429084e1b927f4c2ff07e53f8619983528f271ce47bf438d84861e4c3d24385870a1b741c64f93a002121203ac05b00e93e0602f8fe086b701541ad407180c201c23f1c1c91fe50a8e17182a28eb303ac3ac47e18a361512132c2dd04c9137604384dc8fbf14847fe47dd8392411a188c1c906211f6e28c90288fb312f47c947d78dce3e02039c05b00e501be02d806e8313020c0c4409b8102026a150c0850541)) (q (ReplayFast.packedGroup 6 0x145c7a243118bb6031400980ad015619ec0e484b501ce01a42828db71df21cb4188800306ce36fc7954789810a021c77383b700063cb22edc06905b60b9c1708ef7076e3b722c7c1c901ce00d402c8fda8597067c0348e8c858b10040078069018a019c03280130b1e1e240ce819f0fb212d425f85db1bbe39d474380ad0156141416282cb1d1239e473880870a2e392c3f1c2e10fc51f660348e1f036a3a2a3c4c401001e039c01a806900ca1e2472f87cd839240423c4c401001e163c073803500d2019425f85db00da1d6c3c681f70392071c72545db80d206d4710458f8e4a17c42e985f3001e06941e585950b4e16c43f987f71022152437a858e8b170194031817c881300d40e480e7202106d60628013036a484a200c06900c6003c6c48401081236a42c58d531b4e018c03480651a6a072407e814d0ef21e2c3bf87cd18f6034c062801f002603bc0fb8789033a06940cf8d191a9202b4055819b0cf616d439685e31b56146c2ed4099834a02623bdc085043a1d1a3a2c03b0133038404c458b80d2018c20481791b51102603480630fb2369a200c06300d2369c20087d91b51100603180691b12169c2d881790802003c03180691b12169c0bc84091b4e354c07780651a6a07242d8859501fa019c6b480590bc636ac2c5851b0e8a07dc3c587790fba1eb41b387e68e8b1d0c031806900ca34d40e48da700ce35a46c4800f018a004c0ce81a51a3202b405584f10e8a35fc1608d7907361dec3f3cdbf1b291d1607782db0e8a1aa438988b707ee1cca3a2c0590fce1d12200c00f00c601a46c4840908011e26031806900ca34d40e480fd00ce35a444b81f70f161e243bc87830f5a36541d8904b1a91225e034806324291006033806900c635a40328d350936034c01180131b5a482423684010caa19744ac839b0756191c44b8fe92415102603180691b4e354c07780651a6a072463d873f242219cc39686b70d82102490b87790f1607dc90ac1a5242a346290bc06300d2019469a80fd00ce35a406980590fba1eb41b38fe91b2948560628013033a484e1e480aaa0c3069483052118936008c009846d2411100603480631b5a019c6b480651a6a31ec4bb8659129a0e6c33b889b0e5a0dac2008d94a41f1b7c2bd520d88c6258c2bd520b86d63652904c06900c6482c9048d9aa417367c6d1849d1b7548266d384b31b59367e2538d9ea40f007c00985a702894046808806ca40b0ad404d4e459c8a3cd2900c671232d102e0348f3a8813102c20447458e8a150a318c6850c6147fe34283df1fb147f61e5819a8e2b196c38a51f98e2a249a696c06323fa34b48fc8d8c9a5b47f42548d2ca3fb018c0348d891c8f391c78c4dbf81aa034c3a183f29b6f33cc25a8cec895b01a40318db70fb212b42608da6895b12ac2568dba9b6f36dc90084c09b6f01a40318db71b7d003e8fe800f23fd480e11e8358a40312bc2548f589fff0b847ff51ffa3fe130603484c0a3ff12a425784ad1eb147f6007806900c636dc6d6806900c636dc6df806900c636dc2528dbaa3e7019c8f951f7856a3f728f8c6750e5934a601180130dd61ba4238400f801e47dc69491f100c605cc6c751fb832a0d141de51f180c6129c8f84d29a3ee34a400751f7801e01a40b991f71e3247e62578f22a3ef01a42548e47897e3c6a722c4bf1e75390e011801308e219dc2364d2980d2018c0b98d889a4f1b1c1aa44c1898212f425f8f4e89833d1c2608f4a801f01a4031800f1a4e390c25f8e44801f003c25484af1c8d003e031800f1a51367e2508d9ea3eb17fc30e51f380c60a428ebc6ed23ad47c60b98d8c9cd31d048d646478c8e1b643214ddfa3e239a40d18ddea3e306940cf8dd2a3df1bc439850e98cf643a28f6c2191f013fe67fc84daa257035c011912a9a83152c2b4440181aa034c20083f29a1747b468581a31a8147b60d2819f1a1147ae11e8616a25719cc2745083a25601ba696c06900c636242538d8e801f01a40318d2d094e349a002c00f000a420a69fc06900ca018c69f84a71a69356603480631ab2129c6a951df8796477a8b8c6710c350e66382839922e1370625484a71b8147a633c872c8f5f01a403184cc861f1ebc18751e78d3a191a8f2c6f90d0a1cc28f1c06700ca1c141a2838aa3c30f7c7da511187ae44428efc195037947761808290a3b7152481651d9878e1cb28ebc3d50e59475633c8622a3a717fc3224f8185b63e02038c07104cd474636f86e30461473e15591cd868a472e1e483bca3930ba413351c781960324350418b81fe068c0c551c58156470e1e5872ca38316e40c651bf81ea06c405551bd88661b92273c5c709cd09a61708268a3770bbc160822b05551aee35d87230d7d1ece08981548d231ecc34851b98a5e46de21984e8a36b42bc2f851b3872e1042889c3c5222546c62688668a35f02540d651ad878a1cb28d5c6571fa93e563a18f94a353155c23751a78e0a0e7438d51a58886468e2fc8610a23b0e4c88e51a18882196c308519f83be44b28cec6c90cd1466e378870e8acb1b242b28614a3331cac0df81bd009a02ba8cbc5ff0c35465632791938bee1842878d0f106a946463418fe2a31f17f4334518d889e1184018518b874a01f40c0518987be0fea8c3c5a721e5461602880b2a307151c367518180fa0a5a8bfc5b11f09) (ReplayFast.packedGroup 6 0x3e4148464381e60a42004c7650b7e1f640da8821102219c400480bb010e020441581d70c863814419822504be0aac713804900ae0be468d8e1b1c5242143148fde8c87020c04080871baa079c0da81d70d6a0bb47138e29055618a4010822f0b821ee429886429067020404380831baa079c03f829100c61aec40bc53505f2037a3f1c087010238647028de108260fdc3f18816905706d43ba84f1015e0064022804f05560bb414848218eca16fc3ba87d909e21cac05a800b000202f404180870102021429684e909d600bc00d8425086610ac2e388211b9e39dc73c80af01e639f46a2849d00de1d543da8485104f17f43374821810602040da82ab01920bdc17c80af077a37646e98dcd0dba18bc32485c090231dd43ec84f1100f20dc33e80870102021415d84ff0cde08cc21b85f50c3d1fce2988e848fcf1f6441b8671212620aa3ecc6790cea1eb684989488ee325a433a88328b7f1d943f38777010616fc39180810ee217cc0f7820f0352201a3b5c445104116fe3bb85d30eea020c04380810ed61eb427f85bf086e1114498877121fe241a3b5c7f30eee174c3ba8083010e020487587d909fe16fc21b8445104e20843b590fe8fe71ddc45847e78eca1c8c3b885ea8fc708f445447dd842a17ba3b8c7770eea1dc42d788d68fb31eb441947cd888a13fa3b5c7770eea168c04380810ed6235a3d6c67912851e5e08c83588f13168c2f54787841e17c23bfc19504451dd604380850eea19c433b88ed115a23c23bac77511d619cc4a489430eef021c04288ac8eeb43e43bb867b0ee91df61a283868ef30ebc7bf4777a12620ca3bad09311d91dc604380810ed714e427e47698df61cc23b2c76510de19c4433909310b91d960438085115a219a3b0c7030e8b0ebc38c46998e0645ca1bac3c70775001e003800100160dd20dcc0f503711a5e37086448bc70cfc1e383bc8b23418c0c24071800a01c2134c21d04d1161e02981448a87195c3288c508983111471f44ad8b3215242c8447b8982378c73644798baa40f2204c6590ca6197462a440189520b2a1b4c6850d062f0a17acaa3173604944df42c18c96196432b8bc684cf2f048988bba84c7018c0798f86845703cc83e42238aaa172a10fc607006107ee1f983c5078106d611582f482470f5c39f91f0817f088c13b40998d2e037434c406d80a202aa01dc3330d9d003e31791c880070194031800f000634fc69c40038006003c03284a9095e398a008c79704cd003e001800f1a5a12b403682c1080200ec253806700c635cc00780031a5a12b403682c1080200ec0bc8d5909360b040118013095a169c236800f000634b403684010076390c28785b1094e34a42ca806323f211f42c4858d0b0e004404c80bf010e020c6d98d4b0bc606d439640bf81de072428c80fd00b23fdc1b48f81043e1b3a04cc00f000634b4256806d0582100401d80ef0392129c28c80fd00b20264043847b1fee07ec1b583f88133018c6da40118006003c07e84ad0b2a34b403682c1080200ec25385b10936008c00985a708da47e423c80ef0392016405d82db05d202643bf878f0fba07dc1318011024604841d288508133000c07784f1094e14643e586af0a8500ee0bc849b00ce018c02c8023002610246b68d55007613c42d3846c807700ec04080fd0392038405f80988813126c0bc80fd00ce018c6d88d6d1aaa347428f841d039210240a6877f0f7e12243158dba8813018c2c48db91a52169c2f18e430ec21cb2200c0d7004613a425682c100da34b40bc800f01fa000c033806300b213c4282876b0ed21dc46b68d55039206940708745017f1d943b187790812053405f847908011dc6007803b00da12b4696817901ca35640e490608ed301b400180630ed11dae03180810ed334742538d208ec31ca4392872b018a004c1e491c48bb70724076876888131ddc204876a8b1f0a7c3d4877088f71e2c3c387790fa2102623d814c858301b490441d78102021c6f7406d8006003c2568d2d0b4e128c25484af02f201b477f8f3f093612a425780c500ce004c76c8ea5081206740d28e2b123602ac1428f5705823b14043851f0fc63bc2036c0e90b4e12bc25484a3006a05e407e849b00ce01b43aa877503ae3cfc76c8ea519fe3d6c72187ad039240442f1872d1e62067c1d88e8e898306940cf8dd688171b6c371838e880300ec04080fd0392026407087650ec21de43a487d104c6052a0ebc1d70b120532001c40100d2391c00184c10801000e0bc800286230c241ff42cb9c8a12d425c8f4a858b0a1430e401f897233b2006c1d50019000e200800300d23a8403484bf1d45000e00f8401097e000c00780e7006a1f3403480651cc1007e0018401001e019403484091cbd000e200800f01ce0314034806700ca004c0ce81a5033e007c76a8e5f1c3e3a2c0e480ab055a000c16382c11d823ba43be821905c240aa001c06500d2397c0338ed51df6176c80680030eaa3cbc3d083b722523ba200fc40100d2019425f8e61080212fc03480671dae003c0ce8401097e0b2c0d280691c42034c00f819b058a100400780c5002602b40558311058e0b0425f84b500d21e2420585050b1e3b0c77580870fc5102e25f84b508151e26034851b0a2e163c28285c71e71163e0348f448623072425f80e700d2176c18887890b1e))) (q (q (ReplayFast.packedGroup 6 0x21b460e8905183e00c4192880ba3563042402c4e3011e1344402880b00620c94433c86711ae23f62cc90b091af423c40cc8ad18b5202e456880b124223544bb4805900a2064018480592de201448e88d5824a433a40cc0a7064a235409289f513be27dc40c89e891ab3f342b648b1987230ac8d58c3690db241c1928031115a2432433d08f115a30b2408c12522b51ff6092856a8faf172c36a83c90e5a0a9c2ae86df09c60a643fe873b011e13443eb8031064a201c3d1881115da2b4457088198de2166484c4811a11e19b43418ae28ffb172c36a87ad87924362192c467018b09743104007854e066427080070e7e1cec39284e3011e1344062829900c601a4192908f115a251c00188db098f1164264432580d2018c4b7800311aa0c9422c84c70b2a22c2192c96723562502173c6cb06a9031640880310142206202cc9f9024a3082003c7ad09c2138c14c808f09a20f2439680070fbe016415381990792256202cc6e90026235c43688fc800f0f2439682a703321eb427084e3011e17ac00380c501420c9401840078b2a1ba41db8299011e1344408805900c601940338069240e235c3fe8867024a328c64e8c971932327c6338ca103b20b9c292858901d6128c00348fd80ce1b4c36880690c921ba447e87fd12ce254c0928685194d34763428fd89a3316c42f5496983b6037a3d6c4e109c60a6404784d107920664153872d0f5a25664088031014217c428980fb12b1256e2338512864b0c94289895980ae0b5a4a4c23306b1250e0928354926304941ac48fb91f615aa425c0031095246e1298622920f423c4568c1291fb423c456894691f71b2433748f184a60b5a476c3ab05291ff63fe908f100923ae00188be91af241484788fa916f19648d248b192de42c448e42f985f21ae2454c07d02fd225e18e83cf202921b6084814490cf04942b7485d86421b0240cc51300ae0c7c16b47ad8dd21eb2408c2a5032e037a403cac1211e2b123f6c56b0fc71b341aa47e19eda1fb23efc2f90d391f5e43288ad10d91eb642d908f10c91e8e57888ad15dd1dee0f581548eeb07443d1407581d601d23b2ce011bcd1afe220919483ef039c0fb410b8a66042a256c6f50959098e0448262807b00f490246b580be1dea321c4af1b3d17060e991c08b7f082488545238c9a44ca26ec2f1226d11d633986c084cb03b413243758a4613720ebc0610fbd03e61ea895a817b192c88640bb83da3fa205cc3a121b902d639d87d680e30cfc1ba404982664472005c6750ce6002400580cb016202bc415801b09d9002e33a8673001213ac274882b003602ca004c771106e02ba000c5bf0eca1dd427886430002201c33c87ac800311d40418081010e00046ea80851bf200247128675036a075c00583b71c3201243978e288093021c04086930a66389c2e0862b1c39002e23a80010012002c0408475010a021c0008df90cea06d433880831baa1d94395872301920aac11283b71bd60cac07c400b810e02047128081010e388c0058e1d0cea02146fc87650e4601246f5822505560be417686be809301a40408085010e37e40418dd50e461ad471486bf0f7207943978e188017020404280871bf219d40da81d70ce21d9405a800b017a02e405d847700e237ac11282ab04be0be4024907f1a36422c3ed407188ee075c043808100e2346c03186b520fe191c2e046b58ce219d40418081010e37540428df90e561c8c03f86b505f20edc06f81db0fc501c605a80bd0176021c04084a920ae01c2000c7650b7e190c3ba84f11022000440347d989d613a421890ca80031f643b284750b7e002404080851bfa1dd42788dfb0fc2006c00084e88fc311d404080851bf61d942df8009102237f43ba84f110320006297852b1bee00046888df105161aea000c0b5000212a43f0806e903302040428dfb0ce21d94274802f084a10ac12f8df51bee379424e881910a301f42644819919a08f440c47e1816a1d7c3e587e0906f006400d88338556037427447d98eca16fc40881b50c861dd4278883301ba0be4274842b0fb120ce0da877509e20aac01784e90a5e14ac3ecc087010a191c41385c088eb1d942df800908ea1f6439180f50be11f6632187d90eea13c405780450162067405a80010172020c0438085106639ec6bd81b120223a42419c4f1015e00640da82ab05da13c40578045009e0a423f3c1950b9911d63b285bf0012190c3ba84f10fce032c07984eb09d200bc00d8425086210ac2e587d90ee202cc0d9857b100e1d943ba84f1016619c412f84748fcf190c3ba84f11022451c05880af0032006c022804f0fce13a406e852b055611d4403482b8e5620860ca876b8b961b8c1e044758eea1c8c04180850ce211d43b58e6f036217c23b5c4c90ed6233421f88fc8ed708f43b548118fb2190e04080850c851f9e00d804d21da13b23b8c0c901960aac01784e8801316fc3b28081010a0024321c9690ee219c487b894280131d942df8081010a204441080090c8608cc15d87e68c87020c04380851cf6079c0408df90ce21dd43ec84f100fe3abc32180f705923bbc7769147002601147728d7b096a183c46684c9063214c406f4643810a021c391909d0d7d002641087650b7e20443ec81b5001203241558225065619c439587230106021c04086431baa37ac1db80f98fc6) (ReplayFast.packedGroup 6 0xd641aa860f1d8920ce4198ea1901613a475087250dd243627bfd16f0d753d5e2fe86870cd13d167618fe29e5b1ce435b438d871a423a419cd2110653a8e33f90e49d0b3b047f18e1b8cfe18fa1c6c4451fc60b9427f84c1012a024c10d838d224920ce41984d118633f8c33f8c3090672acc50280950e7e201c0c385cb08623a8a403c1a909cb07bc4b3422d906620dc00481b5011e1f641e58195037e037406d84e50452172c0e08fab045a1b6c0ab816d040e201a47dc5cb0daa1cb2403c38b07e51f5e69088330fae23ec4038e1b13aa0f2c7424e1b8532134479687411c36423c4e84f2d853213448478009011e27445b387d9079606540df80dd03de0fec1ec8faa900f23ec69088330fae0a644038f2d036a0a6473884d11e89201e2688d21053220cc3eb88fb100d3cb65288bd71e5a30427a2d08f104e19b4607867f0c8d386e0ca91ad0daa172a58cca43163208f470d4f398a5e037a798c3c5068a0f941de4f2f8e0e1df24acc23d098123ee69088330fae00240da82991ce2134479888fb1bfa25644fb8bf718b20f2c0ca81c1088a172c08c85470ad92566847866f0cda27b42fa85fd0cfe06544ac8c549bbf046485d49598c921b6c2e548fb9a42256479888330fae0a6473884d11bbe23ec7974f318e723a1c274802f05f30be41554f2f94ea2fdc7968c589d0f1ce475048fb824a0a6426888fb1a331ce468c48fba11e3a1c39f900b11f53a1e53791af17e1377e6ef8ef9211e19b43378e870cfe17d46b94f2d847a3cae04a82ba92b3348441987d712b23bfe0928dfb217525662688e71053206d477c8eff0766423c336866f1d0e19fc2fa873f12b2192277fc5cb086213a477dc73f1d4120ce015802d10653be65038ae1156e111477bc09509fd1f5e41b880b09d21f5c1144ef1812a06a2777c3331c653bb60f785f09dd71bcc3894ee984e61912773d0d321753b9686990c09db30c844a04ed7888a3b5609287e29d8b1b342b64ec38cfe1ada760cab3156a3abe3438fe29d4b413c2ca87ec9d4713a4750c52f0d6d38ee1ec83f89c6708cc1a94dcb9c6638ec0d08dca9d2315740cc85ca9d1f13448474e8da2b62d02745c59913b53a263a086c09d0f2b844138ade8fc71f8c2b64e85980237ec37d8713193e307a73ec5490ad939ee62c8c2b11aa27a273cc125217539de2a491669ceb0d148914e71885614ac2744e6f8a5e1a82736c0dd07e5250612982ce83b7066c8354007800e25046ec83c9011e1cfc4b390b503b61b5c1dd8e6d1cdd076e0ed81df077d2506047800709c20f243b5819712820f2439f89670bd642d436b86d1077639bc032806701aa0fcc0bc838a9cdf0c5473782ff0d7939be18a911f01bd39b62978d489cc71cf444b4e618baa16ea72fc6570cb62aa2725c6fb1c8f175439a4e458e0a3f02721c6570cb6270a715c12b208938a606d83f29c4f17548f74e258cae19645e54e2188ca42e270fc5a70ae9378e00188e0913f000c44f4ddf9bc62bba3d1c6871879001e3d180071bbd38761ec836e9c370ccc1ab4ddf854e37640478209222204c40938ddf006137660118dd89c031b9c39d872c9bfb1bc43898dfb8b2a37d639f85ea9be31b341a94def8dfa379e1ef87329bcb083c3a185f09bc7423c5724de184e6191a6efc42521d1376606b84ee9aff064409381c098631cfc35b48678b2a15aa405c43310cd0be617682f88faf08bc3eb47a39a4235fc405829909a21e8c6188dd9115a1bc46ac8c171b7e2e7c32e87109bb322b460f4c318532134460e8c21104e30646df8ba112434304483c59b18051e8e3d18d21000e35fc405829909a2241c49088ad0de230c46df87131baf16642ce8baa98631bc43898599186235663288fd4924313446ac89211b7e43042cc859d1759248637887130b32209c6194907854a0a9c14c84d1120e22b462689f70a9604942b5892118be36fc5e58dcd8b2e30e2490c6850df204948ad8b4d211a061c6e791ce920f13446318c4f13f2152c092882718c215ac6df8bcd0b2e30ea3d1cd210532134449084d1053234846bf87a3120e22b46964dbf88b2465a696c6f10e261664569490789a20a643d18dbf218122c61ef8a8690cf109430d480b9afe3484003829909a2202c4338906901735646eb880b1b9a46ac6968c3f0a96433c4584dd795de46ac5704d5995da30746258d5918c6152c8678c369ba716644ef4dcf87b21cca6e6cc4d0a9616ec2ea8c389b7f1664568480b9016307a6bfc73b1afd36de2ff8d729b6b17dc32586109b6304942a5856c91e30c744784da98a9600ea6b6cd6d1839367e03e84ca9b2b0fc41c44d7f8dce42d26b9c7030c7d35b63428c169ab327d40928c1c9aab1a0c3438bc49aa71a0c3438c189a971a0c3438ae89a930c8435e4d3f8baa478269ac3210d7534b609289e89a5304940d6454181e21502690c321209123562a488d499471ce43604c9f8dce43ea4b3c73f0be12566368872c92831d04191c3230d81001e4a0800692a70bdc8da49478a92433a2c8c591030524f6373893c928302a41eb819522950c9621b856c800f001c1924921958a22b4563491d8d0647ba486c6fb21cd2416112862091af110c7d0486d86d22f22402c5ad0bd51f5e112861c864b172c2ae86df0daa151c2718299011e13441e482a70e5a1f5c39f873b100a)) (q (ReplayFast.packedGroup 6 0x1c1c3398e710ce2134474291b91a411dc633986711566265c04a8673068a44ac33a872b100e061c690876b077a14bc3b883f122591f863f0838d844e19d4339882b044e19d426886710ce625f4502838d140120ae116882a8fc3089c339867109a22ad426882270fc219cc3388de09dff1c8c4024de18d0e2ad655a883315bd34863398e711bc11f86268918e8acb166c38944c78cfe1aea113c4c70aca3a442708d21011e1f84113873f12ce3bfc101808f11d64082811c3ff20460af27e4c6230c3a119c8634f4587b23f223f0c4c70e7e17ac2d8873f0bd6165426887e121823d1460a5023834a0d6268cca4d1d5e293a42dc329081d210e21b90c28fc3430460f44c79a42159442d8843011e3a4411384c709c21cfc2f589670b2a3bfc68c817902c6080c3f0502181be3ba681086c08fc3023c36086b71dd20bcc06f87e11bc53ba636086b720620bcc77486a09f0f408c3604843879613840ca88210b961b7c3718f9b077a188417b8505055606fc7d48021233d089e22c82270c36188c1e581950dc23e6a263c9670e7e17ac0f78595098e159442d84e10e7e259c68c88430bd50b1616287189dff03ec36048438dd21cfc3968595011e13440bc821302c6080c4218aef15aa15242b484371eae144c575902923e9210e7b686c10d6e40c417986a101be210c774c3451d871c1c1c544c7824a069c7c3856a844f1164289861b0ea61b842638069044d3a3622c85130ea6133a6fec5ff18631c1c77442278dd21164289861b0c461b7c36c804f044d216e42d8dfd0e7e23ec39f85eb09a23a3461885b113ed3a3639f85eb0b6227b250cc0fd0bb523ee1e5819511f5216e2b28d2110b63b0c77f9039024a3a3482b915b143140e639f90392096415e11e8930a0973a8c53a50398e7e3a8c62c502b8e723a8a773c1b50ef93b0e690856510b613447618c311dce0494268915b168a3d5c7528b3e9dcf1344618812509c2023c39f8ee720560f1479883e5193e061c0cb894d034e0c6c848502b9d462e0a773c73f068a1344773812506b20d54365866f05320acc15790a507f2404e0c38fdf87b20f0a773cea314dd3b0e2b28eff10b53a860928ee690b71384047885b1d422a1c7ef8aef0dce1ce48d68ec3152d3f7e39f8a8721a63db2750c73f10ca11d41808ea1152e3cc40cb831a9d4317c4734c1ef07fd216e750873f1efe216a542cf6d1509216e2688fdf09c2023c42d8a83152a1bf41e28e690daa1b5c2e5819706361ae433f866d222e1cca7efcf451fbd402e32791a49fbf2a0c761cec31bdd3f3619590389d431cfc7504f7f89a23d12750c4d11e8a3a82751c70519453a862688f5715be1c1c7728ae519470e7438c49b384e6406249ec23d06a51bfe37f90128ac7158c1aa47178b5a1c5a3ebc599165915963eb88210aca24f44ca89d51ce213447ab89d31366274440584e90a5e3f6a4d9c4d113aa3d5c4e98e711fc619fc323826121ca09cc4d98fcd134524f62b28e711a42134449e8a5117ae0254651880b09d214bc7ed8f2d182e307c37984ff086e1c4c7508fd5096e2e7a651cd210aca24f45288bd7012a2b1473884d1182208f415e84ff060210dc2208b9f1d42328c60f4ea18de23a1e3898595098924f675085651a4224f24c9c04f016524f62688e711326402c743893d1d463f8a49ec3c5127a3052743c4d11eae3f7c815823d1fc619fc74380951efd3a1e7388bd517b635cc74391b6a05739c460a8c0f16ce1b9c74384e9086210cc73a8d73201a2c827efc4d1149a3f7c52a500b95823f7c564499393261bc47ab900b1ba740ac04a84ff1ba610dc38987110b2a12dc2628b9aa0572f4c5ea823d1fc60d4c33f83330c8e09cc587500b9eae29345278fe30cfe191c7fb90e514413fde130827314223f361998fa29ba708f44f7cfe3057a19fc18086ba9327280c5568ac1012a17e47f1867f0d0e2b0c27f91a1086e1f3654f86bb0c8e0a0426445658fae208469087cd132615944e5898b13323a844f44999847a11144cc89f70c2a1b242fb856913de165482749998c2a1b246e985688acb3a8469087d710421f344c984d11332264c2688ff72016444c2b2883313da3d5c34c89e68acb271c7e689a10bf208f42b290118666410a805ce7109a2402c41989b513da3d5c3738e8713ce13a43818431086639d431f89a7201b19fc6f7500b9ce213444e689c71d0e3f8c7ab84e90cfe27242198d729fef13444c3898d1fbf1ce47a24999904239ec4cc4e8b847a3f8273dcc2b10663a2c8604c2b938e08f458cd2032182159c71f4999904230c44c349939ce213444be899b1326202c274852f1fb63d5c4cc499389a2266c4c989971067111484784ff05661302410c3cb10411f367508d2110663f7c2688e7b024a39c42688a43163202543e684ff086e10fc5de84c5185616547e34b1997da2fdc58c86e7068a1c1474384e91fd310c48de4a43948629ac222856d0a92296a73dc70b024a06747f48ff7012a13fc2228e7a9fef480c5f64fe9824a290c53584450ade166452d4fdf89a23a8477c48339d4220ca7edd1f50c8e09e435d4eed846647d2419c8331a423bb27c3c547030e172a776cdfd1f0e049439f8eed1f9b13447ab92031f832fc47528bea9f0f049439f84d11e8a29bc7ab8ea514d13bb604a8eed03593e0651f8ec59faa) (ReplayFast.packedGroup 6 0x22c00e90eaa263431c1dd510ba2164372894c08b019a033c1f990eaa23f022c0138ab4a23b17547bb51198bfa1a0433551158c8a18fc138869ca21b1234323510b81aa0aaa105c3cb156a06f40e08019041602ba87dc1df037943e632e8aa4a1eb2bb432e8aa6a1d70ef41df808d218d439e045808d077d43761e590c70062434e0c88ab4a19f1c8c30e50c786960d340184205840a070c079817e9f7b04d41e581c1156a3ef400c80aea173318c1848a74a15b0bb4155509d8d061bf43985099884a13a2848c27b0e31422e2fe868722323f62842c13520ff16a42be4827826a209a83ec70704e617fc3205061a0c216f2835c4d71ead159637a856493671c1c4d95061830e0ef22b8c6db0ae23eba3b4c5d50ed1412e0c38f72a073135c45682991f0a0eea818c119129140a61a29114a043191432085330921406e06c81ed1f553fde6f78b1e9b7f19dc6df4fd18dd219dc8e14fc1853229aa7c2c3d91e5d374e382834507960eec0da8dd28edf1a0c3b74f8181220ae279ac67708c6465a797c6830cd21b0c3994f2d8612408a77dc3d90ec138d60488e349df319748cd4ee78466187a772c3090d613b061198eaf8bfe187a752d11307ca3b9a750c2b506b139862a88e609d0f3a1c32b865d17793a1e62b865b17913a161258f6a9c8308f47204e7b8cee186a737c5ab1f09387633a90b49bc329d46ecce8b1699374e1cf877c932f08f471f4001932e00026e1c2810c8d35ce59e83df16f9348659e8d199d16299a615c7070c0e1b92608c04d01ee02aa5f6c1871f552a3e36f86db151d2f5e301861a956b0f041de82f705552ace7b68a7893171b344c54a8f84ea1922535c3d9077d290e39286bc940b12ec25b84ab1e69262e1ab898b0c29280621b91a28e2b165438a49ef8aaa15d4879842500aa11ba4f4c65b0e212756301824b0c39272e69387129393180c126861c938f10dc71f499987361d824cbc73f2159262e21b81190af526261a283ef0775261e2d485769307456c7b681190b2a15da4bec301202d254e3388f2c920b1b9c1a287050dc91f863f082aa906f1d047e8482f868a0f0a415c6bb0c8e0a042664787860239a2275c5511809001e2a48c2680030004003872b0cea19cc275852f09da037401782ab0e46259c01680db011e20ac3c3819b1f56101435d482b805a08240054827840e070a403c2090be11f8630189048f9b159c3b8d0f506a5001e003873f0002259c77d8dd9011e13bc727801b01ea06e48e291bf01561b5c1e0895307791dae02b84708ecf1a1c37c87308ec309cc797468986620eea1c6c29905a9001e00080070719153e0d184fe8a2b08f46ed438d9df613aa19cc6d10da618fa113cee91cdd076e862800b8336076c1df40018002089c33986710cea1cac415800b06722f5c4ea8a51012a304411e82bb05321dac0c388068673002c11386750ce620ac00083390ce227442688fe3071a1a1c4e9438d8ce2274433a8985047a13447f1867f1fc234844d143398672002c11380010ce21c8c268838d0a9e08f428a867317b608f433987231d463f84587454f8ce639c433886750e56134452a908f1fc6346414c867f1ae6191c69086e104c228441dd83330dfa38721c6cc151eae1d8460743398016000411386730ce219d419c838c8a2b02544f74339867239c426886f10e2219346e9438d8cea19c433983391ce213447f18d190cfe191c7fb836d14410ce673884d1149a1bc47ab8dd28017089c33a8673105600045018aad132a02543388ac1158a19cc5568e7109a23f8c33f868709fe2b0c21b84410f99000611386730ce219d4268882b0002002c4f4899b131626644e5400b8ce619c433a800b1df2049490181251485002e5f68ae114d6025409284e503590006268838d0a9e20cc11386710cea19cc415800106720e3439184d11eae279c005876113d9002e2688e7a8003153c19c838d044e19d4339882b001600043958095024a3a4426890a5030e13f40d685cb0ed6071c0778431053206d441b84e9104e0ae415d81450a2a47b46e1454f871a0ce411386750ce620ac2a786710ce6271c268868918562734345c5b1209d1a2675789c88a9f0ce41c682270ce619c43919057024a13447ab8ee51f8115363668356871b0ce41c6854d0a9e13442228fe3211e1a2c26084ff09f6090489280e50ecd153e1c6854d1dae0ce22a6c38d044e19d4339882b067219c4395872313060494268908f05321dac0c381a703de04947c085ef0b62291a1c6c2270cea19cc4158339071a19c43918987024a3a847528a6e871b000433a84d1071a1a242a68f5713111536222867509a2049427f8093088a3f8c847868b0d0e20bc260856d047244942a6854f20351a2633986751d5e29021c6c6710cea3d5c5344339844e19d4339882b1ce219c439584d1071a1dc43f0897d106613443f0833909a23f8c33f836d86521aea19cc673000213445478fe30cfe1a2c344864704c20ce455d8eff155e235c54e433987be3db47d183f923120db42cc83390bb525f65598997012a25f4500869915c9280637e84ff086e10fc7438aa292fb2a546f7867f100e061c32381b50ed51f864be88330fc125f633986711d811f863388f5715bd1dc61c682270ce619c426887e10ee229ec4198a828ee30e3411386750ce620ac26887711066)))) (q (q (q (ReplayFast.packedGroup 6 0xaa414c929d04023e040df42bb8796447c56d873f0ce6475c47d8a810e7e19cc8eb809f057613ac56b8b3918092b5e15d89398796418215dc0910e7e0f2c533893915ba2b5c11e83c105320aea59cc6730ad210dc7bf48fb8ce61cfc1e5819511f6008455a4adb87962b6c5308b3b09d62ce48308c3a96731a0c3b48a5f16722dd259dc3cb184e313c37d86830e660f6494a4b39a4a215a43078dda966f1a0c3208c6096571bec37e8b3295b7301461086fb14c230342ea921495af063c0d88f8912cd2a06339850f000214b472748fb8796065447d83bd07823ea42ee85df225929861e58195077a0f0414c82f7253a177c7474a4b875a1052511c6830ed1219e381886694270fc494e41ff83fe083c402c73b0b5b16c42f941ff83fe16b41e5863114461c144028a1294470f2c318886714272b5c8308baa8c63418460045ad8796327c0ff86310b5a288c3828a13100b152c39d83cb100a2a042e981e12206061c2de4a238796327c0ff85ad0c62219c509cad720c22eb22d6c6310b6a1cec1e58c9f116e292c37787030e0a0264341876914c2288c5168a130b5a201454083df03c23ccc73685e094c31cec9488ba9165e2dc440283df2499292e31888b70b6a1b9c1e59141030e219c341908d0ed22d5451692471bb6183c6a048678e7616b47d746318796327c3189061180518c631887030d061da4524929117fd18c639d86830ed229246ed86591f5e16b45cb41ff8796327c0ff820f07d245cc37787031502219c5da8c231896311432c847d0bee18c2433c8671496311c8058bb69497292c5308a2f0c964692540c73b0b5a17ca525c6832522376c32c83ad016a2eca433c8671495289606585e090cf302c9488699180d0fa61e58195077a0f9c1f4929c83ff0f2c64f873b1fee07fc3828dd307b20fbc1f8929d16ae219c61186fb0a921cd42b485d3088620145da486790ce295c3b78a6486770cec3a548678e7638f461286fb0a921cd42b485d3088620145db41ff8796327c70081ff10ce1c0c5128a811672312c8ff8c4495030f2c8458b36944b2dec5bc8a2525222dda433c3cb1c0207fc64f8b5710ce298c59c8c4b142b0f7c71e48678796327c70081ff16ae3fdc4338a151d1637bc3418a64942b285459d823d0d064942433c3cb15b62cac540854910cd2b6e1e58c9f16ae2b6c3628549184a0f7c4004adb8796327c2b58119220e487c56d51078796441a5abc73b16f62de451286831bb619647d785ad16ad3fde1e58e01193e3fdc6e983d907de0fc494e8c0b149638f45b2529d8796447c0ca8ab51f52008406f84e10bba1f9a7fbc1ff18163fdc6044bd188862e525cccc0914962f445cc823d088238fa94dc1730be54a6660f916717ed496e92d8c2695632ac455f52978ad238fc60f529587764a4e14c923e89d7152c27552918c961a046ed528f8bfa19aa946cf6d16594a2e21b84caa46305049184a51958a2c947458a5086371d0418d8414a513196c54652878b2a3db2830c5d520c14a1636f85572041087e302821ea50704d44e3c9c70af94a0633984570a1541862a88e4b07b24182903c607240d49fe6158030a4fb15dc2ab910aa4f73dac93cc4510af549863419260a4ef0e5442dc74110b549d61cd8292a4e708f4938c35906a6046436592450af5262e11e85470d92262a885c24904aa0e44885526f84920954018526d8e0e09cc302848d0c8949ae1f982ff05f6191a934c3ab217d499e260823d15b949963398512a4c742c459651dd86de0fe413091dca4c3195c6ed4dd99bb22bba92fce8b1635376e6ed86af055e48fa09ec13d04aa0d8a2c7c2d90b1d3dfe7bf850aa4bb08f471f856706b1496e73b8be8a4b319cc8e1525787b2392a92ac18724a715449145251a48e3f8a433c3a706be219c38e50d3879600ac869521d8796487280dc1950796138c80d90c6a49f0ccc816524d8ba61cd2925c3d9030e0cc41de483389ae20ca924c3a70e39491e2688309057a024471f84370a19491621b8614a4871a0c91f52418bf21b3a64fc673193d349e6938734a27f44fc55a4e8f832a3a3c2e6422d832a08b42e6501b826202940e041ff832a0f2c88f910303fe406c2e685078a0e06fa6f8cdf10b7948fe2fc866aa47b056c0b081bca477115c8425151832a454256bc4431a812ac656b8acb1cee2ac28a0cab5078200ac017855f228148e62228d4090cf0464433432582320c9291bc257246b0e947c7523387b20a64038523187220d7a917c33f01f30e9407c522d874603e2915c2570c3d48a62ea85bca2170f2c19f911f0062442c06a83f300e1489e1d690bea44b01440e052238e461d127fbcb650d063fda910d18d0c352cde6238b3716ee487e3418deea43b440c06381df2331440e1e091030779486e37c8ba8a4330c24357521788c2187a84dc179213503061838303018148563418730a4270fcc7d552118a5a13a27d0c43f1f41482e1ec8fcaa4133db454445638ac645ea903c26d0c89481610d87490f4a0a7a8fcc225215947c627a86b0a39f19c48fa51c98ce2188a8e2cdf11ee547060de81c101ea02ba8dec54b1ee546e634186aca36f0064017846ca36b012c14851a18e261b142b451218dd217fc890519b84b2188a8cac4530c41463e37b86f31645256e33b80a512b545be19986f706dd44de066901aa267) (ReplayFast.packedGroup 6 0x3e2c2f645038be617ac0db8f8b0a19081632d8657146d06be0ca85ce8047008c3ec820921ad027e56c906115a1008e1028345035e07fc1e5809f12de2d5c0ff8205068a027c4b781af00461f641e585031672271c1e58023035e027c102834503fe25bc2818b390f2d25be1e58555032a2ad40178b7a813f06bc01187d903fe027c53a8aef127b08f41ac83530ae3046436592450af9027e0ff8205068a15c41e5911f035e1f6409a923b041215dc2be81bd038625bc2ab843708ca063c04f90dd0bda178406e832f04d60e6c14782331c7d15c61e581950efe0ef455a83c11f522dc42ee80212259140e5788add20722aea102c1ff0dd60f2c01187d9035e140c33e872d16260814371833114ae15dc8aa8b98840b07fc01187d9035e140c10483cb026a3ef42be81c3021e08148a345038412140c589813521e62cec5bb85ed0ba624f453b909d1439140e1e586e30aea3f3c71084511bc644a486341af8fb207fc37583cb1c021cec33e85710dc60d2c1a685770aea38842288503045217ac2f98b71035e173c2f045718e761f648d381ff0e761f6456585f3035e15dc2b8857c976b1be461a4b9995aa2b742ea8ad515ba40f455d4b7b8efe2de688085ce927b24f41998b3314462d3a5bbca9b15aa2a2c69f8adc96cb29c411e8aea967308f452f906114cd2cde5788a0b045a2aaa58fc50b015d25be4bb896f107a08b44704b139bb229d2565c3cb220644dc10085f0950f08242f947d98b4e07fa2dbc4230929050657886591555008e0ff83cb067e05041af83a1004504f63278c60804707fc09e83cb067e05041af83910dd60f2c19f814106c63e6c0ca818f06be434c88f83a704f6442c01185570af63fcc21187090c8e1a4c34a85e1215e259a09ec33f079607fc0a0835f072216dc38b833f079605041b18f9b031e17a409e81c3009e092405780c907e60aac0384717867e0f2c0a083631f36063c1af90d324f916de1e586eb0e5a19f409ec33f079605041b18f9b031e0d7c869911f027a16dc011910a8b6f092493d926e87d31d0c10783cb07d1141e1d090be8753478454341ffa18207fa18dd26f06b907fe1e581ff0dc61b5c19f83450e2e141c39f92590e5a1f641d4831b0b6e2b2c5fb923918992b2e1078acb16252b6e2228bd0959735042228443172a24e62d790d6863706542e7912b06350ea64898c1f15922ca42fc831b181a3014275924e86373acc107873f0796065486585df0bba0ea418d47d98dae0f2c39f872d24b20d1419f87d912722b2c6f085f91626152c56d901114392c4e533895917d12b6e6a0844524bd16de55d923915b9141e0ff8717068a0cfc36b83310796141c33e872d14ae16dc5658d210a9635042228bf7163617e48214acb95762bbc505883315b9295e3a183450dc60f2c0ca90cb0b9e177c2ee85e7011e13a40df92130036032405745b7983e2ca46108c0d0bf2410c3418fe30b6e427249cca5512722b22283c345067e1b5c19886e30796295c10787430e5a2b2c589850715b629d461c823d0a924a5c221903f17952b6e2fc8b2b15b613ac36745078796065428385ce96270cc449e8a5495972b245778ad5151617e48ed4a57868a0cfc1988a5715962c442fc8c39189a2d3469f8b88962334842758b2b0d9d2b2e1a286e30796065486585cf0bbe2ac6047921301aa406a52bca9b15de2bc490f8a8a92733a2c594490595ba2bbc56a8a8b09d617e481647d9868a1b8c1e581952196173c2ef808f2426032410491988e2f1b74318c73b0e890aee7458afe845f29dc11e8af0845b19643418dda8417174c2f541ff83fe0aec116822f041618c461c8e7717ed18c63a1820f0bf248b4318923924ce299a318c3cb17d22f9455d84eb249e2c6c1f4c3e523650ea684d85f2841707fc15d822d0e86083c1e58195041508be0ff82bb045a307c5ed822f030e065460684eb1ee508be3a1820f0796082e55a83c1041606fc00c913925361052116c3cb075208b492d923920c22f92116c3cb032a0fa4881822f0e7e0f2c0ca8ab5003247041e081b5005e08b410485dd0be613a40ae81730b9e1b6c1c5422f875208bc61c8549253108be1e58195078206d414c8ab5045e00bc11685dd09d2173c36d923f0cfe1a1c59b43e981b6177c3ec87e687530f2c60283a920c230321d4cc1f14aa0f2c0ca8ab50782006414c81b5238248fc34386831836308439f83a91592082474585f3165205740b98ec287531cfc1e583bd1f361bb41ae872d0722487215dc3cb1c0219f415d820f244d0aee1e582bb032a0ea41f4863120c248e45f043e997ce308c73b8c0887530aec0ca81870796380433e83a907d224e44829239147a2abc11e8d411fc2110c5888717171d24165e78a49157a08f48e247178e0a1c5a1f4c3e917f6295c5ee895915950fa62fc873b07d23a8c2a486fb156200ec8b38b1287d31cec1e58e0116ca2afc7518b1f173247842e98efe85770f2c70083bd156a0f0490e822f1ee224120ffc1ff0576083c1f48b3912ce2dc42f085350e8619cc8714b718796063c89b4b3985760fa41e58b3916af30e48308c4c96730aec3a1820f167224e461d8c05116e40fc5d74b3987d2303456dcc27189e152445b8569177210dc56bc07d150316bc26742bb87960aec61c8b8920c2313447d90b914ea0f2c0ca8ab50782)) (q (ReplayFast.packedGroup 6 0x15c12f5101875e443a837c3a704ae433c1ae872b0e4a41bc30e50cf8dba1b84867871888530e9421450e3900a00c4094835ea1bb0f1c1b147898e7e1e22869c2570bfe0d74868c72b0c3910a6338825713aa3de430e836108520154094803088671b7c2e585cf086648425dbc6ed176d3e4e40083d91f2540561948741202942e634c83ad0732419e7b3828e9f5b17e47d686129e0b015c59d4ecf9d9e0dac782505381d201ba0a6c7bb1f2205323d7c7af1bc5410e1198290a073065410cc3cb0779003e2938219001d40b609a8986a03b19fc8f7501b89463cfa805c3ab03053fde22e84ce9f7b1b8436c838a9f5b48fc1198299059d08362ff806900ce08327c9c301081d3e1e338845d232d23c61e788f09f0302a483d436587aa0d92283c3cd0a0d3dfe33c891a90c319dc430426383da098a01ec0e3007916fe39d85be939319e44e44b57878e2d5a651c7050e76328a7b8c7432039003e3178f93001d00e625a803900dd3a8675083fe9ebf094c8fa495587a625527adc61b13aa46327a8c3d30e593d3602a846c9e670a941df4eff8b4e15da779c2f322691f762d387dc9db73e1c35b4eab81b2036c34e4e9b8112023c2884e8f8116023c2e74dbd9ebe3d342578dbc871f0e2413d838e9cdb053c1c54e4f86321a5435d4e418ce2119c8cd48378ce220da710c3cb0116023406680cf20d244ca6f9c5ff1bc31c1c139902081e703cc0574ddb8c02115430d4dd982ee070a5e8cbd116d9375e311861d0c0211b26e9c7250d8136a633884692335327e301824b04d60d1c1184c4b870a09e430e86e10db20e22622c603049609ac1184c23915e19544504b138de22c4a604c17302e20a52603c67123ea17fc1398bff04b2414a5ffc7070c892fee33886e917692f9e08681c097c3180c5bc4bdd806206448754bd196be165c5ba4bb7867a448a116c22d0b3216745aa4bb5879643625ccc135230d2dee045808d07812de6338861c96ef471c35d47658eca3b6c6f982b51d552cee0478b3a96c707b41de41b38db640820c9c19303652d5e19f835e967710940184b378ce21ada595c6df0b9d28960638a2496271bec5da4b1185fe1a82558c6fd21a129ce271850a845315740c98b790b92172c27481930451001e27580071819298e0c8811702c606f2530c7070d661b9252dc42310091dee3bd817c82270e2c08986e494a33d446e08f5a9413129c25f8d8891f71874370835c900b0d041a180308d670d1c359471783d6060a359c3490061140e7b58031025a15da26fc0a90a1d0d96099836487cf1b8c1c343a99e0a3bcc1fb8e9a864b05540c042bb8de22caa106c7030c89081629c86b2836715742e541b184a60b5204fc3e720cd0126011859514ae008c2ca83cb03660d1488f82bb00921cfc33985f30bd6083410081ff03622ad40108f888093008c2ca809f0a06081450480230b2a06cc102809f0a0601247228c631c4a2bbc09a857d086e47ac53a4205804616540d9809f0a060c94011859503660aec1a283cb040a391426f43258b2a3f54291870704e604d49428576840b08140118595013e140c0d98325166e08f494143258752008a102c09f03660f2c1a29230813f008c2ca81b305760d141e58049064a1c5c1028b57120a082481f90770e462dc42f0852d0a1610dc4028599013e390461b4805983a3904562471794c6418452d4325804606cc024859505760c9438b82090bda174c4028599123a2972402c91d14a51c5e38b859924ba49845694717841216549308c030b362e8483b807d16e2178428ac53109990c9601181b30b2a0aec1a283cb064a0ea426fcb3b20c2297a1d4c5951c890c960d98023040a0c9215dc34505750c96024834507960c941d48b3b0a2a2cda1d4c34514c10c962ca834507960aec5ab8595068a0aec1e58b3b09d60ea4104903f0bda1c8c2e98b710bc2420429681870a160c940de43a99842288c60242bb879606541e08ab5100a0aa494e42058046165472281b3804616541e581b30e7e19cc92c85f30bd61b5c10088fb220606c40ffc50f1c9e137c7c541b3804616540ff81b30a060ea41028a350b36296a102c2050b2a0aea1d4c0230b2a07fc0d987170a060ea4504ce871fa928062cd8ad08753165428183a91faa3a2c32d865716150ea62ca8e5f057704d4500857c836707fc011922f03660aec1d491ab14e50ea62fc820907521bc45048a510b2a2474532c5d30bd929465328da9143528268d58a08875346ac52942bb8b2a2ac20d9d22f03fe008c10481b314a216741d482bb154e27a62e9907687533a2c8d58b4a85770ea454b41b383660aec930859d24ba2aa215dc6f10576397c7ea42bb93d20aea0d9c5951562082481f872320ee2dc41e5914d0bc2037429692130a1e043c0d988a8920b375c5cf859b180108b65a9859b16c507fe011922f03fe2c4c1168a2714ee487c50e422d962616544828503166e3a2c5a7822d1619145628a9061187619645d749058b2a2ac458985f9079624146908b1106620ccc8308b32920b2b5456e890506624182558c3cb032a201488186e3156206ba402c3cb226e08042f64503a20a140a0ffc2091009008e01181ff16731d0c1078acb8b4e17ca52bc7431f59008e8608022938f043c0de47d98c9a195c574450388ae3f3c2be85570a061c8c289850b036e) (ReplayFast.packedGroup 6 0x36820a6c631083a147c00e8625019a0094045814d03a6126c0e7848483a70074014801503a611ba0e7c7bd1fca073a0e9c0d1019e033401281550702191c716869c839f05540c5c367070209a46a185b91ae1053620e851f019a00a4012801509b61f0c8018799090a126c255815508e20d9c1c0915704d235bc2d5893a81cb1894318808f011200a400a808b1a5e341c69e8d370b7214940e9841d01ca136c3e187c520063fc42448485031615fc24d84a11a4a34ec699857308e103960478d370112341c27a8d38803b1894318808f011201fc046808b1abe489c8a481cf029a392400e8d071a6234f469b82e30a4a107469c806101ca40120a6cda501c3023c046808b0b9e1b8c1e1401da44e00748a481cf03aa1894030808f011201fc046808b029a36cc68f8d4f1afa147c17181d70f6e400c3c18ff5031203840d18d5702da34aa0ebc08f1b66107428f8029002a12242428583093612846de8da10b5611c20a6c1d50e0618940478029002a02342928589029a35ec17181d70912121c20c849b1b3a169423841d7811e02346bd80891a361494030807f0f6e400c8048ff5224a038c6b082851b01053631280890116075c3db87831a2e053468481050b81345e046808b1a8a04146ad414d8c4a075c801852503aa018403f808b05c605347fa80e51a99073e0478d970112345c3818029002a219c2d284710c86364c28684f7117505360e781050b1205340eb401d8e0600a400e801501161c6439290eaa44f1c0c1ce90ee9abf489c1cd9227113a0eac45c83df074a21dc1998e33074a357c81a910aa44f489c38390eea44f22746c2920f117136161ef8d84a41f02340458d78a1df09cc32286e1070d40d6046808b07920efa6d7c8b912f6033c0618015004e0cbc41f825f22160c246ae4d79878a0efa6bbc08d01160f1c8774d5b811a022c6a28d311afa075c81a85c09a2334446ad82b51aed18c690786311af225ca6d2c0d1019a17826bcc08d1af2023c6d286651b5e254406880cf0d3a38b489c88f52472238c2208d9a8c631c0c318520fa41e49141d79226a48b2544327864b11c644e44bd52398052005447a847309ae48c68ab893aa27300a400a8e2d099a44e42645227a44e48b639d8718a44f034406780270e0a1a8413b8d699b5e18a46b4520f92ca0ebc6c4504f81a2033c34e904f0d413f2633b8fc890bb1c94395885c90c3118c9078860a43b0f2490e82a7226129ce2288a72a43b00c40cc90eaa42b13842ee85c8818b19e423480c4a4270b548f5c0f701594776301824d10c1476e1e9824f059d45de32c917699670cdc08d83549433321450c8cfe897b12f45644165895212d40b24caf8e421c9c360416582ca33d250cc4a919e91fde3ec8adf0ca22b8a25ec44515750a0e07580e919b507de3658352833f083c2f7416599e2015c8d940358fee067c01a807703ee46cc37586e908e21094674828b02ea0a0c0b28cf519f6337c6598cc7195a021c28f82db143107de3fb81f719e212c467f41f78fee33c401a86eb0ace2e5a0cfc035033e07dc25e8caf0dd61bb45cb8aa1041204944de4caf8b2a167e39085f283ef1fdc67f419f8fee321201ac59f00fa04642ca8185073605fc3fb8cb3006a067c0878cae838f1414239403589361fdc03e8c85006a01cc3ad878d0fee32cc64281190b2a06141cd817f021e32bc0e381f693bf1ba437386ed15ca04944f6459f80fa16542cf84ce807303ac01c459f841201f424d87f7190a00d4039875b0f22167c21b87f70dd2476c4ed91a313bd476e37486ed024a2b348d18ad0a3af1c842f551c7842a49a28e2c04b200146ce37486eb2001436e5cd865717413e2619986fd07be3f8411991dc932f193460c47f78dce1bac37687f715aa3014092899713c5300624784cc932f16543908a868fef165439086ed132e16743fb8aa1024a2a1c4de47f78e421fdc81f86e9132e1bb46008657159a082409289da98032b4c104812513c11fde2ca8abd0dd21c84375872700fa08241098203150217ac26687f71f12108c00a8e2d08e52af62ca90d6932f165437487210dd61c9c3768bfd157a195c32d8c03172e210c36083211802265c5244fad8e421c9c7834ef39de61ada783d04921b6435a42ac721042617ca3fbc6eb0dda23dc3fb812510a9396e7688e5b06d63c1a42dc3a110b517161808fac89df10c42e284eea34f0a9c7cb51a584a619e430e514188c615d2779c5351de52d8e0f38b62a27311cc2d1846ea26f0cd41aa51358e5606fa899c02f004e008400c83cb226138ae2aa8345033238aa895c6eb0e5903ce2d3857c808b0114079512980aa15d288fc6830cd53d7e33c8f5e9d9314d48724dd19d92447c6e84faf8cee188a781c39120d93b260d28dd09c733c0c3158ec887cf1b6c1f34e3184e60a3a2d2c73b0b4a3eba6e4cdc91c62068471c4dd19bba067c6e8511f8346399a885c951107e08f443b50e585fe1a72742c3d1037d291620e851f0909290637b86f5160128fe1708010947b19e430d4a3b8a5610ac24c481f884a484235ac67121c9004635a8010861f03a4187806e903b440452390c1147a440452385991476166c5148595103a207c8858a450cae194451f8a410bfe1174870861f1f4a04e4742510b80fa1cfc86b8a810bd6133410182130a62037c7279050a20f))) (q (q (ReplayFast.packedGroup 6 0x22c74786e303f6483a0ebc97312f61a0c44e8def11710396190885d080900766bb81d70512075c00e806b002a009c072870704e6474c12f927481cb03944b280e512e60b140ebc0e503ae22e41bc897b10ee2274044808d090e0f7c1fc8309107e3bbc16644879172033c0618301065e0df671d903486f303941bc832103ae22e406780cd06fa0f2c409848707e620fc0478089011a022c1e186e31d1e24ec4b98e2d11ea025426b8e18890f0f7c44e437981ca075c45c889d07be03941be81d70792227406780cd07e621dc41f8eef06f11016044808d1cc90df604681d7019e033404583f3077d075e00e80e5113a01ac00a8027241e0eac1ec81d7080a0a5c1be915d04be1ad433f8fd286fb0eac00e806b241e03940eb8405052e08cc0678027052a09dc1e280d1002a0234045837d04be0f042ff848686fb25ec00e806b011202340e782d30cf625444b988f50cb2130447189150b5213320ebc3c5217e25ec90783d9113a033c066808d011607ec37e86dd0dc234743998e1b12c903960eb83af019e0334046808b01ca0fcc1e183bf0dba0b2e392871884fb12bc16541d7819e0334046808b073245cc90786dd03f5039638281d70e310076072801d1d46075e39281b1868a2dea00ec01d0362073c41f837d117209f40eb896512e606c407280d1011a022c417834516220f04395868708060534184897a84fb0df445c801d0362073c41f81d712ca25cc06880cf01120234244869b12f61a041848ee11c12360c159827d1d71122600e81b103ae0394338840381a20234045882f068a2c4452183c086fb03940458f30836303940458f31003a03940d881d712e62594162c08d011620bc1ec91428363033c0618089011a3a8c81587230e4a06c41974289811a022c1a28f9683af03946fe801c81cb007406880cf051203940eb82870502473c16241d78bfe46941be80cf01860cbc0eb91cf04f212221bec5ff01a2033c066808d0116483c0fd86dd06524452162c69d0c8d075e06780c3065e473c142837d113a361445c40e5803a030c067858d051203941978671011a022c20181d707861ce436e86e10589100e067858301cb00741448525011a022c907840301ca0f022c6c01d0b13023404585888a4b023404585250b1346943708f968a4b0a1c14580cf0186149419786710c3a1b8406780cd011a022c1f983c28a4b0234045920f08060ca41ec83c1219e259468e897a8513033c066808d01160a241ec85250b1207ec36e917312e6450c4b24589819e160e06683f281cb039436e917312c91496144801d01a2033c066808d011617fc1f981fb0dba445426dc6711d11122606780cd011a022c0e981fa890f1b7488a43819a220e0468682af1a250e0615882b31ab90a2614481d783ae0072144c01d0512483c1c0837d01ca22ba1c0c01d05120344067837d0d4203941c087390ce21ae2072c0cf01a21a84013827701ca35a21c0c0cf01a21a844ae889312ae1a0c1ef8d9886fb03440678db70d3a19c439c837c81cb18ac072437d8bfe1c0c322909123e90a2614481d686f3022404687648513023404583c3077e1b74370872b0e4a1c64144861c83af2274046808b03ae0f0c1df86e121a1075e11982571fc221da0e7c089011a457a0a6cec70c563bf200ec01d039e44044a8814d12ca01f4471865912f6075c06780cd07e609a61e291c683af023444e8089241e22e41ef81d7050209f41668765107d075e806864683a71b7434b41cf994602340458973039e20bc1fa8951019e03340478089002a0234013808b20d235dc1a2881316f63e5c395883f2216097c0e9850f11e9074e0478089012a37ac26084d7246224520e7c08b1e6222e20a6c64f00fa238a00ec14d003a02340458d7722260d145bd8f970e4a073c0e98ea312a1074e0a6864f1d4636bc89c88e2839f0d145bd87251d4625920a6c01d0c62033c066814d01ca18ac49f89651126073c8b983f2839f35dc43190351d1620c20c5c0cf01a21a82072c0cf01a21a84067802704ee023c6b5808d01ca35d43138956829b1b7406780cd011a022c0fd83c281cb35943328d74803b033c066808d0116007407286dd0e0e07ea072c01d019e0334046808b01ca062c0e7863f0dc205320e7c0e501a2033c34e418b81a2033c8f340e581ca00741ec8631019e0334046808b03161b840fd902b125216342c487348317062c6d280e5003a18c40668015004e19140e7837d24d645746bb86992216097c49485891ac5073e0468645003a033c066808b0299062e00e80cf019a023c046808b0b9e1b6c36f86e30c8a053613981fa81cb00743128631011e02240148015011603940a68d071a6e36942da91570b9e1b6c36f863f031634cc23891391d91062e20e851f094213dc7fc8484829b007406880cd011e009404581550bc20e045958bfe81cb0074047808d011603946a28d7b1a6235f42dc818a81cb039400e80cd004a05340aa808f06f2362a0a6c01d0316034406780cd004a053426b81550e0e0de41c086470d3a3f0c4b9418b819a00940aa80d1019e023c045870706f20e043238bff0d3a1b7c2e88fc312750536318841d0a3e007431280cd004a05340c584db0f86400c3cc8485094205541b3838104d2359a0c5c41d0a3e18940668025011605540c5879f0f7e12142508d470b72) (ReplayFast.packedGroup 6 0x1efe3e283ab08f63acc46c80e10c6222ec26b881b0f7e1fba3e2c1a50c62038400e865d0f8a22d41d587f91d6620323fcc96b11e6135c41c87bf811e022404a8e0e834b35dc31880e1003a023c04481a5023204d43fa87bf0cba21c4479896b1072203426b8095139612ec71147f588f61fd23dfc1a5026a04641fa8d770c62038406780c3011e0224046832f0f7e21c4479896b1072203426b80951c0a37e415783588f7f007407086510f7e205440d883106b2117476047bf8c620c243d0808d01160d5471e83311fbd1e86047808910d2213c3f584d7012a38120d2c089011616343fa87a1034a06ec0f787bf062223723dfc7bf003906962c687f5003a0694406865d0fdd1fd600e87c511ba19447af88d28f8b007432a865d1ebe25720d2c0e10b1a007431887a1034a1efe32e85651245069646e8309117623641ff84d703de06923d0c01d1072197440d847b80fa11ea070cd7701c1075e2e987c482af0e4c44840e18112009400a808b01c2055c0eb81450d2f0f2c0df45c18f7e214a1bcc01d06f2233c32a893e83af038408c801d22ae21640eb892b0cb61934463892f00fa0d541998359111208cc1cd81fb84e60a4a0ebd15701c2046442c81d7129219c48ab801d239e188c497845d03f5075e8ab801d011a022c2e089350cba1944463892f0b5211742ff8fa50c361b8c34b415781c2046400e8025002a05bc0ab81d7041205148ab88590b8224d432e8651118e24bc22e8fa522b63dd444441d78412038408c8025002a05148a791570f42075c3d6c6750f59075e3fd88e903de46bc41440e183ae038400e47c5a03a1aea070c08b011e17342e9920b01c11f0e00e865b0cba252a3b2c01d11ba195c46746978e560f020ebc1d710b21a5c71687648f4300740478631250224ac32d88c68ecb1d940eb88590d2e0344066873f0b4e17842f5476591d2075c42c81ef11f21d943fd87a10cce20a23d0c7fb024a456c14488888ecb08240eb469783de00742e089350cba1944463892f00fa36fc2ff88e9234a20a423d88f90cce08243fd4667812a34a223dc5a91fed075e00e80d10112023404581bb03ae21643fd8dc5034a11ec2e089350cba194449988c7125e199c34b8889105e439483e46978dee456c1998f6d024a1b3c2ca88f90a8e432223dc1d710b2007423d892b0cb6231c03e87c3114e43047c4859511120e6c0c2447b83ae216400e869708f6245c2cd858d118d11ee044808b03761fec2d3847a8d2f022404581bb0ff624cc3b288f883f7195446341d78112022c0dd801d03f61a5c3d087eb10d237140eb81a48f7f166442b4765824a1d923d0c089011606ec00e87a10f7e200c3e28eea839f0c840e747c5a2ae1fd42cc87f88f7f0074044808b22ae033401287bf1212240c3b286551dd637444618595073601f40aa817e8f7f007409290bb0eca1ef62cc891e8f430074044808b0376473c11987a1003a455c4048909157a39e23d0c089011606ec8ab87bd0eca04946e8839b1fc2221a34bc089011606ec8ab801d0d2e0224045915703f600746e281a50f7e1f14092812111fe196c32688c300fa1f0c68588a500e61d546e887a11fde0e6c7ff88871fc23a2c8b783db04720a7a3e2c01d10d2075e33281d68f870f1493441d78de2075a3dfc01d0f7e455c429894710ad1efe0fd9157003a1efc47f915b0cb6193444388c312060e6c139807d052a076c14947bf928e3b1448c41fba2ae022404581bb003a034406781fb0f6e1f0c32b885f0ffe1efc4a247c38112022c0dd80d1019e21c44b587bf101907ee8ab8089011606ec06880cf03f621c44b5880d12221efe6e281a5024a199440941fba2ae022404581bb003a0344067865103f61a6c40189571206218c6e281a50cca04946e541fb803a19742ff81fb11b203848d287c307b220d471e88b283f7455c00e865d0112022c0dd87bd034a371433287bf03f61f1406880cf0112022c452812510271a746e547c5a2ae0344044808b0f86230c09280e121ca372a3e1c3ab019a0094045807d02fa3cc40aa41fb811a212488981fa8f7f17fc8d2801d22ae1efc41188fd10491efe71e83d901c11ef68ab86978d2e1fd2318c6770c611ede00e89110cae23fa244c01d0912252c328893e8913122400e469791fa1fe223dc47b1b9106960478089011638dc34b8e6b034a37523cfc08901163a123ccc5a321ad1d9634b8dc501a2033c044808b0cca372c1ac8233239e1a8234bc08f0112022c71b8e2e8d0311744b191628c63118c74d45d1803a21c432b865d0ca2217c4268dbf10c5170600e89350cae24aa2c6c5a321c1160e33c88f083b7005401381da8a4b0074455865711691226326865712b90de600e865b0c9a234a1b6c01d1072195c41641db8642097a0d0c6730d6d007600e80d1005206842488867093106860d0837903b624ec74786e3218a2dea0edc1a106f20db404680cf019a00a401280150b6a38840ed4487824a371a1fec3c516f50de60d0867f1c5a23d44b989290df6075c23c893a83af023c04590d50b99068604681d72226075c4bd80d1019e03340618089011a022c45c897306f20f6434e90690d060a24409883f065e0c247048e7f03420ff2202c02909210de60eb808d011620ba162c4f51dc9075e49481d703f624ec72583d9241d07ee06780cd011a)) (q (ReplayFast.packedGroup 6 0x20762d987050e39206e0a883451b290c8e3a0867506450d8e30f86230dc21cac1b1481588ca15ea409c5ff242d203619e8393026e0d82404c3d70379200e30e872b20d90f4e1e9824f1e051ffe10990768ff747f41dd47f9811e019c17e8f3885830b047038ded055e37fa3fac7230e56103a3f8c3c508211fbe3a183d121991fae573865115d91fa63768f508fcb19e4310458186e216047da47c5886e13447c047c38b3239da3dfc9c702f91ef632d86168f6f1c8c2854523879644aa26fc67b09bd0e1e37086d9070d146e28d81d90fa10b061608edf05663ada160c2b505623ac2133c2670a460b045e645058a0a451a3bcc33f21b9078e25781e28ecb073489e463d8b6a178231bc6370c7a1b9234fd1cb036a0f0a292c1cd0a491a6e1a38a8f18550bae28e82eb1fe907760ee81eb0bd9178e312869e8b8309fc0be458983d205522a9c2fd0a661a6a2a0c6a90a81149628d8f7a89df072c16e87d089b33fcc893406f806e03ac03744998a5a13ba03cc079099d122633a832123b502fe05f8296839f0f240e7448398e60fdc63b442196da26dc0928a9a883310640f141c780a21ba437581c687fb01540a241c7884a071a0edc1db05a90df61be86290c5633da1beccc90c4e330a1b9c05123650db650c84a7097e31ea192c42508e10b860cb85e2839f3e5c0f283ba8377080c2f741b18e721de20d2c6fb243503869378360819b12a424e8da280ff12cc7a340259b7212bc7a4401d8bfa4562005c07f034a19c4068800b04ae0e94170400b801638b40d2400b834a007401281bb01a2033c0d8800b0d42033435d830107f20f7c43f86551125002e0d880e1003a06ec03f81a5004a2fec0e785b5240210dc0058815108e21343f5884f059b3db425d911a8363009403f80291be606ec0d2802501a2033c046808b0d421aec180836d019b308c00e4025834a01fc33880e10b6a0344014802500fa033416681b1068a1c942af91211db50b8647d91cf0e4a3b6a066c1bb034a033403f42cd88ba16a490084990995033606780cd07e601f433880d1004a0054046808b1aee1efc1e183bf0dba1b84392861b0c3a11740a290b3050a09e476d91d309860c92072c329216501fe0d282cd01ca35dc170807f06e6208c40a85890fd20de6104893886e70b8403f807d1aee007407082cd011e02241be886910a620cc427850d086e17047cf885685c3005401380e51aee097c00e80e1059a196c326808f011a0de440d884d1d1608f446c887f06a60d6471f839b04e60cd419b80411d4e3aa475d82e109b2004203fc015004e03946bb825f01c20694166808f00fa16a4940837307fa20543f4881d196620d426b908f1fc60b9403f808f0112022c1ac8deb034639ca03fc0e101ca0b3441a84d70bf21f9403f860f0472090414f87a5099a1d2423b855308410ff607081a5059a03946bb8373011e4a0400a802704be02241fe884f10d21fac04a84d709fe183c6f543fd80fa0df611e83530d96185421b8a8086e70694047928101ca0054045813507964702072c0e503490b360d280e5002a009c6bb825f10be06ec45582cd00fa0dcc7c4888e86e70e6c14b8301011a022c1b6c3f907b220ba166c01d119e159448c41bb84d206966bb81a50f861d9400e81bb0cae01f4244885f059a14941d5836d04c209cc447920f07b245ba1b6c015004e0ff2166c1a5003a06ec32b885f0f861d9403e8489019e030c00a802707ea0b341b6825f065e0c24148826104e6223c19986f71eda0ffc1aa859503de04647dc8372859b0224046848304660b34180837c89070234045835306623e5a0ddc1bb1aee21c20ddc1a50f861d944a5807d091206ec40685891222120c08c915b11320e6c13987a192920a4a2c4c01d024a3b12241c1a50f861d942d4807d09061494243c3ab042a0612241c1a50f861d942d4807d019a0094046808b0aee1b8c0bf81ef1fbe0fea0bfc18520ea05fa0ddc1a5129602240458483041206ea241c1a5003a046409a8ec50f6d0ff614a8293063a097a0d2c0e1034a16241fe848312d6135c41c8911011e022401280151aee1efc4388145101a0254243448381c20ff42c481a5019e030c046808b0906135c3de832f0f423e1441747a181c213c46bb87bf0f42007432887c51206224c40888028f8b16d400547a1902a212418487a08f7f0f2c8a6400b819e03340148025002a02340458e2107e6002c1e1872b066238cc8fa47bd9f0a483a2e8c2730529120e3df80e1034a242400e8483086e1ef46a044838bfe48ac8cb8eaf10d21cac1198fe1036222521fec01d07fa25ac47787bf0cba36fc46c43fd81120ff44798677090642f446e4483834a2444070801d0caa16744ae8d410bfe10dc73d43fd834a038400e865d0ca2120c3e28d7707fa174475986e11cf611643f788d28f8b120c00e808b1e62483c44083d90dee2002241c01d0cba16243e28651019e030c19787f1061235dc24147c5803a194432e87c510611fc645188af1b7e2282241c01d034a120c47288fd11cd120e00e80e10ba20ffc0f786510cba0694044808b0d2e0344067808f004a005404681450fde1a6c4818803024a120a3f7c5ff0fde36fc73d88c3086e36c22e8c5d1109d1fbe3f78dbf0fe11f1640e8dbf10351efe00e896b0ca2255a0d2c7f50f8a06943df847b1141) (q (ReplayFast.packedGroup 6 0x18c149801304ae21d41198301056e0a64010811906ae0ccc889889a8043000c1d581fc8027227c4658003065225dc18e83ab00ce018c149823300d2004c010894d04be0f343d7859500ca23842c58719122615242b58119017a0d7c0e9896080cb000c1d5806500c623ac0be81190276217448948eb842a000a3d7c7af113f437c00183ab113d236e1d183cd11a31d0c8b448cb8006019c03188ec90e319dc43848c58ce644aa0fec00300ca018c10a817c83f31d0c1e89006816f07f405b81f8917f16c444fc00300ca018c10a818290f71cfc39d484b879647ea069c3d92071020e04380831c99000e069839b01a6296c4258a5b000621ec45f8a5b000621ec4be889e90970e9442547e987ae1fa245fceef23e51fa6054867b05ad1ce61eb86791c011c662d989268b1716a409d8a06841b04cc5ab40d380c6034c2d780690999035e7678e5881ab1cfc3f440d381a6035406b806500ce0e141ec81ef07f6227a06bcde300ca018c2c5818301ae169c47540d78b2a377a06ac0d7000621ec0328063030208340698de30dee0354389420d823204ec8ad884a81af000c0698de3250e21ea06ac0d50b3a166c47b40d5918a166445f40d3a3c602d406a80d307e6227c00180d700d2019c43d88cb07be08344688a8081af01a403380d7000621ec46d83df0e722a0438c870311a338e446840d78d46035c001887b11a2192c54040d781ae035403480670e06479a3f4c6750fd12a3e39f86bc9503019c0328e5a913f227c52dc069149316bc7d94a43878e20a251fc055244928a62aa8f6e84230eac10840cd819a36ec80d8f4a940f018c032818088030e8c7d840cd880203346d64a018cee4832356c9350d59272e7438c591c4a318a4b4c08b12d1045e36a86d7022d271e51684791451266e33b91f480ff128403f496b9e823d3c24e8f5892bb0f241dd49578cea41224a0cf6b0af515e646e85788727023c4a0839292971b944a2c55d128925261048808928b156c018494188622eda28ec51d206507862f981e10bd51fee3fd83c2927f14bc2744817811a205a3b2c51701de1d947f6493589e619a2499c3c5077524be000876c925b166c2ce8a48925729dc68e8a708a8314742a0492994e229dc3258a6e810b021416c8ff492471c8c543491f8e7e2466360850f01ee01b248bc6dd0dc21902036c50f00da142a488c7250e5616bc783490d8b46430a484c4572185240e135829291ff0d2482248fb8b52441247cc3210e4a42ca3cac03d1ff61e52479c0910a2123c619090b284a3091c128803091df3e741fe41419cbe0502473c6e106924882472ce4313d50446088858891bb04ac09c803091b3439c7d540cd894e0332452c0e90f3908a6015822883671b7c0d940498c120122011c609004501be25f806e903b1b4c45247dd8e861f720cfc743033d0e7e1cf881c91a719ec3f445538c76154a461c6730a1521562d78854836f00a446140ad836e02b2467c3cb17b9044e1a48112918f169c7b84229802e08a20d9c55b0365230e00a8e20917719e476c48b5868e30aa459cf8d0a1d02fe05f82949163014c7df48af8f6e17ca2a2c4a70a89038e07191f69157171c7c548a78ce21a4c2478fda914b1b643708408914719dc22c850a914316647cf489d8c9a2f0a196c741065a42ca39dc6e922c916b6267905109990bf62ff91d30c7e0bf43f5427584ea08c22c6c58d15de0ebc2d6858d245a2bba2d6cad10b5a163457783af016916b6553858d15de1cec2d68aed0e060264573905b0d0a194c23e8f548f671ecc8318576912b11342ba48698b4e42a22c6c5ad1faa2bb487a86570b1a2b823f5c5350d391cee2d688950e762bbc5768743152e22741848a071faa2bb43f5865710d1227644a8743152e0fe42d688950e762bbc3a18a9707b222c41a28fd513661faa44cc6850d5922562d68aed0bd616542d785b1154e3be457748938cf642d2448c6e923d121a67af8ae08b5b06c457785ad154e280486041b18b6206c2432cc07240116b62d7873f0b5a17aa2c6d0c110ca21a45688599158a11742c69163027204ac7b5824b10591c5637590d88b5b16b42e9873f15a2243435b45ad8e7e224438a85ad15dd1c56568867115c2435c38a8aa70b4623f4562489183de19d45038673156e1cac2e98ad10df6224410a8a970e6a0f644588345077a061c0ca8ef11335224656881e10cea1cac2e9886915b217842a880dd1c960f645f685bc911f19e41e7831d1281217e42f8f67077522264438c610d0e318a443c6830d0a317a1c9c39321c604dc7e24881812a0af2438c7431259219e77986c090c70f2c0ca8ab490bf0bec13b485383ca0fca10ec21d147d1c6e1ae86dd0e35084610888528c2707dc309485d888615ba20cc061083121661c3864090af06545124853864e105234bc1ed0d2e14d40ca85e0909f1b841a48347231a45c2426c7391a9121260348a5a908f00ac01791b71f9211c241cc05520bd20d607a80b0809b06fc02681bc9067014c02781c081c30e9409d85770dc6155c2ac80e09063410458883ba8e9f0cf45db927e8a4f04240cd40ad81ea013405644099fce1252133c267081204f432d865518a504f62048c5b0c12102409e44198832149c3a7482da16e187a414c67321b11e8e3d18c3e904b155c6f048239eb6275485b918d2335) (ReplayFast.packedGroup 6 0xe6c2d7807d0016461c2aa90ff089a23741358293046649c20a0c1b30c9a195c0958c330a9216643858267027316bc4218568825704e417f819d03661c2c3b0839b04e61c1c1a4800b02560504376833d101a087c68441398ec20bfc0ce81b30cae196c09c812b175904e617f81b30cae196c0ce82730e0e002c1cd8349025623545d085a7104a3bfc2ba8139043e37842118bfe85ff1d840d986570cb60fac4f082ff17590fae0d9865b07d60bfc68688be87d706cc32b812b11c906ce0d98c2d00160fac57180e10f410fae38583ed04ce1acc0d983eb13d6122c5c08c41185a17542a885af11aa304c3a786db1f9e2fbc7bb8c568d6706cc61686b30f4323f460946b383660fb4385826700fa0e6c2d783eb13d6002c882918721fe2fbc22688dd04d60a5414983010466091c4408a6c825f04bc01843ed87da1a7e3a18397042a0bc21f6c1b3185a0fb45df45878b7a061c34f41b38ca206cc61483eb13ce1c2c1338587091708542d790c31f6641dc82e848b20a1161e3288b7f0e16099c00585af073601f43598adf11aa303c3a786db0aee161c8b1474f80fa0e6c2d7800b0e9e09ac861845f089a249c3bec8dd0aed1d3e14a8f450ef91ace07088fd181d161e08c844d11ba09ac3d044158a9215ac08c8b5685e30f943f841b38ec219741f581b3174e04ae09582f083671c1c32e83eb07da09cc1cd81b31762495c3be41b384e606cc32e89bf0016105455188d521822e6c2ca86eb21e622d473a88dc882b1c1c139839b06921bb4406874e87db0fb4178d26d04e61c1c005839b00fa0d242e8829304a20bc41978a250ffd0bc638382f087db0fac095d26d04e61c1c005839b0b5e01f42e8829302560d2454082510b0e06147be82f185e20bcc42c4349869239b2095c6eb0aaa461c09588b087d70fac385826707da30b4104839b0b5e01f40c28119026a251c60943ed8ca230a43288209073616bc03e8185023204d44a38c0e87d71acc61686f5001634441e883950e86083c208841507b20fac1f6832701be215c7238c409a231acc61682ff177f15945df46b38cba1acc68885af14ae0bfa688cb9b1a1b209443446b38ec21aca42bc5dd1bc91ace32e81b905ff0e6c10482730e0e002c93685af00fa06140c182930262049c0a886b3043e00c480c8bff0c82089417f848f20d2037c42b85ec8ec30f941ca87609a170f6414c895c9a132ffc7f38de0967709ac1248292901b09544064a379f9e2fba192c7e909be43a402b832490eb3f5459d88750b0234240a086571a163a2c51b4d0b8b023f5418e8b3b10ea34240a083330cae342c4638ba09a17050432b894313860eac0fc4d098cae2eb420088bf91fa436a43ac5812182231c3d7409f813e2a9a42ec3ab17d9160643a88bf22c2342442e81410666195c1ef86f70e2616045d64d0996b22a8c1ef83330dee3db42c08ba6917f22fc5ac885d1fa922fe6bb88751a123f5432b80e1117e436a684c3df177e23b471e8a309a0f1bf467b477b86861dea42dc3cd10b51f762e987dc99ef0fec0f78c2a9993169c39f85ee8f5f1ebc5cd4cc387f607bc39f8fcb0ba617ba61fc5d31a4d1dee10481c3024620a4022877b12cd30ae92685ee98470f5c05481be980f1cfc543487590ea2c125f6c74322d922fe45f90c090eb21d47ea4be78d062f2a5eec20903792ede34185c4967721d45824b2b97422d4c50a8a2a95c32b844dd4a2f8aaa49ca4ffc9ff145e15544c1431f954a3a2c51940e18b4e038207ac0f510510c4e189831f01bd2c465888b2b09ea13cc7054b2b9e1613e47074b119c223c7c27b8f0c93df27bc8a849cb9c7e272a577c26d23a1227e1eb889e95db249c1369020904b1b7c4124ae783ca43ea543c5a7150d2ade1938ab695c327142cc89bc92830eac3f740b181ee02c2001c0031281205e001881692d3000c4b4494b8006252a4a2c00312890e4e00183928af3000c2bc48b1800622c2128c00304a1237600188dc9223000c48848e78006239a433c00310cd2b6e0018fcc81c3000c070482d800620b2427c003109d211e0018846843f000c10f474f80061d3a26cc00309b12b660018f0495a3000c90e4a6180062982562c003216d2ade001903a954f000c8984a9d80063eb2214c0030851208e0018822919f000c4674a9780062cea04fc003013d140e0018502900b000c40246b380061aca540c00324dd296e00190c69487000c8754a0780063f224dcc003231925f6001919e8f73000c3dc4977800644b226ec00309b90c56001831492c3000c857494d8006419206fc00301bd00c60018030924f000c7b549138dda290a47bc123004523b619f83a512a91e1e7f0915b046604643f48787222123ae4498048913740ac58041ff91362f020dcc8fd174d03d63398df50be607fc07a81b900da006c7c548e189a2230a465c23d0c2522fe2cc8bac913f19ec05482d48b8b1714357489ba1622e9a43acb0b0cae2c3242ecb5d0cae2d7a426c8fd175120f633a884c8f5f16645d347198b2a35022c5c6e3035d0c6e5d18adb178107f65808aa1137a20445cb40698252019e001831a80cb2a745c681251371018e15380a900c6109c218907a80c7000c1e588cf00620edc5f340218006208486582a71289004e22885748007000c00983ad117e004e44f88cb00060c7441e83ab00ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18cc43a865b0cba2d0c30c8f6c8c67040437890c10afe186632d85d18b3616745fe457f8e7e1654134822d08f62bfc2b2c3df19ed11ee2ca859908f62c0223ac73f08e9122e1d286ed01f20f54099877a88f70f7c66143e7946e40521c4ca8d0cba2a621b4c3d711210cee47c88ba85fb28ac32a8a4e8593114c73d4053809e014c0e1426b852e0ddc148422188ba168c095415f82be194487c415f95521954574415384ae0bf2095c00b0656057c2ba4101820204ac23d81530cba1944080812b044211546f98ba90ca219740058bc306d2247471385d31766169c2aa87a10bd61c8c4ea4153820204ac23d815284c3168c8b1832b02bf155c2ac891e82a7054c0af8099020204ac005839b04c219545e48687044211a422a85b71e3a18ac769826b109d0886080812b0016088412c824b124e387a130c15302be30cc2b28bc48443002c30f86df0c02180c46e857a82af23f456741399a5a2b1a080c26102a604ac0af8101027219440ab8ac28273055c56341018256055c095826102be0404328865d04422b3c2cc8549027108865528157901a055a080c12b02a609840af83e70caa0e2408081530256098421b846102ae228456941578736002c12b82c8820304ac0a9826102ae2b4c2cc82610b1a054c569854902be352c09583e70caa0e24378836710a216342fe886b10de2ae42b586cf0cd615a40208221020210e419d41578016095c4068157025220b21c4c00b07122aa21f3c00b15d20e261c88257101a0b260ab880302522b12130c3e704c21974328812b0016057c3788c17173a0e6c16486791392469441188e70db2053c1c483ef87b22002164c3e704c219440af865d173a01f41cd8c170d06054c04c812b149e15fc2308459091616bc5b483091dea0fbc30c82c905263afc70b81b505663b8a1f7c07d0736002c411814f0306312c1f78f7c8aff194432e8ad717390f9e130815f0de20f9c84f8651073601f42d790c3086e1f8c76a811913ba08240c243e78ca21bc432e909f175109860a9815f01321bc409585d1183230746a98c030caa0e6c5d085af10a22f6479285fd20d6302c7ec87670afe3d5c1ec85d30c66134413083e70b9117460a9812b0016174432a90c10b322eb461b885117c641ac61287670ba60d148458e9111471cac41148519146116451d88508ba3054c378909f18650d8e3a18fa6869325142e4415f82a604ac005870704e641f48e990791d5614cc06f90e505e61c1c13991d30bfe002c1cd8349051e0e142e8891f02ce057c21183630c352ec612b8f0297230d1484549638cf23e5248fc259049600c2477c00b10cb47d44ea82590061213e49387a082df05bc2f5417fa3ea1c8c75785f302fe17c21b1c7230be50cae30f86df0ae90bf6005861f06c61804301812e82ff1fcc17e4153825619c439f817f1dd24124005884f18820cac33888230e0e473c4538273050a054c06f47a191ba3bfa350c5df0be10e2e00b84690716247a0bfc12b02fe19c46ed8da90016275449386f10d4242ac2bb46a1801623721c5cddb0dd2002c30d86df0db21e820bfc12b0e7e23c40958bfb10ca1cfc59b88ef0ce21b04142828704f20c04774822704b2258c41b86a101b60e2c0bf9170871704ac00586d906922b120a9c153071523be095873f216604ac3388bfb10ca089c4b1883706022fec338873f1db6036c3118dd7009605fe4778f9d218216541168e6902fd219638392010bfe09cc432845320412dde22e908495c7397407b8b7682a305441c2496393aa002c1c8833d04ae3de430e83610c0204bc7a645799bb6002c30d86df0c0615e248fc00b0c4618743fdc469158907fe2318963228106e60058ddb08c6280430d860311b906ce0d086731762247a095c7fb037206cc095839b0b4e301c3788c410fe21bac39f8e1d0e16206c32a8b91137e2e9c518809503fe15fc2f585f320b620d4706457f8c4e15fc398481b977e2eea3fdc1b90256301c09581b315c606e4628865b0c9a1bac39f800b0736169c07086f118822d6c4e08b93154a33dc1ec83451c3a28cc04a927321ee1b6c2ac85550532206c3fd4c518b4e1fc2623d185008a133a0dcc12b037206cc620c73f0b5e3ecc86190510a6217aa0dccc41188e19540dc8b9a988f06cc6208bbb181e30a42ce90b0988306cc326865b109a2e72113c73f034219cc113891e977f15946144bb18cfe46c25c2d01f18a12dfe47e89dc95c704ac536c3c507ca49da51bc329122d27ae2d48fb2904f0f4441349578d2618fa48bc72b1ba5011e22f84cf008e15f2256c477095923960bc81630715235639f85af0bd522fe15382ce91630fbc1f880de828719cc48f412f828604ba42cc8590aee15d422888dc90b3155c49388dd08ca15f23bec6070dbe18143be446f8dbe181442b846f0ae904c64b0813102f9068639f81a090af44a42bb47ff8e7e0fec0f785f28fe31cfc00587d98ce637d443390d68f4322c42bd474f80ae46d2359d289152906ce860812b0e1a16540d983d90e7e082c39a43ed8642255a1f5c96121ad0bfe268876c83670e6c1398707001640648778385122e14cc0a8869501be2b6c03d85d0828337845ff83451fcd04ae385812b04ce122c0d98657025619345c28c330e16099c00585af0282306407087d905fe311c3a786db146e175481e8c5c85ff) (ReplayFast.packedGroup 6 0x6ce080815f131e08f44d3415f817204040d9843702be1d4c37887130b2a133a0d9ced50b1a2a0c2fc81b282bf10dc93241538e26057c0a98aac83730c04824415f8b322abc0a9d04906022202072d04b078102e605c815301ca1c2c91b826682a703940a9800b02bd054e0a980b901ca166c0dc884d1f6e2e720dcc5fd0d0e450c919866a82a702e407281b90202122c0a941b98202122412783211ece0e94147415382a61594072415381ca002c0a9815f84ae2de4370842882a7054c32a865b0172303c5f5859d087e15a42a48c2882a702e4113412f87ae298a072c0b902a6057c072820b02021c2c43a812f234a1b7c4c1846e825f03941058153037202e40af846f02021c2c43a800b13061b7c2ab8559123e04bc30e41b981ca02e4105815302be11bc0dc865107122f220dcc0e50372082c05c81530b0e057c23786f702021c2c43a8bc314662e4c38989830b2a1554095838b176506e6105815302021c2c43a80e50cee06e20a9c1530416039405c8aa50c9a07f45514153859a15fc16680e502a61bac2bcc6711769054e072820b017204042cd81530c9a15e2166c3ed0599166e05c889d17790b3607281fd059a193410580e502022ef42bccb0507130ccc8bd854713050b3610580e5017204045838bc31466270419981530ce20b345c983890b2a0d5408c90f3176615e41c5c4d7086e3bda1c4c20b017204047b68b06859b040405c820b059a054a105c6550cba02e4080820b168e1bdc389859b18650bf633a832111f2246c1298ae305ad082e072820b03fb19c41c581fc859b19c40dc80e4841702e432d86551035039605c81010e16039410582fd10ea057c237838904a618cc2c382cd06020c74321865117922d746aa8dee8c8702e4237901716b50b361eb8679059918ce05c881108dd15fe33a8bb5064232ba18fc73f11e10bf61f680e48417039405c865b0cba19541058c53183219e4129859d0c4610dc60c85690a9230ca105c0e50172082c39f86550cb60c7c17e88f1181d0c7e32a865b11e22b7a17ec73f11e2167432a865b1cf2279a105c20b07ae19d432a865b181e0c8412982cd8fd20b5c0518dd684172fec2ce86550cb602e410540e5a182039405c82cd071216645d4865117590b3607290c10e1a04042bf4153960e0c7c5dd40e58172040432d865d0caa03942ca859d096e303c17e8b2318321ba433887f1176a2f5416689d281cb195405c8101150a02e4072865d020219547b68b4681cb195432d80b902021cfc07283cb0e76054a2c3c9c10ca2270a237c101160e194458540e581723db432a810101c90e265ce86511741082e08081539eda2cfa072cb231cf226a205cc0b91ebe039208dc69301bd039608080e5023602e438588750cea0f2438a40b98236039405c846f02021c2c3198874817303942b2820b02360404072846f0e1621d452087130b2a04ac237811b0e16039408088751e6a161c05c811b08de054c1c48a151551161e3bd89fe8417046c080800b01ca11bc38588751e6a02e45208a0f16162bcc4cf8afd04160c24389809507b222042ca823302560ae48fa846908aa0a643958aa68417283c5858e3d15e502e6072811b02021c2c23788750172082a23dc5d305fd082e08d846f0e86039423d86f702021c2c43a87130b2a04ac08d846f02a61634554820b1239054e072811b02021c2c237887508aa11a42ff8153130511ee072811b020211bc5848b0b0fba2472237c0e508f60394237856580160382237c269023643042ca87f10e1a1cfc072810108de161c2b28b588b0f0404072811b0e7e09a486085950e1a1fc423785650c8511be2378b05141e2bcc53c927319ee151c36d86e30aae15541ec902116022c0c2ea85868ef7271c51a46b383de04640d64643943e3a2c35944bb8d261aea08dc65b0cba046c25d90c10b363d7c61644bb8236197432d80e52182166c61686330236039432d865d2182166c6168f35097612dc5f18a5d22362782319c12f10d2376c2ac88ee82a7002c36d8aec825f169c49140b98016054c05c8bf308aa0d04097411b87da046a13ec27d0c86366c2598da68c3328246c684af1e31046e072811b08f74804234867103fb376c00589d5109d046e0728c070cb6046c25d859b096e165452c87f10cb62f7c88d89da82373db432d810124c5039630c8f5f01ca04040fe847b15fe2cac08d83a10c32095c7c7411b83fa11ec0808aff153e3bbc0fe847b14562a7c0808aff01ca2e8437b8b9f0c323abc8fa84370e4619dc3198b5302363db41edc5951245046e1848b8d0666230445e89bb2236220471e8ef706aa145c29e823504760f741ed84d502363faa319d16b0e2511ee07281fd0cba040459389071ed907f60fe861904ae48d40fec77b08f61664550847b0b32165430c877b03fa04045808fe10466248c8fa447b8ef6040423d8ab283fb0404319859903f91dee3bd810101ca19742ce92088ef7167423dc61908f63da2319cab30c6611ee119847a8c673db44cf854d824a15343fe447b8ef63aba072c6191ebe18648e782572182165430c80e5239e08cc900843717f604043f886330b3624b425d89cf22362f3a072c0e50202200c2ce847b0459200e40186188adf15a42b78549024a29fa401d2010ef710dc8d0463395fe3f8454f40e58e82039430cc1010e16)) (q (ReplayFast.packedGroup 6 0xfcc2d1807d1ee2048211dc0110172088403985a3008e243422684370202002c4f5807d1ee202cc090c333020201cc05c82210de2260c2a38fe10d9e182c14e40b38b461df437886eb16962d0c2fc8e3f046608f450d80b306aa0cc409087a10c6e08c6153823082430b3449340b382320d448c189868023004405c810101661944090918f16461c4c8ad8595023201f42438f8916d1048632880b915ae2dfc21b8ed4816701cc37880110166048440889f513e20ccc2b18712824302cc05c8073024108d610a83ab0911048619985af00fa0d5408c84871f122daa059c0b915ae10dc0808073164e3b544d6401187161654090824f1ebe02e46df846f0166040400882350825004605c8ad7086e3ecc03e8dbf1ebe189476a8011046b02e47d9848d091e01f4237800b1fc208cc8fa87230e5617cc0f0821301be09c414882ed09ba2a9a008c0730172126c0808883110a2c945878a11012a3bdc88d84d50d4a1aac29e82bd057232cc11d8235053600448418d0f0aa6348a1c5c0b902022b5c21b838b1eda10ea1c5c24f02020e2a244c487065a05121c5c625071504861278f5f017236fc304862500e6126c080865f0faa2b5c21b812113ae23f44f0412199663b54593890b183a243c5ec8a5322b63f8477b8121046a13543a3446f84b2204a230cf6d051d093e03980b900fa116412790c088b31d0c10a903e88931164861443b93463e7c4d241ff8cee07fa214c3091101104e4d1859913490e2e7b6838b21622c721f9c101168619345a343e789a222b21c5c56f024a153421b894704663abc5974389879e0c7442e43818fae2c821bacc130b3230b2196c185020e060a181c00b0db6481c49342cd854e2bba14ecb811f122d0a127c24f04d20a3e0808b270cae2c82134c2690cae2dac7c48ac684d32b047c48b66849f1664113c101044e195c5b98b311f122b4a113cacd16de3e2459642178b522422108c9270b5215dc2d4889511b9082e0c8803080e70fb403941df832e077c2e686e316c5077e0cb85ce83af000428741b3800217320afc7130d8a1bdc379918f162e459c59f407380e6310405c409fa28e070a039c0730172002c86085951c9e0fac349848f105501ce04f8073017204041d2800b067e0f1c7c78b5702a63e6c084869504e244345404153867e0f1c7c7811b10a63e6a08dc33f078e3e3c84a83ba813f01cc05c83cd0a0e0e8442d81df06521d04005807d04220a5413884bb01bd01ce08080b900e636fc9008437239e08cc24d86250d46182432f87d30faa1f040af858d0366046c04f824f1321027e0059201089e11848e788a7065a1ad434a9095013d046e08080b900e63e1c6df9201086e473c119849b0c4a1a8c304865f0fa61f543e0815f0b1a06cc37b8671023641241808153202e27f20d9ca7b131e211442089fb012a1bc42808ef711023cac07884d709aa0dd416c91ef0a361cca0afc0b900e6473c1198f870202057c7f089a311fa26920afc0b900e6473c1198dbf1f0e19c47f0823302024124180893114222204587411b906e01ca04fc3c5013d01ce08d81b3020201cc4c8824f131d01ce05c815f00e606cc08d820b0dee1c4c2ca810100161cfc3cc878903c2075c727886703de04641f9872b034e061c46c420b820229ec4fd8095218216543cc86b303ad06ce039820b0365046e05c811b00e506ce0d98073017204044d389ab12fe08f471f8359086e046483f41b3836601cc105c33301723db41aa85950232075e879873f0f321e240f089870f0a3f5c36d86df12ad06ce0d9807302be189435180b9093604040eb865f162a285c5a0888d11162bdc3ea87cf0de232cc04a8783042e0ffc1fd81a906060c1c1f1818d0bae1dca0ebc101036601cc05c820b141a085c1ff830103ae1e2210bc1ef0f31082e039823d1ed20d641a985950ae1046e19487410016168c3cc81e11c9e1aec10b811a83670ca4378822707cd01ce0af81b300e62b044ca8a030b1a2ab40808a7d04162a44127d0c107be16543ff420b812a040453e86f70bf21d0419483c50416183c7958299044e35e420981872145089e1ec84c70e65082e77b84d109ae2afc35d867f0cd61ccc8f7829907b2174c49981fd8dc61722039c1b3020201cc4d189d11d162612039c1b302be189435180b9093604040fe865f17a6293459087cf012a0ccc860875f06aa16540908c4700e601f47c48d1507562d9a0fec1b302be189405c810104d2089c7f0820b03f9089e659849b14222c3c57a8b25110a220c11e809521ee0af47b48303060e38fc14c829d06021654224843b188e420c008807d1a1e345413d83808367040405c815f0366089c1478599049e002c48891c6851f04040af81b31eda089a127c8d50ba64784549422794f62a0c3e18a7e836706cc0af8101044e3f84080815f0366089c05c826900fa093c11e8f891369093e7c48980844f26844d389ab12b225fa0d9c811024a040473c85991d8a2cb20afc0b90366057a0feca21047a2d9a0d9c67308ae4a042898753099223ec7cc415f82be06cc37b81fd0e25082e03e8f88836702e40808a1116422c9453e823d0bf243042ca88430c29057e0af843703fa46820afc15f017249943a99287099d057e08081b302be263c4d389ab163225fa0fec5950fe106ce08081b3142e27ec4bf860f1da9) (ReplayFast.packedGroup 6 0x1cd21e6cc0101bd0e8e2228c20874310347424365891a10bc38486e483f312747a1413385362f3468e8bc6822300b423840bf8742044405f81f9050e0d92088c0bf0e86081c0998110817f100405f42bf9aaa21b213ec6db086907a60f486290c563c720f4cecb0c4e3b4a071c0e3162902fe05f83cd238d04461d183cd0222104205fc27d074202fc1e681e911b608540888119057e0d7e4828448857f02e42278c3884fb0e8c7c783a3079a0a1c5f640bf817202fa0bec2bf23f104461af811102f9033613e80cc8827104c20a84bf0966361a20acd8f096a3c4a12dcc2f0baa310a09bc6191b1e3c8c2548f1a817f236c1ec81e9082a02fc5d7876f179902fe10a88db079a0e8c5f6848703d20f643a18489017e117c239859713c61a0c5ab813710e247ac5f28e1704b6025452f445f8746085446d8489090e117a05fc3d908e602fc2cb88b7185d12261d181e9187630845ab85490b2e45e2243cec90bd910560f488db07b21054243876f175d121e20a859503d2236c1ec83a30e8602fc243859503d2236c1ec83a316ae0464438847304b63f1c5f2843b14bd02fe1ec80bf08e5121e3b789e2817f0f345ab81190ad61b142a48c2f0cb202fa239c76f180911861338f28882b16540f483a318761054610425b8746096c7c741e9879a0e8c5f68743194616c438d828703d1117e3418f2488af3c74769862b1e51113e7e38c1e88932f2c6e68c1e887714e421f911a88273c8c6c684b91e190fce56d90b284c3117413043dda28e28942f643d58e7e1e2426281e11fad0d0e09a8342843f448c10f8a608717169c0ff438190c2118c8ee825d00050b56046808905a9076e33a808d0112076c169437f83de41da07ac73f01e90b968498fe3211e0b9490243758cee16bc74642fd9ebe0bf21b8c5d10f5d0d8609a83c916f60d8446e414987ba05241b8436186960a9c1e081cf0a4d0d76017832104a219d41e488be86a31c94543434384120f5c0e180a3222221a42d391a90af902ce37a80b28683025470a43039f160002096c13f025a2b12177cf5f04a619e483382ce851b3d9c14642cd85de09da164c4631f5d0a7623e8f1a80d30cfc034429b8e1621d2147c391167500868ba802084d303c428e4227804e089a0afc49b02bd093e11d8a06845300b4114423b8c020b22088c37f022108d62ab927884630b7c2a042278032211a0b2c0ed09dd057e25f816482731c8c5394127a06a2b42090c6750e29043e21a86db0c8901567f9805508e5038e2218b0e8103020407140e1867e1bb482f883904aa1de205fc6831f261aba05cc0111fa902ce008871080e709b41184011820202cc3288073017e004459188fd165d004605c8011017e048408085af0016043c09389231045004603980b30cae04040088b2d070242c2008c0730166040432b8b410172002c0708b2d002248ec5cc902d162a2cd42a3911c80e701cc05fc0b90202002c2d180e1002204d4104815e80e73db42ca8139002202fc03980b9044e01f452b8268844f3db42ca8139002202fc03980b90b32295c03e822683030f441d582070f7d04e605f8181016502fe05c823b002202cc080800b0b5e08240878119024e208c39185ef0ba6456c48e858c816701cc080813901662c9c47e8b308167040403980bf0172004409c823507e62a24005813520fe3bfc21b845f089a02cc1814235817e00440808073027202e4598810116ee23f459341dd8e461c941674139817216bc08080bf0022082409c813502bf22a40ee87b282af16bc22441398172040403980bf002204e41999155021f01f410485af11520614087923d0e4a17ca05fc0b90b5e040405f813304120f540de810f231502fe11d8235017216bc03981010016038403e83a50242055c8618fb30b5a116c42480dd0196255419780be82af048403981570202057c47e899706e908ee05c800b04ae08ec1d2836106ba04a44514235817216bc080821511b60e8c03e823484771b841a08343137248aa0abcc2d0c9a30ca090c011017204840ab423583060cb42c441578022055c0c0c0b90b5e195c080807d00e607a40c0828f16ce23b450a8a4c8303195c05c807d074a04040c0859916de0f1c19f88ed1f1e3e6c52c810f062207bc0c1418183024a320abc0b90b5e055c0084069874a0f1c0348b5683d30e9410a88db0b2207a48054157817201f41d280730016055c1ba823b046a307211dc0b900fa0e94039800b0b3230dc11acb571f1e04a41198a811c7e1234945415780e602e4080815708c206064a38f9f023210dc0c084cb028e12b20abcf6d166104862ff800b074a11bc91590d3089e2012023c7b10e9900460088073008e02e43fb8221024219440ab8ac2808f02e411d80110442040423785af00fa2b5c21b8235049e0a6c450804715250a6e0238a90849f29f44508a7e8477004405c81210cae04045418459008e2a52090c011020201cc54480b908b22a64023d18923c207bc4f44011808e048432b8651002202e403981010e160884486854313ce2cfc21b845722b6260c5f785470aaa30f45c2854f1ee5011e05c80110b46048432b8221008e243422b810113d6123c738823b001602e42d1877d00e6260c36d89271fc209b411986410fbe474211dcb41165a1a0c48e8e270ba61db459a41218476004403980b90442))) (q (q (ReplayFast.packedGroup 6 0x112e33c8603049a1882062c6df018a249a224c299223110be2d3884f124e11542ba442d826a2802214ca290a4e3bfa20cc45d22c5105682d8a3b092a10b42e4412b978e29c46308bf5061214e4102911b086e04aa209c7530162264c14b43d5978e30d460d8fa117e90f4e10a87430e62174c2f843c78ce22754720823b006100960128a50875317fc11d8de0822717fc83e827317fe14cc08983170d39044e13985ff0e0e1ba483e811317fe14cc718891f0846186c87287f4874f0acc76e43a5886e42221cbc7fb02590e4e54b850e872327dc0928c1e870b306c09289f287072954092898c86bb468c3e2866886b72c4c39a4343827e28fc2bd433d8026140c232813f0af90cae578864b15d5095612a8030863716ac7c142f38b563912178c209207d0bbe91d834285cb06441e042cb87a20eac803428f860211d20acc5a302b109d626882e484df0eac18e918081af08541d5874300fa16bc06b4255804e0d72039c60700e504a6303812881c70ebc07140138aae004a0bfd1cf02fd04c600a8130849300b4823420d894210620fdc0ef0a4901ce1a5807280c702340314185872e0bc20aec6830d59056687f83d4825b1b7c096857a828b01f40fd413b828a0612097c5cf103e172a094c34704e9046e374872c80ff05c403f410987ae0c74177410794b6140c49380310ae604ba07cc47d1c19035e06b85ee81c311742d1832a81b3025452a407b958a252a038c8350be501a641991c080cf297c04a8be4805b1bb40168d77078e0cfc10683910e0e09cc7618fc51e06041c12484d900ce0e4c7f38068805b01c41d3906f005a1bb4106833d0e0a01ec09d880d091604a4751871d02e220e414780e080f701c41068705074e0b2c7e24071805a244c19f80f91f6e0f1c1068f0304920e447e283d3067e03640168d771f36042403384e304aa2514179888901322ec4376921500e222c4109807b02ba0e0c1ad88ae80f701ec2d7846080e308341c883c71f8a0f4c7818249023601c4137838502b21052170c64b2431095e56d86c081c31c8c3db8e9b01c100b6917802c833714542d64153834a1cca016c3c7074a0cfc5ab8d77063600b4170815305e60e941e38f8f1f6e00b46518257085e0cfc4aa8f9b16ae35dc18d81991502061c08c82490dda066c1d4807d0b5e10541dd83d91256104c0f7818307063f9c2664413834e0c444fc43a988d60a3422f431b874a0cfc4aa8f8f04922d5c1e380d8851b0a3418d43a387462fe20cdcb8b1706066c5c3416f94ea468c53741538e7e05bc2ee883102a50d9656d847485c30fc41704151944a17844a6815082df05bc4b3431982021c42179c20d04fb04047ea422d8d0a486206ccab501b2149a0a9cadb0d75036606c82ab02a508361d2802c83cb2f2c5ca84d71771066e5c49291144d05ae04a82b882ab1c942f8407988b601e20a9c3bb03ca0f02099d2431795043e24b86b681c716ac3c9402d878e00b2070cfe90061035e38b8590805b083401640cd81ba38a205acd531ad902ae302827d0c7d01fe0228dd880d31814087402d885e11cc6bb88ed00d201fc05a802d0846054c06480ab0a1900b605a807f1aee01a4016833f085e244c06b819b02aa156c2e49215019a01ec06f80e101c6112c26240e38e3e10bc05c92371aee01a419f86ed01c61c24099826711123fcc7aa8f61093e3d0a071c2710c8d038605d8817077501ee03d82130305033603f80b5085e2d5c91b8fb111da11cc2d78153019202ac28680e1019a09c4323827105e6302206bc8ed085e12b2012c025097e37046d540b580fe35dc034802d11da0cfc21784e3096101fe6bb8069067e1bb403f80b506ca292403fcf8f046648dc7d8807f0e3e02e406b8bcb07522e8a06bc0b9051a3e3c23582331e1e0d7c71f8c2f0b2e305203fc07f067e1bb46bb80691fce10b45ab8f8f046648dc7d888ed085e16c40b880cd0c6e0a5418c846b082610a2066c5b10e1101fe91b8fb11f1e08cc6bb8069005e2d5c476833f085e01fc88780cd091a217c252828702d6056407184bb05760dc41ec83bb01ae0a64570822d14723cac5ca422d845a16641ef8b0086e31cfc61540e388d63e3c119844901c612ac25b8f0881c711ac071828d1e25038e07183708963066c256c0d902a5112639f8f8f046617bc05c85d3051a0aec39a83d9089112966bb8069005e0cfc476807f091a217c21784c6891b10bc24640cda21e2d5c7c78233246e3ec42ca817108d6033425680b917960ea65e084c1172901fe91b8fb108d63e3c1198b5711da10bc03f910f085101fe258807f140a0ea479f84a51e7512c60b880cc8853160451c89c5172a2d7c2148bcc86cb10b41b2448d89621234323407f80fe25aa263c29506330c640a944bb973a2e8c5cd86ff15fd12c634a8152895b2e8c7b68afe80ff01fc79e84a71e6d0ea6258849f1e9504ce1d48132891b09c40a9448b8b664922244c6831841117e133888901323d0a227d213059d0a36227845f182908ae115828c890f272c30b40e38c2e038c30b9161089d11ce12a913a859b0a5c166829288bf10fc2218bf0889f11042218bda875316045af83df1619038e22080e281af035c1d48af28893035c1d48af70f7a2bea21ac0d9018e0cba0cdc19b220510be22c80be882b42b40da8294881b040438744018576) (ReplayFast.packedGroup 6 0x4ac1848c6103d231546d4867113aa19c46ed8965109d07a60168aeb16ca0d4c1ac86cb0232078e30a81c5886e03ca095c02d15d629c40418b87004227cc0958c5516ca408a095c12b17ea00b457589650cee118c5eb81c504660964001c7970005071609582c917e9062675081ac825700b45388083170e00844f9896509e20254440901704662d945a48c55068a0ae414c8c450b4e03842178da90255059e2ca88f68043008405a4131854e0122010c02107b20f2c0418b8707be2d241a283bd030e059c62481310b7a175461a416787b2020c5c3884b07be2d22010c083170e0f2c0b38c49032a06246308e3d14e20fec0f791df009a046461f80208313059c62483cb01062e1c073887b14e2315411e83fb03de1e5c8ef418389ae3cba0b8c3fb07f207bc180911120621fa20b3cc350baa0d6a073c67501062e1c39f80e707b234d433f83c907be2d241a28c5f07760a6491f811b18a9039e39f86751a9219fc073408381060c8c3a18083112e1a7c5a486fd07b2059a098c5511869020e016813118aa2d9434f8b4915d60ccc04188c7070a0d5a0b3c8890e6504c63a1869f16920f1439d88890dfa0f4a041c0b514e2059c041813118a9059e0b38b391835059e2b08a570b5e0f52098c69f1d162d2207ec3d901cf2c4c39940b785ce19aa05ac02d15d5020e3a183d106a101fe4d78125165101de7f08aff1262267a02dc02d0b1900ce1958ae4801f0ca418b87eb14ae0eac01987ef001e0ca4103849b00b63acc143831d0a1a370c140807700fe020c12783d102e2070c0b381870ba6101c8ef83b70b62099c05a872d19ea329467d8cad197e331c6698d05083a18bc07e803f043902d624d82670e4e142447585a7016a3d540fc8f5c816b02d484087a28107064403b407f87a201fa03bc20707a2295c0b881bc80b70eac0414033801e126c0198531080a01da019c3ab026e003e0078033040e0eac18b83291aa23a6403e839d1d3a1a943f58e9e801f00cc10383ab001e016c6c4879f00ed016e007820707560ca403e839d00b61fbc131869680b70eac02d80838a621fbc0f68eb3156d016e78c8f1b0d4a3c72007c05b00660eac0ce831706520fd420e87eb010611dc05b8281050e07a475e8ed1001e3ca205bcd910c4e363a041ca450f761e3405b40778a1a081c1d583d1063a0c9c18b8531156e07b40f381eb0822060c098872307421fcc58f405b80b614341d58f170a623c84005850680b700cc28683f5033a02dc3c787cb0f16400c1d5831d1b163c7c03e8077050203bc28c853f1e423b34278862b008a12144138b11082e11b2019c3ab040e039c3ce875b0f1a0fd40ce80b70756081c2868e970756081c02d80e70f3a1d5c3b1819d010600cc0c481c50a6a2adc0448ddc838b081c1d58e9e831306741d5820700b6039c3ce87570ec6020c01981891d2a37742988089156d06263ce87550f6a081c1d5841d03c63a72041c3ab040e3a6202dc06b0a1a081c1d583d1033a0c74193831707ea036c0e281ed03ce07ac208818302621c8c1d080af0a161fcc073879d0eb61e340fa8e9307ea1e743ad878d03ea1d543da900f00b60c5c19481891ca6020c72a8e5105d629142f18e5683130fd43ce875b0f1a07d43aa87810312399a073c0e701d63a62286c3ab011e14b4283cab703da1fba281c0b9169d13d679084f51c29136e5fa91e517f10da61c18a0a8457256c1b4413f827e249a084cf5f111e160c18e8253021208aa099c2990265132e0f68976898f14a416f81cd060e1e6a1cec39d220200445e643af8e221bd40a0439da2023f545e643698cee2b148ca88ce834b17540a04153a25e2f1a0a0c503028206945aa832902a6136c5d34141873a0ebc1b481a516aa083c39e83d102822ea40a98ba70dd22eac8d68fd1171e41ac5d28195226a466407b8a4a86d306945aa83af0e7a054c5d3836907390ebe5d683af175d0e761ce8b9702822ea45d684c71ab22eba263c1a51cde2d521cec9bd175a04940d28b5502822ea48ad8b011ab20e645d741a582822ea41ce81a4875f05046ac8ba8834b06945d58141251e2ea20d2c141034a0a6439983d907be2c041a283bb0e4a3a8c1d7439d8d0e2eaa0a9c153145a08f41ce84c682a7132c5aa8bab01722ebc73183d902822ea4343815289972eac0a08ba90d0e06942658de71601132e1e4814117222ea21cec141175202e45d7902b017a2eb20a0c141073a1a645aa439d89962c04806839c8a0700b455044cb994605060a084cb175a2e9c8d58bae89970ebc1ce867f0d322d546f7889a8283132c38385ff0dd209cc0a044ef9c7a137688b82b689972c0426585ff0c3a02e45d787032445132e0168eef1541131e7f08b00873b0e741d7c0b9175d0e765d5869916aa1a2c5d683af04660e7490f8b00873b1c0c722839d04e60a4c32081671f790ebe0168aa11fc2328c580431b875e0c6a262c25d049a00c225dc9b1143e22045a844b1901624fa256ca5b0785021e03080870a3e3fd2255c73f07961cec255820900a512ae112802d04bd10062e98400894b0eac884449f9f1a16dc285448d8e860d46374904c826b04d41a882090385122e09a80f288e7145c27987588223005c08840259746301460685d50049112e22580c522c504a6153812888c315d422a88dc88bf2724018825d049d)) (q (ReplayFast.packedGroup 6 0x1bf40d28a31119223340c541dd81c62e6c4df881103b9038e0ef80e303cd06960ef81a506462d620d2c1a503cf02e45e041a583a62c140d281df83be2d640f38b0503d60e645e041eb83ce09f458241e783d62e6c0f385d306ce0a6c5e081df16b202fc5518333128616fc4df41e783be2d6405f8aa30666079c4df81eb12862e6a0f5c1df118e2d620f3c1df16b20d9c14d8bc11f6a0f641d687ee83bf074c58283df073a23341fc83fb061a00b48ff81db154507760168aa283b70ccc6f791e11fc23e8c29481cd23d9074e13e8ca3178106be18e888f04a642e20d2d00d1079062e80b8733098e0fea0bec7310ba60bfc33441778d0616320b1c23d1e5904de18e83cf07ca0e543a1840e80cf019c4f1412b990a33d42518cf08237013c18140fb87963802073c3c9172101ee5058a5506d21f8a000c07b000219c439f85f10be617743608edb01ce473c9008e8f04f21fcc36d91d281cf01ec39f8671000217c42ee86a104ad022e0d28bb880ff00b4555407b80f600044b3407b80f61cfc00085f280f71cfc33889d50d820c8417c86b70a6a40bc76d81e703da473c90082790fe6074c1e140778d0e1632012c07f1515000639f867102361b0407d802502fa1794016833b00ee2fec00040778e7e19c435b84b1004a096433889d50116046c2f283490e7e19c4360802502fa022c07d8ee900ee01ec4b481ea80f701dc012873f0ce2046c3608285050e1cec194834504f21adc2ca80e70a661a4c09b81630b5e239462586ef076210340108bcb00f62e5203bc6710dd22ed408d873f0ce21b040128285050e00b404580fb0d6e3ba407382330172080c2d385af01be14cc09b80771555022e39f867102361b042f280251c5a45d4142800b011e02240458f271e463c8474184f50b7223a208dc0e7004a19c439f8df510ce1b04044808f001638b414280b911ea13d479140e78ce21cfc4a985b1209e219c6fa40258ce21cfc01285b112010096016873f166e04ac1018213041219c46fa85af02ee05e40b185a7004a0c7c000c00100d900966fa859501722f848e784970ce21cfc859829323920b34625811b212e1fe421b83b1025e039c2b480248257473c338873f0256062c433412b8e7e2cda050c6010c4101ee34385fd0df241ac399866b07b235cc14c882e809f1cfc027407985522622027c0a10ce601e4027819507961cb436b8f9a809f04ac0d7849900f2028433981df00f6093c45584e103b6095439681dd0492013c02b926483d722c441741db844a0be20d7c0a1035d04ae050867303be00040d7407b80f645d474883c680f719cc050807904960be403d8499028501ee11d807904b21cec7478a5b078e06642e783c309c204aa03cc0a10ce601e43748b791c821b7c37086d90c060be4747807b03323a442e783c309c207b41f941af8ce6246203cc1af03b619cc0ef84e10002171c12a872d00f20776000808f0dba0f0c095c1ed025501e633981db03be00042e382550e5a470c27184e1011e134405081dd10ce04ac0f681eb078612b4370834d122e01e422d846507fa012c16140798ce61adc33f8331017207ac2e992650ea6304487682d500f213242ca84770e8a0b9c7f18669228a30ba173c9f70b1a250c60f42d58dc20b0e2e0902084ab1ca436b83c083bb13843398eda83b719cc0d781dd03b5077e37691d883bb0ecc2e3872d0dda00020edc673035e138404681db0bbe0d920edc5cb00021b548ec41af8ce6143c0508673035e470c0368673035e1cb407b8916835f19cc28786d5035e0284339902500d9028633983c904aa07740ef873f0642076c16b82cf0142205c35e41db83ba19cc1e4873f0e5a1cec469825503b60b0c28741db86421b5c1e481db0ce60b4c4ae80a1129a1ae20eec255079219cc2e384e105aa0b9c0ee872c85cf0f2436b832116c6472c1e0897701420b9a0eec32105aa138c047867304a2029e1e482d703ba029c153803085ab0954270808f07920d345b1831508e9095616a8e9122ea17242ad82eb014e0952175c6730a1d0b9e1e4867305a60b5c93282a715b10b5601680008543065434192431fc60a64268858b07810876341821c84cb2d3c3258b4484c71ba44b1425d830e0f648e6424f805e006c12f40338fee00ca074c0e9054200dc7fe41f98d0a07e20b2c26502ca1eaa01cc0390f9211ca10ec5f906b9044e1ca811283f3026479441f587ae06541a283c1045210cc153807b04ba28fc3f241e98c82191429987de814b02942338510831308ec48f824e82572b6c48b40fd9b7e0ea2073c5470b9e001a05ac05915e1020e04180a907ae19e412982d51afe117a041c4530c0228f2010c0b50256039c0418021070a27cc60d812b1286317c44483310d8e02dc68587328107020c0c4812b12ca477406285a72281020e0958083170e039c63080fd16920f7c37e880118bd03f662a812b01ce317c44492930256039c444834501fa25720c4cc5f17ea04ac0738c6101062e1c90f8b49068a1a0c0958c35162611e4400873118920f642e9895d0eda0a641f3412b805a2bac5388083170e00844f9812b070a0624538802113e604ac60d802d15d60e1482b8c5501062e1c4af8c5f12861f8c49886cb0d9a1b1c21b82330ad6472463088891c7a486477287310cd20f8425b89350ec904ae5388083170e) (q (ReplayFast.packedGroup 6 0x48e099895c81a703541a780d28243022c5af804f073a058c06a834f000503560458b5f009e0e7490f8bca817f0a9c126844e811702fc555800f138a0e2451c88c71746076c304812522b62c3405f814080a33d7c44784490041003e3a1800f1bc9013e0168aab0002038c0288a39047a013c4e2905706b22e8c08c83530d96078a027c04f01160f2c0288a390002038c39f802d1556013c5dc80d5174623145ca8bcb13163dda06ac3cb0002038c0168aab00a228e411e804f177242041ac818702322f72028c00101c600b4555804f17720f240908ba30a960354091832100a22e5414691670fc6046401a9255129103560278bb9079204845d1854b005a2aac4e280d50ba637ec3fe40d5879204845d18bcb009e2ee42a5802d15563ddc76a85bb172a10dc47040d38c12000a027c07f01a628e406a82f901c608f40ca804f02ce0a3423582fd0406095217ecbb507b623da0b3c04f0dd6059c4f742f997f6035600080d482830d9c00140d5938a034c51c80e320ae28bc5d140d380fe0d3c06a819501a606ca06ac34f0002038c06a8b95138a3b5c5d180d3125d0356190847481a7034c06a8aaa81a7050433a83c90e2a2e8c2a480010df6038c39f85d305f21cb402786d7172a0a348b387351daa034c57042f9800219d41e487151746038c0a085d317722f2c2a486fb0bf21b3c725924b21010b2e078825682770cb409d400f801e0b2a164cdef23c214a41ef833307f20fec7f08fa301da073416442f581720082177c4d10cd90bae05c910116d9028622a80a085cf0314094c24d0251076607782d480d30644034414583b205120b2c1d902c90b560ec879a841b076410641fb83b207ea118c1d904610b360ec8fea8183076406042c983b247b2163c1d90bb50b0e0ec874a857f07643b942b583b21f4214dc1d90e9909660ec874884af07647ee424987f22d7a123c0c508c215da11dc2b1056a3ab211ac23505660ad46654235996a0ac465b42298022198a112cf8d1e31084e4fc868313ed082e21b87a6840712ac65c41f992861b343fe41f59fc611ec39841eb9ebe00820f3c2b923e219b20efcabb133a025450541dd8dc60cc41aa8119046a205452d41d9817207620edd05701c5076688081d8815b02b42f941d992e2424c4a780010eee25e20e9cca119361aa4653400380062aaa0d7c03114b6469a0d2c213159505f6016810082a71824177804882a308cc08f414f8cae00820a6c4410ee105265148576828b0f7c80b83fb061a076a097c45d0895047e1cd8144823718c41c04073848e01ca080c0b915e1021629a815080cb1824243405181060c92023c701029100fe316836e800700fc0718ca30006011c21b806508c609f44e28ed51745011e6518065010a011c02840b387962dec1058ab480a32fec0288bb90ed20502042c083068a218c81c8c450552284a032c3450dd201941e58b7b01722f2c5ca80851ebe00848358bb9032a04bc36d81f4810b2e545e58345016646dc4b7808481672f2c4318085977211e40a04065886e02e40328345147227145ca8bcb1dee13440f28ed517461db42aa85d322421d9c0104065868a3d7c1e480b91796422c010400381c600fc0428ca3068a1ba408d91710c3e186c8d2824b0e562dec0a080650006218c15f80b30ed22ee2032c70704e63422001d1a50c3e264c1258259046645c415f809900060d3c1ac806507363ca478a8e17020213dc5e58f570041046e65183450dd21b7c2fa86d90bfe180c08d82bf023e188c05c91d50e562f2c0108a39172a44fc37c818720d62ee443189c5012a05f48528ba2823718042ff86d90dbe0d143388a6d17f6472417e823306b2046408d8403123e02e40a788ff179600841c783b12115046e1198301050a09e425d8e3b070d0216071834f0cee0214300814d17f6472408d8153058e14420a9c7b721650536071803f010a19dc311811f8bfe026415f86d919460d143748253023e05347948ef5020209e4010881d08ad0536142827b1e02040401084090299047e04c82bf073a047c1ca827d01f5047e7948ea5020203ee5af83091471021673d80e280a319fc83e8152808f04041d7403f81c600fc000839c807f038c0e98085007e03ec57e403f81c602140e984f1007e2c240ef8b03045201444b786dd0b4900fe07181d3010a06bc57f8b090e1621f443c8683034a1b0c36386f90cd619a41a983550cc2086c26a803f023e011a0d2c6830e62174c2df408590fa21e44cf81a515fa32cc584868303ba2bfc09289431daa02dc89b86cb0d8e10dc2238439126a19a440087311efe1d2435884d303b2283c185808483bb074c5848683034a2bf40ef8b0303ba1bec0a041dd961205f42fe81dc83bf41ac0eec31b160d074e0d78011161906be0d78fd5161906be0e981dd035e077c8d28f5f0dc22c1c58483c9211506be4cf84f1035e0eb450784130681077e0ef8af280a321fc8d282531ebe19e47bf83d7158a2c1c5848051071a44620eec1dd15e61ce40efca0f24321a0c58441dd8d461a641d681f9160d074e57e8fd5161a03ec0d2c99f034a2bfc5009031059103ee33b80fa834b049449887e3046610dc7d7418b8fc610dc773835881c7077c071818b16b202fc3a08aa303ce0e64582833306aa0bd419482ca8317062c0e98b04831747840ee819d07be) (ReplayFast.packedGroup 6 0x31a416e81d504ad00160058c85003e001401e800b0c4a1ca43938cff00de341431d8cf51432015c674827b008901be36986d10cfe025c31f4005807a002c03780050c7633fc6828097812e32fc13d8ce8812f1aa416f86e90dd6025c24d84b519e211ac1b984f10f2a325204bc03720a61d7c3e58268800b007c037828304da00f400586250dd21bb467f8cf50672286402b85190cfe441c0028cbf006e414c3aa87570f6a1d445228cfb038e06d466982c101d23f8c122406f8016321202bca190992000a022c2d7197e071c01b905319f640dc813403d8016007c66f400b807a007c005827b19a900f601e801f001631cc66d84bf0c4a32dc037875d0f6208a201ec01f001631cc66d84bf000603ac31287290dce1bac39386a519c218ec66b84c9099a14642ca803d04f6001465b806f006e1d543ab90870f6a1d8c3a88cd90fb6071c20f8c8d05ae06d405882450486026c04b86570ffa036201ec01f19aa002e312800b008a1a9c3558d010c7633cc25780030992007c14180dd006e18d4843875719f21d8c29781c7192600f42789098808b18940058057093608a43e7804481bb32f413d8ce680af1ba43758003033612bc25f8cf319de400431d846b06e6015c68084f11926037465e400b8dd21bac63f86ab0016000c0cd84a718f231ec2358373200218ec2788c6500ae321c63680dd85be1e52005c62500164304640849b18fe1aac00f86e90e521b9c39386ed0cc6316c3e987b518ea09ec63680cb045e130c16b8c7b038e291463e400b80161c842ca84cd091e078442a827101bd034e325814e819731b43078c788163007c11a8c8d19120abc645408b8912307a035c01f0521012e37486e704c901163af88a4807302e4610401f8196000c01c801f00d6011429990550096066c63c404b8516339c065801f008a0a2c299905500d603ec0014045809601ac01c80cb0dd21b4c36886e70c8a099c190808b18f633cc14380450221022e065806b0072000c25380b118fd012e01c804a80d700e40a2401f8072007c025c28104fe31d200fc04b01961ba439086e70e4e01ac145801f021e099c674401f8096007c06580030dd21b9c045826706fa0c84010865b14d1022e0a0806b80d600e40088c8480d7012c01c80cb0dce1c9c010806b093e022a025c6d30da21904025833880d700e406586e90dce1bac035404b8e4e032c01c86e90dce1bac1408279190e32146368011009622cc035c46b051a31e2025c0110072032c7c68c7d0dd21b9c1b991bb18f231c4307866518b100e602580cb0e4e3e3401c8123116500e637486eb019611ac0258f8d00d6000c01c84bf033633ba01cccfb19fe00e4678404b80d6032c0018a190196000c25f84af19e5007e06580030dd21b4c36886eb0dda0ab4025824f050e1dac13c9021092a04ac069801f18f5034e25084af18f1012e06e804b01630a2c673404b81ba034c02582ad0196000c0588c7f01ef33cc2578cfe81bb034c02582ad0196000c022836d016303dc06587271f1a0dcc28580af0162006c82c8721100d01160658727008a03747c6812386e6142a06ec28b19ca0a2c0658003094e33a2025c0cb00061ba4375872719260374647846b1166143c6488425095211c40258c6481bb032c00184b31929034e06e8091055a032c00186e90dd61c9c0918133022222cc23581670336034c63c419b897212cc63f41678dd21bac065872701220ab406e812302660444459846b0dce0a2c0908ce28223000c37486eb0e4e33cc25984bf19da044463d41338246024406586e90dce1bac3938cf5116611ac0908cf08247032c0018133095e128c0918cf0826704cc0a2cc8502830a2c67441338122032c00186e90dd61c9c25084a719de31fc088c46b0222089c0a2412385da032c37582270555037604880cb00061ba4375872701ba11ac08888b3024604cc2578227028205160258392828331c41598c6c81bb024406580030e4e03740a088b302461284099414181961ba437386eb051a0044099ccbf0566334a091ccbb0566333a090c0b90519037665c82b31999032e06587290dae2dea065c07d0242036c06580dd0b5e0f340cd91d6824316bc54e885508b21b5c394872102420c4c5b181ba82431b5c394843520e61ee41dd4103801a327207dc4b319c5038e04c888919d5035667f8c850006286416884b519e1034e25f8cee811731bc63d862f190d000e8808002808f0f7c7d1804707f247846f782e901da176416a407f8df217dc01d8def22b60f7c55891e107f6405c081868f0d1a161416340038172000c03f404fa3fe0512001c04f073a000c04580d301c62f2c0f291908117034c07180d5138a022c027839d024228e407d823d1fc22c3442583d90491048606a89c507ae034c071804f073a0a845e54003809e0e7406a89c501162d7c1a788e3024218240418a3901f638f418883d903de048c08c915b0005048e1e581c3037a02440c890a7057a0a64119913304550486027808b16be0e7406a89c50796038c0908a3901f608f41888359057a07bc08c809103850486071804f073a03544e2808b16be05c43c383d9161a0d1409140d5809e0e745f38bcb009e022c5af80d301c6048451c83c901aa2c341a2839d11be48fc7f1829907760f6412487370e660fec18685210d8e07c42c7823906a5))))) (q (q (q (ReplayFast.packedGroup 6 0xae2015c0050af2001a00fc007003e313c00286731769007e49d8007003e310c041867712b600ac2298a5b13aa02ca015c007003e310c4ad808300561b843008603016500ae00f8e7b1885007e00f8049000d007e00f802d15ba034c00383d7015219ec01582d3113e0c0418e828504662df47f083f91df62cf2015c2992486313200fc007007a0874626400781724404035806f000e2cf4627804f0069001e03580b92202313c49b89e500de00d40038be91966007c60681251daa250c4988ed7226e10dc02184390d961b1c1198c4305363abc3d48c4d1112447c49a880105c63b9414f401fa20202e462691010172007c621803500d6001c5f48c4f12761a0c0158a6724323b9411080758a72000a015c5a7048e04a40738020803f440405c803513ca01bc0358345189e058c5338c270df6313440080e707b226cc010400780d602e48808c4f127627940378035000e169c42c838b068e310c0b1802b14cd001e03580b92202313c4f2806f006a303476a8931000e310c0b1860f14ce19ec1e4801e800f055c00180b92202309c4f2806f181a001c2cb87fc80df00b405c910115b901ae05c802d03622b7403580b9036201bc0108001188624ec39f8c4100061afc3ec8be880d702e40d880011886169c2d78c0d00d6000a037c0b90362279403785950b4e07e4606406f817206c40378c2704e60e6c49d89e500ea303409289310fda08cc2cb811f000501d6383877d0c8202146fa406f817206c401a8b3d00de1894164406f806a000405c8c43167a01fc010406b91ae309a01ac035017244045be405f8886000a015c859005600640098361054e06bc0e7814880af00143d680f4809701fc1644045800a224a01ac04b008a1bc418c803480970e6401a4045871200d40228a6d189d011653386a3127600b456e8035008a310c626811300420d141e2908a808b08f405e8761004100d6016917f01722b7459e803518860e2468c403d805a2b744658a66806b45fc05c803517d20f142464035a2fe02e44f28035007a299c0168add167a0ccc10a83ab118e3034092843b06ae000c11985af00fa0a5c09d8293062e00642378276807b00f41d58108807b45fc05c89e5005a2b7401e8119024a046c606403da2fe02e459e802d22b62b7201bc459000500d68bf80350172313a01ac0b9006e00d48bf8c43064645fc6904037a2fe02e441b8c4e806b00b48bf80b915b9007e5db8c4c802304b4300860308d202ca006c6530cba0082002c005001a05ec2cf800d02ea0012006c0050dd21bac673800d000633a425984a719c64714672400d80fa0012005c0b918090016002801f195d001601e805702c205e40b683ab0736012c008800523ae003405c800a801b007c1418c9903a6325c05d8102801700d40258005008a004401e805703de05e40b0800b001a1aac00f82830f3a1d6c3c88d030b421c84022800305e200f401b803500960014008805703de0584005800d0d56159c002801f2086185a006c01f05063314655800d07f5002e01e805702f205b41d5804500061c8437386eb0dda0bac02f8ca119fa002c178842080bf00f41d5801f009600d400286ab20861ba437386ed1faa2e0c3098a9a80af01140018721207d012e00f8005052a0e6c02586e70a05012e00f800520861b9c3768fe1020100f600f80050529004663a803d18ce0044022800302e6133a01ec057009600f202bc011008a133c001404b82f231d201ec119007a004463c8035000a31bc16d805f18fe011463581fb1906012c27884f309f231f4632808f008a000c002801f0e520a4414a84cf099205a421584e72136045c12889928097011401e8c7f000a31bc02f803505b631ac0fd8c830022000c00f8295099e0e6c1d5816918d207241188c87017631dc241836b15f100f601a8c7f0d563212008c03d046610dc63f80350dd21b9c64286ab0022318c71f8c5a808b001400f829109361ba43758045009631e463f876b084631ec2538c848097011463f84b319090116022804b19de066c67f404b808a126c07b86e90dd6001400f874f200101160af803d800a01aa01ac01f19b631cc01a84bf19bd00d601a801f18e60014660801f19b60a0c66a817302b605b466e8ca9196200340e483f900e900d600f8c9b017200d400f8c73000a330437586ed0dce007c141872119aa0eac21083f9001a32a40b481610be500de37486e70dd6277c60a403580061c84178400b8b3200d2002c005003e1ba437386ed0016336c67f80330022011406e8037047a0abc62d8cd106123d9c1ca8b82806f007c002800b19fe011413d87290e4e015c01b82ce8017001401e8045001600dc37486e70dda01bc01980110042025c1cd8fe10095025e00886ed0dd21b9c019801f047a316c35586a501323382037c01f19be32fc1578cd280170114002800b006f0e6c7b3400b807a007c0058283000a1ca439382cf00ae337c65f8cd3006e126c50c80d50926341431c8cfa806f007c00287290e4e00f4167805719be334c16c800b197e00dc18786a90132341202bc6e90dce00444944045807a007c14b403d800a09ec67486e70022038a005c00b04f631d2005c005190a004437386e9003e31cc63f86ab18b625d4376803301e21ca4393829718da032c117823d05ae0b3c0e38f6718fa09ac1bd851718ee) (ReplayFast.packedGroup 6 0xec0ae81d9068a0564000815f062202e40ba81171daa08cc21b8eaf04221da40a940b987c20f8c1ec854b033a08640c390810b861cbc05c42438282058411e9203022e18542b3802283b304440b3814107f638f40f7815f0002008411e811706a6008c363859506e100ee1ef86fd007500fe0b0854b0222059c0ec815d07be1bf4016858d007700ec1648333007e1cca11acf5f05e907661a283c920c2054a05cc3f703b21ac2045c0b90115008605c802083bf02e40ef402581720092109c0b90425019e05c806680f702e403d40b5817202d2118c0b909b508be05c8bd0845702e4117422981720e0a113c0b90721016605c8058844302e425e416f817205ba10fc0b90745087605c8488842302e4444420f8172221a103c0b90841080e05c84ea83f702e443b41f9817221ca0f8c0b9101d07ae05c883a83cb02e449241e3817224520f0c0b912f5077605c897483b702e445c41d5817230ea0e9c0b91665072605c8ad4838f02e45c541c381722f6a0ddc0b9163506ce05c8a46836302e455d419b81722f920c9c0b917ed061605c8b60830302e45fc417b817227320bcc0b913f105de05c898c82eb02e44fb417381722a6a0b6c0b9151505a605c8ac882cf02e45c441618172307a0afc0b918c5057605c8b4c82b702e44b94159817225b20a9c0b91871053e05c8b28829b02e452a4149817229da0a2c0b9144d050605c8a74827b02e441f413b81722872099c0b9136d04b605c8a5e825702e4505412981722672091c0b913c5047e05c89ae823702e44ec41178172307c49889f6822702e40248fd10041044605c869f169a0f1408788c700ca2172087c6fd0e660f64015410b8c9e000a04fcf3301bd019605c802d0652042418e810b013e008411e808b00ca295c498821280cb02e4016832902120c74085809f004208f404585af0006110c032410b817229dc3418a74813f02e4194808b013e22242ff802d0316042204fc0b90652222433f907d005a042418e83270232049410983d1040e027c1438180813f47d47578677013d04260bb81008207064c00340fb8aaa001a017c345005d03e634184d7233a3dca07bc5d903b1031622880c481af172400340bd8446001a03ec2590f4901c61048b990b4e122c09a815307b9015e21f8002806f165c001402180422e0c01b800f13d900de02b802d15ca035c0038c15185e15440108b830ffa165c01b40578042231c5c1402181ee015c0f7807d000e008460a854b017a27b40818abd0ff9015e05e89ed00423054092810a8043169c081873f00422d141ef8d06804301f412d80fb00fa040c05e89ed14de0e6c1a285a700ae1cfc0388bf1012a384c01083d907e20fec693842903de3742010c39b136600846208c2f0006416c07c410380fa03ec5378c5b009e38f45a283d9068a040a02bc0bd00fa03ec537895103ba015c62d804f1c7a2d141ec81039366096c8f2802081f701f40038c59185e096c2a88f7702062fc205ec07d000e30bc2a8825b079631647bb8bf1017a288c62d40d780fa2e0c463807d17061d0c10a818500fa2e0c6178c15005a2b9407d90fd01ae000a03ec10913da043c0f7802d15ca03ec03e8c151daa1fb421b8595185e165c861800280fb01f406cc73f159501f60168ae501f625442aa85a710ae456c5a28c2f07360d6411980d900fa240c108410f81ee04244f680fb0217456c0858b4481b3155400183450b4e0e6c715885701b2008420a813d0539042e1fd83d9034e06b40c38ea1239a29ba07dc0fb021330bc0078b830df604241ec83df10962d12084c7350ba61f9c2688821053206540168c5903662062083c743041e1292081c3c9017a316c62c8a23185d015e2d3805681f727b408c8125230e305207bc02d15c9031623281068143028460982f3018903d603f87a0818b09f462d40a1814203141cf827d1841031605086790792000c700892118410286129867901420a2407a80c50f4103d61538c9e81d70a241a282e7224103a67888f0b0b723a02071d10101bb02e45ba4055886e1f8a002c00500a90366002821e81ab00141b140cb800a23da05ec005105102ce002869a8163001426c409b800a2ed204bc005227d02160028e7480ff001445a406f800a3f9a035c00502150146002872c805f00143724029805e00a421740438a520b52015c3ab11a1001e8808006803f194c0014007817200ac62180510466010c00f8c4f0cea001c1eb8321059e0a6435d867f247e313200fc0510056310c037806b0056310c00f8be90c1a0574626406f80a201bc0158c43005a01fc5be8add009e2cf40018233023e034a03fc05100de000c119826f008501be037802b1886313c32c801f17d21104035406f87da010a035d1a31899014600f8be90056310c0168add029a31340158c430bf2000c0168add003e2fa41ac84c10c2a0464606843720fd010e0168add003e2fa40158c43000e299c11e83530d96185421b8441088a000c8428c0c807b08f43b84035886e11040ac8002805700b40158001189a313c0288b7d0002313c56e8035009e2cf201ac02b189a039c0f5402b8056313c5338007006a00f41f48e3d16f900f601a802b189e31343418fd3167900d61ec80351282001a01ac3d90056313c6268683000e0f2c533801f17d22df46b98309068a0eec14c866d058a)) (q (ReplayFast.packedGroup 6 0x27404781610106057c04f4083820e06dc051808f013a020a047c103000e05440d74083820e093c0b084cb001a056c1e583c10dc61b74370834502ea001c2688e7101be02ec7ab82fb0c920bd2021c02d017d00767af817f011e000408381b7001a020c1e582f5042202642fe801d03b219ac14c8253008604ba129c6f904a504be09783970b6e28f20ecc5fd0df219ac14c81d904a7070c7ec854b07b21a2436741d9825e066c0ec85d51ea505fe0478001001a020c2e98f5f05ea08442fe91590461037e1e583c1077e07b41da408f820e06dc1e5815b011e22440af81610bce01340df809d01be0a9402183c1158a1b8c1a58175152e28f2047c15b079609440818007011e1b7c2188254824f48fc010866b0bfa0bd433684d10bea0f2c0ad825302ea1b8c0a8812716f605fc12ac679035e131451f862082ff0f2c0ad86e307820ef417b8b7b0db63e6c0b0896102fd094e177825182b6064a0e7c18f039e25f4611424f82b609361048c2284930f6434f917f0801091e01b8fc6821f04243984065846600b43f184371d5e0084222805a80bf017c010400fa2fe00b4463800f078a217434f802500ca043a122c10100ea06c2121c683030108ee2fc8615234606641154227a07a0032111ca230019088611084fb00b508863b881b1043304ac88d8128841f03ec2bb410b85ea042c010420b8e0e05fa102c02d03fe029c30841ff8362232c0d941fd8362000401080350441075e0dc81730e8608542f841b9817e04ac0dc81011c7a02fc09581b902020c240eb81df05720a641ec81fd03de0f7c0b6834502aa0eea0fec1b903fa04020dcc0bf03ae077c09484e503520fec0c383d907be05b41a283bd07fe1cac0dc41d783ae04044b381ef051e0ffa0ebc0bf02561a8c0eb8187021237bc0b683451c7a0c441ec81ef02aa0ef20ebc0bf0256075c080831103de042490c8ee50bda41dc2ca85a703ee07247cf816883fb02fc188812a83af04a44b3867303de06a404881d68007127400141fb8a76000a0fbc4b3000507d6250800283b311f400141998cb2000a0cbc5b50abd06562da84ec800f172c00341938b9a001a0bac5cf000d059e271800682c31774003415f8bbe001a0aec199000d056e0ca800682a3156c00341278aba001a014c01b0051029633b80a480870f2c02140bf817e0fb408040bf817e0084351815b001a042409382f501a61be46da815f03ea0882093c6a3021202fc010800d1fc613442fc815b024e05b437e8def213a05cc2e983cf03fa04e2093c15b024e02fc3518021001a04240ae80030cf63f8c268850b086e054471f415f8cf63f8c26891a3074a17120aec6a3021202fc010800d1fc6134432c91772346082c0d8415b801a001c51181c8824f06c435180bf004204248bb800302b615540e486fb0b46458c42b844d1b9e049a0adc00d017e00841e485f902d207242a486fb0d9e0cc409c40bf801a000408480bf02a6001a0acd08b05e9054e3b481c8817f098c0b981010cf207ec90f816d03921bec39885d31d22039c17a80bf10c900be2ff8707005d050691f82b7251e0084119899b05e901de03b82f48273447c88b8800808f0f7c02383fa822f169c42c407380e6045c6fb82af1c05045e11d83a6822300b409440e1805a06c205fc55b010902e67c882c2814f110400140739d5a37a41588eb480b706c411e81b280870d34172403b879219e4053400d80e600ec02d8555001a010c33c815b0792029e2d381ff048e215c05f407380762e6402dc00702a61754021800102be016c8f282f480b700347af80438222059c0a9805b02ba0f7c0218e4b000d010e01d8043032602e40af811102ce0f7c68e82f5001a01140ad8555027201cc3d0405b8076010c0c9800d008a056c02d80070aaa04e490a80e10ba6088c74881970cf6094418980a681c300ec0218193001a011405c805b000e04e42aa815f02b6479407a82f480b702e40a9815f0baa016a021c04302be02e61f6800c80870084016858d008605d40888167009605740a9803b00b6174c2ea80798efe001a021c11102ce003401d804b02ba0fb40af804303de169c532805b82a61bec39a873107b22664107404387f60f648e68999030e0bd406981a91b6a13e444c400d8222059c0a080b902be01e40ba800d0042058c02d400d80f205d40218193028204440b380b902be0c2401d800d110208cc070400d80f205d40218193028204440b380b902be0c2400185391102446c1028233086e3abc0064079828204440b380b902be0c241fc811102ce0f7c0ae834507b240e400383cb077a061c9298152808700ec088816702b6045c0ba8043067a05641ec83df02ba0f2c0248113226601e4010872308c61f820acc0b902be04440b38e3d0281045e01d85a7005a00ec05c815f028204440b3858d02c607fc01040ed9196008205cc141008600ec0008021127a016a021c5a7007700b40b0803b02ea16341138ed50fda10dc56b835e807704440b3803b02ba0f7c02180b88077010c01d800710960f6405cc1d900b5010e021815d022200b42c681670afe013c0af4043822200ec003819d02ce056442583d90afe057c0a9803f8df60fe41fd87350e6603b418281cd008500ee02d803f0172008401d86fb02a502e60a0823d03ee090a01dc11102ce05842a5803f0282) (ReplayFast.packedGroup 6 0x2ae0518178814b0d3c0dd805b1fc10156901802106b208cc1aa86c7016e0acc14c83ef068a20bc1dd81870e5606ac31180550235028e08f804f0265028636583310d8e04e2048c299016d023e8d1800c80d705cc038924d037101a601680a280af0f2c02b81190412056c0de405789e2003402b84d7026a122c04890a080af003401c81190302135c1049071237a174c0c381550379014e0c08119069e067405a8eff01e603ec21b8ef709ae0032028c1d5038e18242b081e10142140c1ef803b1c9603ea026c2eb045e0132007c0bf025605a427881f90ba6072437d85490e6a1cc402883d9001e05cc1f180530ada15a401b805706f224e409481df03de3bdc88d811d03520ffc28b818d1fe2030202bc3450ba604048f289b305e9014e2788052801f1524278800e80a305a4278816d0dfa01442e98fb50e6201c4007c00f0ada014e0fe810880a305a4029817300a2015c2b480370391014e007856b0b2a067c0eb4051837201141bc8100809b015c2b44045a43e003200ece3d0259004602680d5001a026c0088017802e00742818d3f03a900765118044802f071c51180dc802301341a283cb00220ef41ec80971e62005c71e8e4b03a9005e72580dc8023061c0088069009a001400d8017210242342e984d1014a143c28591bf086e1c642f64017830e00b404d80d5001a013400880690a96025c1e58f73030a06c403581808023006c00b8233000a014430e86e10021005e01680d5002e10b400d401780362fec04b83cb002e04641ac8173020238f47b183d9205201c200bc523009a006c002805117f60f2c00b91c1030e00340478f7301f2007200bc01708d20e5c2be86210bd2014a051d273020101c60b683df02e501260638201031e466200dc01b004200140244033861213ba011c10105ea00cc116401b804200141e580230b2a01c40ad804d0e46028c371800702ea484400d91c1015a452a051c15b07962dec1de83c1156a0bdc00c91c1015a06fc4b081610bd501c605180e1012e00140108023014608f403881c30f9a0d62038c00500e1028e010800d012e0f2c26b80a3047a423c1a982990d9a0cc407240a38132028a054c02d02e5028e01681c8813311e40064097800a025c006812d0aa202640108049223a06ca04cc097000a04b400680011446052204bc15b0796003404b82f50d0e1be49478fc10e65025e002804d0106056c04b8099004219f40658595013e053401b812c813f03ec05e81750aea058484c4099800a013404181b302b600b409583cb0ce217fc0a480750132053404ec0fb10d1026602b818b1c6a140204bc005009a020c0ad802d025604f41e580970bfe11bc13091c1029a04640c54097809a020c3918005027a008433e80cb0b2a17ac727816107d5020e3918005022501ae1a283091c7a0f641dd829922fa008403582f522320032035ceed1ec501a600283cb029a00b40b4809b00720354175830900d2008411e8fe1029e0d1426e80051c7a0532034c08305ea00b40b4800500a20f2c2ff91f50466092c30d8fe1029e0d14383907d186202c403580fd00d1020e002814d013600e402883cb0df21a1406a82eb23fe1ccc170814f07b200841a283bd0322208c00f9218809b056c026805181aa06da026c0050796013436f86e10db2025a026c3cb009a05d437183bd078200140da83d90db6026c0f4809c809b020c06a83cb00a2001404c800716e2179c0df804d00120f0406f8a5b0192059c0574009879600247d4816712ee290a04cc083000a0f2c371815107823e6c55a84e9055204c47d48961004206fc28286208107035404d83cb000a036c0b0800704a21b8c295852f077a440c55a83d901660272037c1cd0b1d00762a881d4800b003401680bf00de00741ec80051c96056a037c01d07b200140ad857f020e038c0ea818302e2066a00ec083003a151c434401d8106007401083cb00de0eec198834505764904006406f820e00140ad81b70afe00740108299001a17e403782a70cf602a40628512811f066c12187688107020c4ae8299003a00842bf800502b6023c00681871ee617e4337923f09a2137c121408f801a152c9218038810700140ad81070afe0cfc1a280bf0106152c1758039009e053a045c243030a37bc0dd4083803a0cfc05f800507720d14198815b030e008400685f906a63dcc119889f202206ea002c57f003a00841e58083000a0efc14c800d0bf20934037406385761b3c2a881d501c6011690f81d2800b001403180450bce308a031c57f003a041c00281ed0106008404580cd0c7900160028869049a0824404811900c60074041857f0042022e1a28f97001a0a642fc806f8cd6454c12140638106080c15d801d004200342fc806306621b3a031c01d004200342fc857f1f2e0a6401680bf00c619ac3f1808a80c7490c10f400587b2020c2bf8107036e00741e586db0dc63e5c1538063018e036c755820115ce073c0268115027e023c0d78005013a01bc05540638dc63e5c36f86db07b2020c2bf8107003a0f2c8818063011e02642138557013a027c9368120813f03a41bb81e8813b0bd41088fd88133020c3718107036e0f2c7cb82a70132028c0d78209022902660e0813f021a065a047c4310329018e3718f97079619ec0548063147e144a041c3cb2296041c0db83cb0146))) (q (q (ReplayFast.packedGroup 6 0xb401c83d90042008c0bc81291196028c4cc80d280470084011816300a20032011c03907b201c44cc8022803b00e401b805507b200840a2812d029205dc1f083e307be04ec016812b1332018417a80d3090211fc00e403780aa000c01c8021006e05141f083e3005a00e40d981450d460014095805900b6017c1ff81ef01b1017e0d9806100be1404110851f0101017e03085190595016e01a800480b3001401a8770806f01540018021000a00dc091817b005a04a411e803106a600f473085d508f20cdc19a84f71be20a8c87b40378006008402c805b005a00da02dc00300aa00e40c283e307c20084002805b03de1e6401681f503fd016e0108039000a066c0c283ff060e00b40ff81b100b608343b4803080b3008402c80a7086e11dc00285a91b3d0166351805500c2008402c81cb22361464077816502d60b8c15a87c7011e14642a2405980aa008404a80610072446c77b8519083a06a40d681d101fe016411f8237047a096402f83ff0151017e16e80f1010d016688d8f2b1102185471f80f10bf61dd202ac0550006005e02b80390042001401d80e30266061437d8e4b012a1cd42e98035002e134427f403b8042001401d802d0b4e24f40e4403b8042001437d8e4b0e6a03ec2e992730075015e01c8005028a04b41fd86fb03de1cd42e98cc880ab000c02a404d800a015c0ea8e4b0099015e01c80051c7a038c72580fb24e602a202ac021001a0154096876f0291015601c80511c7a200437d80e280a300140c081d508f2013607d80688007001410b804d0006014402a404d80ae010c026405780a2010c01080570292232c0be405780a246e40064055811e0082028c043000a085c010819903ea0134016817d04561dc2026c0210342050c33f84d11fc6003200ec6130472090400e8cb30599010e01c8024807f04640e24039918e001201bc1b100b61dc2018c0fb24e100ae1c58004803f05240c0809502f1005e07d80d6801f00c40ae8006800b001410a8743078a00ac12485f080170bd400f8898800b005c01b8005007205e40be80591daa1fb421b859503aa430c1234005801a003c0058005030a00b401b813302e6081c0718043048e055c010403b805a06e200ec30d03e60ffa002c017006e001400e81f102ee084c0918ee5007e1bec18883e307c203dc398401d805a00dc005800d002e0014007801d048606cc04581b1024a015200ec02d006e005c002800b001a0074010803b0086058c0964043808610dc2a485f90d061bec3b48fe30d9e1cc426883310ba6064c09c81870e5623cc852401d805a00dc005800d002e00140228375006e005c6f7801d007706e40e485d30df6043a00ec037002e00140928247025a01540e9400b801e00340e18017043a001400586fb05d6053418480370236078c0168169015e1ccc398814102c60f642ea8299004206240ae882e801f005c006800f05d60874002814d00160c2437d8ee50e6201d42e9837f07fd003e01d8017001a001400788010df60072007c03b001a1a0c6f783e307c200b401b804d0372054c007404d802e00142788037009a061c028854900ce42940914051806e0144772853d0a6e0c4402b812503e20b5202bc56d06aa1b2c49a4051806e07ac0bb8229214a0d642b68cb3226e02dc0499125087201f2026c3d9006e005c002804d045204ec048882e809b0f6418481e7053220bc1e180ab0662250a01dc00d002e00dc3418133000a051407186fb0a921cc402685d3005a05cc1bf8666806f025c01d803701c61bec0284037807600dc00d83cb00660032023c01f045900ce1a28033062208cc84581ef04160bd201dc01702fa005c01c8037007600441e58345010600340c0805721160d6403282f4806f067400b803700be07740e3850303aa0ccc023405f8022020c15d800d0796025c34180510612487c0dd81d303ce11e4399829902b629aa028c00d0d06004404183cb030a038c23c873302b63f0409340458d06003201bc0a9002e00b4080804502d9005e01b8017004a053200bc037005a05a40008021002e00f201bc051002e00b402f8001003606e40e485d30a921bec2b4806b0e6a00dc1a283d91366310202fc0010042006c00b802d0ee208f4012807a80a300b40b98017004a00040a2803d0041005e00b83cb00a1005e00b843700022b5c02f4017804a00b40a68169000200844659203002e000421b839b15ae04840fa81f7044a230a028c09b00361c8c39d4043824a39f201dc1370009001e0ba9211000d00961f68004802f00940258206800b001400b8021001a00ec1a2802d0d0617e41e482ad017e3f8c91f82990272257436386fb07b20d4c07181e50e6e0fe41fd821b0a420c34037403b801a00143418017004217e41e482bb1fc61cc426885d302720284371806301ad001600b800d00420014156817903ba00ec07382f5005a02fc659804300b200e41ac87e3048210dc10f843d0cf609d4285404383aa010c2a380fb0baa392c12e85bc8087078404280f48077005c01081c70a06012c0be40178086005c01d800d01ce08d201dc00d069e000405680b0802f00041a783c9001a005c1a280eb02b1005e0568005001a02c415d801701f6014440083d9206a00ea056c3c9015902c601c80af85d6487c0a740ad800a02fc055812522b60d5428180a10019) (ReplayFast.packedGroup 5 0x4c07d84190022005400f80950016077a00bc003000200440bb8179008a3b92005c04f027600bc0054015800a004c07d8501086e387a008c00500260272004c00501f600e400883cb00f2056c0248343013e05842f28175233244d400480c901bd004e0018001001e00540228153001e004c00a8045000600140278ee50ed2066c0e98075001a00cc3958680802b075404c8180802704b404c81b2801f00ac001c01b005a0064021800f0baa004c00182270365000e00780210032175400a85510b7a1bec0018593020a061c3b4867f1eca005c1f183df07b2008c012801d068a43141de402580ba08f4901877106a6010420d83350172052a00cc0430042004c002819b025a008c01681c9006a00f200bc043001e0054725803b0259003e021800501f60064816800f000a03ec00a8019002600842d1898722c61e6442b8119089a005c0f783d907fe0c040129273004e06b40884027805a077a012c019000a1e242e9879903de04b409e81770df6069c52d8731030e19fc1de872b151d003e00a8043004a008400280fb0032004c2d1916310ae10dc2268023027a05246da82f5005a04ac027813b00fe003a012c00501f640b400cc02d0072009400d801300321a8c00a8021006204a40e481f9036207f4095801d03721bec10c85d31dee145c0fd803b0e620f641f183e1004e0afc8d191930d2100c60108031007200940098037014a029c01e4037804200c400280ed021620949394031807200940098019002a00840d980570096029c1ec813b02de009e4cc810a8033001401c8025003600b42d3801300420014011812d029206cc09581770032066403a80a702320814280820f0d92068c9144023802600540108023009900660098021029206cc0cc80a721e1005601c8025003600b401c814502e6008411e8005007204cc00981851e560a649398039000a038c37180fb1c9617548098fba802700e4012802d000a085c00180390b4e004c00c8031004e023400a80890186033c0688e2d04be0cbc24880728063001408b85a70026006c01c8217006205cc0dc81c9003a1bec2e990590e6219fc05980768063006400285a70036008400680310ce61cfc9018df5034a01b408c84991dfd00c600c8021047a001410b823b007e0d6200cc0050b4e04ac09e81170032001409686fb027a00e40a2801300060084025813b006203ec2ea8e4b1f760f642a38593030e12b40a381b5081500c60028217004215d403f843705ea042c8c940038036000a00ec039057601aa001c0430006008401c800500aa00dc00e802301c604cc0e38185005a05cc465823d0062220435387688047)) (q (ReplayFast.packedGroup 2 0x88c0ba40078006001400980fb001e004400080290832002c122801500ea05240bc801f00a606ac0c38006802b003c0018001000a004c07d8419001609140d98181009e06ec017804705e9002e00780030002001400980fb001606cc0d88181009e3b9471e81bb005e1cbc118400b802e003c0018001000a) (q (ReplayFast.packedGroup 1 0x1c01c8145000a04cc07184f108f20022002c039038e038c0ed8095000600141308075223613f421b84d10016088c07d400b800a15ec08c81ab030e) (ReplayFast.packedGroup 0 0x2202010c01680030072001c000802b030900060018001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30335 : (runProg 6 (evenMask 217) (s30335,get4 s30335 0) p30335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h93 h104 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30335 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4103,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 Z788 112),Z5197,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1633,(R (R Z5757 u107 107) u117 117),Z1633,Z1633⟩,⟨(R u121 Z2541 121),Z6983,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4328,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),Z5319,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1782,Z6014,Z1782,Z1782⟩,⟨Z2826,(R Z7354 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z395 1),Z4571,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,(R Z5445 u107 107),Z1182,Z1182⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6686 u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3034 57),(R Z7732 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4924,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1384,Z5640,Z1384,Z1384⟩,⟨Z2196,Z6833,Z2196,Z2196⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4215,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z828 1),Z5237,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1680 u161 161),Z5786,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2611,(R Z7020 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z289,Z4424,Z289,Z289⟩,⟨Z1046,(R Z5354 u107 107),Z1046,Z1046⟩,⟨Z1821,(R Z6150 u104 104),Z1821,Z1821⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7469 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z457,(R Z4610 u107 107),Z457,Z457⟩,⟨(R u84 Z1221 84),Z5467,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1992 7),(R Z6729 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3200 126),(R (R Z7757 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z654,Z4955,Z654,Z654⟩,⟨(R u84 Z1431 84),Z5669,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6860,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4253,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z884,Z5263,Z884,Z884⟩,⟨Z1724,Z5825,Z1724,Z1724⟩,⟨(R Z2661 u116 116),Z7127,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4475,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z5376,Z1105,Z1105⟩,⟨Z1838,Z6406,Z1838,Z1838⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7547 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z485,(R Z4678 u117 117),Z485,Z485⟩,⟨(R u121 Z1270 121),(R Z5495 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2053,Z6764,Z2053,Z2053⟩,⟨(R u126 Z3305 126),(R Z7813 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4997,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5696,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6881 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4295,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z5287,Z917,Z917⟩,⟨Z1754,Z5866,Z1754,Z1754⟩,⟨(R Z2690 u20 20),(R Z7276 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z336 7),Z4506,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5404 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1899,Z6530,Z1899,Z1899⟩,⟨(R u121 Z2962 121),Z7642,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4702,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1338,Z5606,Z1338,Z1338⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,⟨Z3372,(R Z7851 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),(R Z5026 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1562 63),(R (R Z5721 u107 107) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6940,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4108 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 (R u76 Z797 76) 112),Z5205,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨Z1643,(R Z5764 u117 117),Z1643,Z1643⟩,⟨Z2560,Z6991,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),Z5324,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,Z6046,Z1791,Z1791⟩,⟨(R u63 Z2839 63),Z7377,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4576 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5450 u117 117),Z1197,Z1197⟩,⟨Z1969,Z6715,Z1969,Z1969⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7741 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z620 u29 29),Z4932,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,(R Z5648 u117 117),Z1390,Z1390⟩,⟨Z2207,(R Z6841 u28 28),Z2207,Z2207⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4224,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z5247,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5802 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z7026,Z2620,Z2620⟩⟩,⟨⟨Z293,Z4447,Z293,Z293⟩,⟨(R u93 Z1060 93),Z5360,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1825,Z6190,Z1825,Z1825⟩,⟨Z2888,(R Z7502 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z469 76),(R Z4616 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1226 84),Z5471,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1997 7),(R Z6743 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3206 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4961,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),(R Z5675 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u76 Z2283 76),Z6865,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4264,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R Z5268 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1731,Z5830,Z1731,Z1731⟩,⟨Z2665,Z7179,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z4489,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,Z5380,Z1118,Z1118⟩,⟨(R (R Z1867 u104 104) u116 116),Z6446,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R Z7588 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z512,Z4683,Z512,Z512⟩,⟨(R u121 Z1277 121),Z5501,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z6772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,(R Z7824 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z5007,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5702 u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6897,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4300 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z5298,Z943,Z943⟩,⟨Z1758,Z5962,Z1758,Z1758⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7300,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z340 7),Z4524,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5409,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1920 u117 117),(R (R Z6562 u28 28) u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7668 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4711 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1355,Z5612,Z1355,Z1355⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6811,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨(R u71 Z748 71),(R Z5043 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1582 93),Z5730,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u112 Z2499 112),Z6952,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4114,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z801 76),Z5212,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1655,(R Z5775 u117 117),Z1655,Z1655⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6996 u28 28) u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,Z4351,Z247,Z247⟩,⟨(R (R u84 Z1019 84) u116 116),Z5342,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1813 u107 107),Z6074,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2848,Z7428,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z427 65),Z4580,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z5455 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1975 u110 110),Z6719,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7745 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u93 Z631 93),Z4939,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1422 84),Z5657,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2213 u171 171),(R Z6847 u28 28),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4236,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,Z5252,Z859,Z859⟩,⟨(R u65 Z1703 65),(R (R Z5807 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u179 179),Z7064,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z297,(R Z4455 u117 117),Z297,Z297⟩,⟨Z1079,Z5365,Z1079,Z1079⟩,⟨Z1829,Z6306,Z1829,Z1829⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7510 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4635 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,(R Z5478 u107 107),Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z6752,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7789 u104 104) u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z680,Z4979,Z680,Z680⟩,⟨(R u93 Z1476 93),Z5681,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z6869 u104 104),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4274,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R Z5273 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1743,(R Z5853 u117 117),Z1743,Z1743⟩,⟨Z2671,Z7195,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z326 71),Z4494,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,(R (R Z5386 u107 107) u117 117),Z1125,Z1125⟩,⟨Z1871,(R Z6474 u104 104),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4688,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1296,Z5587,Z1296,Z1296⟩,⟨(R u57 Z2095 57),(R Z6783 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,(R Z7830 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),Z5015,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1542 126),Z5709,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2347 u125 125),(R Z6922 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4304,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z950 84),Z5305,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1762,Z5982,Z1762,Z1762⟩,⟨(R u126 Z2809 126),Z7313,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4543,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5415,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1924,(R Z6622 u116 116),Z1924,Z1924⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7680 u104 104) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4715 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5620 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2164,Z6815,Z2164,Z2164⟩,Z3388⟩,⟨⟨Z761,Z5048,Z761,Z761⟩,⟨(R u93 Z1591 93),Z5741,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),(R Z6972 u28 28),(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4207,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z5218 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5780,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z7003,Z2605,Z2605⟩⟩,⟨⟨Z269,Z4360,Z269,Z269⟩,⟨Z1023,Z5349,Z1023,Z1023⟩,⟨(R Z1817 u107 107),Z6118,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7448 u28 28) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z440,(R Z4600 u107 107),Z440,Z440⟩,⟨(R u84 Z1215 84),(R Z5460 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1984 7),Z6724,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3119 u116 116),(R (R Z7749 u28 28) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u93 Z644 93),Z4947,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1427,Z5664,Z1427,Z1427⟩,⟨Z2245,Z6855,Z2245,Z2245⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4244,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z5256,Z873,Z873⟩,⟨Z1717,(R (R Z5812 u107 107) u117 117),Z1717,Z1717⟩,⟨Z2656,Z7078,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),Z4464,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5370,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1834,Z6370,Z1834,Z1834⟩,⟨(R Z2926 u116 116),Z7521,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z481 76),Z4642,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1251 57),(R Z5484 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2042,(R Z6759 u104 104),Z2042,Z2042⟩,⟨(R u126 Z3301 126),Z7800,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z692,Z4991,Z692,Z692⟩,⟨(R u93 Z1490 93),Z5685,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2310,(R Z6875 u104 104),Z2310,Z2310⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z4284,Z88,Z88⟩,⟨(R u84 Z906 84),(R Z5279 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1750,(R Z5858 u117 117),Z1750,Z1750⟩,⟨Z2678,(R Z7253 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5393 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1888,Z6510,Z1888,Z1888⟩,⟨(R u121 Z2955 121),(R (R Z7625 u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4698,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5592,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),(R Z6791 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R (R Z7844 u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),Z5019,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5714,Z1553,Z1553⟩,⟨(R u63 Z2418 63),Z6931,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4321,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z997 84),Z5315,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1767,Z5998,Z1767,Z1767⟩,⟨(R u126 Z2816 126),Z7336,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4560,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),Z5440,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1937,(R Z6654 u104 104),Z1937,Z1937⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7705,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z591 76),Z4723,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1373,(R Z5628 u117 117),Z1373,Z1373⟩,⟨Z2186,Z6822,Z2186,Z2186⟩,Z3425⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z5054,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5750,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),Z6976,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 (R u76 Z791 76) 112),Z5198,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨Z1634,(R Z5758 u107 107),Z1634,Z1634⟩,⟨(R u121 Z2542 121),Z6985,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4329,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),Z5321,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,Z6018,Z1787,Z1787⟩,⟨(R u63 Z2827 63),(R (R Z7360 u28 28) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u1 Z396 1),Z4572,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1184,Z5446,Z1184,Z1184⟩,⟨Z1956,(R Z6694 u116 116),Z1956,Z1956⟩,⟨(R u121 Z3046 121),(R Z7734 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4926,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1386,Z5641,Z1386,Z1386⟩,⟨Z2198,Z6838,Z2198,Z2198⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4216,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z5238 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z5792 u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),(R Z7022 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z290,Z4428,Z290,Z290⟩,⟨(R Z1049 u29 29),Z5357,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1822,Z6158,Z1822,Z1822⟩,⟨Z2878,(R Z7472 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z458,(R Z4612 u107 107),Z458,Z458⟩,⟨Z1223,Z5468,Z1223,Z1223⟩,⟨(R u7 Z1993 7),Z6730,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3201 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,Z4956,Z657,Z657⟩,⟨(R u76 Z1432 76),Z5670,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u112 Z2279 112),(R Z6861 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),(R Z5264 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,Z5826,Z1726,Z1726⟩,⟨(R Z2662 u116 116),(R Z7153 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4476,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z5377,Z1108,Z1108⟩,⟨Z1846,Z6422,Z1846,Z1846⟩,⟨(R u57 Z2939 57),(R Z7550 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z486,(R Z4679 u117 117),Z486,Z486⟩,⟨(R u121 Z1271 121),Z5496,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2054 u48 48),Z6766,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u126 (R u112 Z3306 112) 126),(R Z7817 u116 116),(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R Z704 u110 110),Z4999,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5698 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6888,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4296,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,(R Z5288 u117 117),Z928,Z928⟩,⟨Z1755,(R Z5869 u117 117),Z1755,Z1755⟩,⟨(R Z2691 u20 20),(R (R Z7285 u104 104) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4508,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5405,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1902,(R Z6538 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z7651 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4703,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1339,(R Z5608 u107 107),Z1339,Z1339⟩,⟨Z2140,Z6803,Z2140,Z2140⟩,Z3373⟩,⟨⟨(R u71 Z742 71),(R Z5027 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1563 63),(R Z5722 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u112 Z2486 112),Z6942,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4110,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z798,Z5206,Z798,Z798⟩,⟨Z1650,Z5765,Z1650,Z1650⟩,⟨Z2564,(R Z6993 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4345,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),Z5325,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1792,Z6054,Z1792,Z1792⟩,⟨(R u63 Z2840 63),(R Z7378 u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4577,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,Z5451,Z1198,Z1198⟩,⟨(R (R Z1971 u104 104) u110 110),Z6716,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3071,(R Z7742 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z621,(R Z4933 u117 117),Z621,Z621⟩,⟨Z1391,Z5650,Z1391,Z1391⟩,⟨Z2208,(R Z6842 u28 28),Z2208,Z2208⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z5248,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z5803 u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R (R Z7029 u104 104) u116 116),Z2623,Z2623⟩⟩,⟨⟨Z294,Z4448,Z294,Z294⟩,⟨(R Z1072 u117 117),Z5361,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1826,(R Z6214 u104 104),Z1826,Z1826⟩,⟨Z2897,Z7503,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z470 76),Z4628,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1227 84),(R Z5473 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2016 71),Z6745,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),Z7769,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4962 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5676 u107 107) u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u76 Z2284 76),Z6866,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4266,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z5269,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1739,(R Z5832 u117 117),Z1739,Z1739⟩,⟨Z2667,Z7181,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z4490,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5382 u107 107),Z1119,Z1119⟩,⟨(R Z1868 u116 116),Z6450,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2946 57),(R Z7590 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4684,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5503 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2089 57),Z6773,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,(R (R Z7825 u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),(R Z5008 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5703 u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6900,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3696⟩⟩,⟨⟨⟨Z141,Z4301,Z141,Z141⟩,⟨(R u84 Z945 84),(R Z5299 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1759,Z5970,Z1759,Z1759⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7301,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z341 7),Z4531,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5410,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1921 u117 117),(R Z6566 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7671 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4712 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1358,Z5614,Z1358,Z1358⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6812,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨(R u71 Z749 71),Z5044,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z5738,Z1584,Z1584⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),Z6953,(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 (R u76 Z802 76) 112),(R Z5213 u107 107),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1656,Z5776,Z1656,Z1656⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6998 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z265,Z4352,Z265,Z265⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5343 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1814,(R Z6082 u104 104),Z1814,Z1814⟩,⟨Z2857,(R Z7444 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z5456,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6720,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7746 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z632,Z4941,Z632,Z632⟩,⟨(R u76 Z1423 76),Z5658,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2215 u171 171),Z6848,(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4239 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5253,Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5808 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2639 u179 179),Z7067,(R Z2639 u179 179),(R Z2639 u179 179)⟩⟩,⟨⟨Z298,(R Z4456 u117 117),Z298,Z298⟩,⟨Z1082,Z5367,Z1082,Z1082⟩,⟨Z1830,(R Z6342 u116 116),Z1830,Z1830⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7513,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4636 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),(R Z5479 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),Z6756,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7793,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z683,Z4981,Z683,Z683⟩,⟨(R u93 Z1481 93),Z5682,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u76 Z2288 76),Z6871,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4276,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z5274,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1744,Z5854,Z1744,Z1744⟩,⟨Z2672,Z7196,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z327 71),Z4496,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1126,(R Z5387 u107 107),Z1126,Z1126⟩,⟨Z1874,(R Z6486 u116 116),Z1874,Z1874⟩,⟨(R u121 Z2951 121),(R Z7596 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z531,(R Z4694 u117 117),Z531,Z531⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5588,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2100 57),Z6786,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3328,Z7831,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),Z5016,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),Z5711,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,Z6925,Z2401,Z2401⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4305,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z952 84),(R Z5307 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1763,Z5986,Z1763,Z1763⟩,⟨(R u126 Z2812 126),Z7314,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4544,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5431,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1925,(R Z6634 u104 104),Z1925,Z1925⟩,⟨(R u57 Z3020 57),(R Z7693 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4716 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5622 u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2177,(R Z6816 u116 116),Z2177,Z2177⟩,Z3390⟩,⟨⟨Z772,Z5049,Z772,Z772⟩,⟨(R Z1604 u127 127),Z5744,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z6973,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4208,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5219,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5781,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),Z7010,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z270,Z4362,Z270,Z270⟩,⟨Z1027,Z5350,Z1027,Z1027⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨(R Z2874 u117 117),(R Z7449 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z446,(R Z4603 u107 107),Z446,Z446⟩,⟨Z1217,Z5462,Z1217,Z1217⟩,⟨(R u7 Z1986 7),Z6725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3120,(R (R Z7752 u28 28) u116 116),Z3120,Z3120⟩⟩,⟨⟨Z647,(R Z4948 u117 117),Z647,Z647⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5666,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2250,Z6856,Z2250,Z2250⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4245,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z881,Z5258,Z881,Z881⟩,⟨Z1718,(R Z5814 u107 107),Z1718,Z1718⟩,⟨Z2658,Z7081,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z309 7),Z4472,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5371,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1835,Z6374,Z1835,Z1835⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7525 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z482 76),Z4644,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1256 u29 29),Z5485,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2043,Z6760,Z2043,Z2043⟩,⟨(R u126 (R u112 Z3302 112) 126),(R Z7801 u116 116),(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4992,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5693,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6876 u104 104) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4290,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,(R (R Z5281 u107 107) u117 117),Z908,Z908⟩,⟨Z1751,Z5860,Z1751,Z1751⟩,⟨Z2680,(R (R Z7255 u28 28) u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),Z4502,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5394,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1893,(R Z6514 u104 104),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z7634,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4699,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1322,Z5593,Z1322,Z1322⟩,⟨(R u121 Z2126 121),Z6794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R (R Z7846 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),(R Z5023 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1558,Z5715,Z1558,Z1558⟩,⟨(R Z2423 u48 48),Z6934,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4322,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z998 84),Z5316,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1770,Z6002,Z1770,Z1770⟩,⟨(R u126 Z2818 126),Z7337,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4566,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z5441,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6666 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7713 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z592 76),Z4724,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1375,Z5629,Z1375,Z1375⟩,⟨(R Z2187 u110 110),Z6823,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3427⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5193,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5753 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2516 57),(R Z6977 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4106 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),Z5202,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1640,(R Z5759 u107 107),Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z6986,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4331,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),Z5322,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,(R Z6022 u116 116),Z1788,Z1788⟩,⟨(R u63 Z2830 63),Z7367,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4574 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z5448,Z1191,Z1191⟩,⟨Z1957,(R Z6710 u116 116),Z1957,Z1957⟩,⟨(R u121 Z3048 121),(R Z7737 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4927,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1388,Z5644,Z1388,Z1388⟩,⟨Z2202,(R Z6839 u28 28),Z2202,Z2202⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4220 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z5239,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5793 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7024,Z2613,Z2613⟩⟩,⟨⟨Z291,Z4432,Z291,Z291⟩,⟨(R u93 Z1051 93),Z5358,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1823,(R Z6162 u116 116),Z1823,Z1823⟩,⟨Z2884,(R (R Z7481 u104 104) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z459,(R Z4613 u107 107),Z459,Z459⟩,⟨Z1224,(R Z5469 u117 117),Z1224,Z1224⟩,⟨(R u7 Z1995 7),Z6731,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),(R Z7765 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z663,(R Z4957 u107 107),Z663,Z663⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5672 u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u112 Z2280 112),Z6863,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4255,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),Z5265,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,(R Z5828 u117 117),Z1729,Z1729⟩,⟨(R Z2663 u116 116),(R Z7156 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4478 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1110,(R Z5378 u117 117),Z1110,Z1110⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6430 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2940 57),(R (R Z7559 u104 104) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z491,(R Z4680 u117 117),Z491,Z491⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5497,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2055 u48 48),Z6767,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3318,(R Z7821 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5699,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2332,Z6889,Z2332,Z2332⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4298 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),Z5289,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1756,Z5954,Z1756,Z1756⟩,⟨Z2735,Z7295,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),Z4516,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5406,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1908,(R Z6542 u28 28),Z1908,Z1908⟩,⟨(R (R u121 Z2964 121) u125 125),Z7661,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z580 76),Z4704,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1340,Z5609,Z1340,Z1340⟩,⟨Z2145,Z6806,Z2145,Z2145⟩,Z3375⟩,⟨⟨(R u71 Z745 71),Z5034,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1580 93),(R Z5723 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u112 Z2487 112),Z6947,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4112,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z799 112),Z5209,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1652,Z5766,Z1652,Z1652⟩,⟨Z2570,(R Z6994 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4347,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),Z5340,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1794,Z6058,Z1794,Z1794⟩,⟨(R u63 Z2842 63),(R Z7381 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4578,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,Z5452,Z1202,Z1202⟩,⟨(R (R Z1972 u104 104) u110 110),Z6717,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3079,(R (R Z7743 u28 28) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R Z625 u29 29),Z4935,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1392,Z5653,Z1392,Z1392⟩,⟨Z2209,(R (R Z6843 u28 28) u104 104),Z2209,Z2209⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5249 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z5804 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,Z7056,Z2626,Z2626⟩⟩,⟨⟨Z295,Z4451,Z295,Z295⟩,⟨Z1076,Z5363,Z1076,Z1076⟩,⟨Z1827,(R Z6226 u116 116),Z1827,Z1827⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7505,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z473,Z4631,Z473,Z473⟩,⟨Z1228,(R Z5475 u107 107),Z1228,Z1228⟩,⟨(R u71 Z2018 71),(R Z6746 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7776,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4963,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5677 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 Z2285 112),(R Z6867 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4268,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z5271,Z897,Z897⟩,⟨Z1740,(R Z5833 u117 117),Z1740,Z1740⟩,⟨Z2668,Z7182,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),Z4491,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1123,(R Z5384 u107 107),Z1123,Z1123⟩,⟨(R (R Z1869 u104 104) u116 116),Z6462,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2947 57),(R Z7591 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4686,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5504 u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2091 57),(R Z6774 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3325,Z7827,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),Z5010,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1539 126),Z5705,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6919,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4302,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z947 84),Z5300,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1760,Z5974,Z1760,Z1760⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7303,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4539 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5412 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1922 u117 117),Z6602,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7673 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4713 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5615,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6813 u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3385⟩,⟨⟨(R u71 Z751 71),Z5045,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,(R Z5739 u117 117),Z1585,Z1585⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),(R Z6957 u116 116),(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4192,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 (R u76 Z803 76) 112),Z5214,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨Z1658,Z5777,Z1658,Z1658⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6999 u28 28) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z267,(R Z4356 u117 117),Z267,Z267⟩,⟨(R (R u84 Z1021 84) u116 116),Z5346,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1815 u107 107),(R Z6094 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2858,(R Z7446 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,Z5458,Z1212,Z1212⟩,⟨Z1977,(R Z6721 u28 28),Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7747 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u93 Z635 93),Z4942,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1425 84),Z5661,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2242,Z6849,Z2242,Z2242⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4240 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z869,(R Z5254 u117 117),Z869,Z869⟩,⟨Z1706,(R Z5809 u107 107),Z1706,Z1706⟩,⟨Z2651,Z7070,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z302 7),Z4460,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,Z5368,Z1088,Z1088⟩,⟨Z1831,Z6354,Z1831,Z1831⟩,⟨Z2908,Z7515,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z479 76),Z4640,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1244 57),Z5482,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2023 71),Z6757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7798 u104 104),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z686,Z4985,Z686,Z686⟩,⟨(R u93 Z1485 93),(R Z5683 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2295,(R Z6872 u116 116),Z2295,Z2295⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4278 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z5275,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1746,Z5855,Z1746,Z1746⟩,⟨Z2674,(R Z7197 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z328 71),(R Z4498 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,(R Z5388 u107 107),Z1127,Z1127⟩,⟨Z1877,(R Z6494 u28 28),Z1877,Z1877⟩,⟨(R u121 Z2952 121),(R Z7613 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4695 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5589 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2115 121),(R Z6788 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,(R Z7832 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z5017 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),Z5712,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u63 Z2413 63),Z6926,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4306,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z958,(R Z5308 u117 117),Z958,Z958⟩,⟨Z1764,(R Z5990 u28 28),Z1764,Z1764⟩,⟨(R u126 Z2813 126),Z7325,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4548,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5433,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1928,(R Z6646 u116 116),Z1928,Z1928⟩,⟨(R u57 Z3021 57),(R Z7696 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4721,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5623 u107 107),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R Z2183 u110 110),Z6817,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3422⟩,⟨⟨(R Z779 u12 12),(R Z5051 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1606,Z5745,Z1606,Z1606⟩,⟨Z2507,Z6974,Z2507,Z2507⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4210,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5783 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),Z7016,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z287,Z4364,Z287,Z287⟩,⟨Z1030,Z5352,Z1030,Z1030⟩,⟨Z1819,Z6134,Z1819,Z1819⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7451 u28 28) u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z447,(R (R Z4606 u107 107) u117 117),Z447,Z447⟩,⟨(R u84 Z1219 84),(R Z5464 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),(R Z6726 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3121 u116 116),(R Z7753 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z652,Z4950,Z652,Z652⟩,⟨(R u84 Z1429 84),Z5667,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2256,Z6857,Z2256,Z2256⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4246,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,(R Z5259 u107 107),Z882,Z882⟩,⟨Z1720,Z5823,Z1720,Z1720⟩,⟨Z2659,Z7107,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z310 7),Z4473,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5373 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1836,(R Z6382 u104 104),Z1836,Z1836⟩,⟨(R Z2928 u104 104),(R (R Z7529 u28 28) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z483,Z4675,Z483,Z483⟩,⟨(R u121 Z1265 121),Z5486,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2046,Z6761,Z2046,Z2046⟩,⟨(R u126 Z3303 126),(R Z7808 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4993 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5694 u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6878,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4291,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R Z5282 u107 107),Z909,Z909⟩,⟨Z1752,(R Z5863 u117 117),Z1752,Z1752⟩,⟨Z2683,Z7262,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z332 71),Z4504,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5395,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1897,Z6518,Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z7636,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4700,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1336,Z5595,Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,(R (R Z7848 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z736 71),(R Z5024 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1559,(R Z5717 u107 107),Z1559,Z1559⟩,⟨(R u112 Z2429 112),(R Z6936 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3825⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4323,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z999 84),Z5317,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1773,Z6006,Z1773,Z1773⟩,⟨(R Z2821 u117 117),(R Z7338 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4567,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z5443,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6674 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7717,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4921,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1378,Z5630,Z1378,Z1378⟩,⟨(R Z2188 u110 110),Z6826,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3428⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z5195,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5755 u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z6979,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4107 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z796 76),(R Z5204 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1641,Z5763,Z1641,Z1641⟩,⟨(R u121 Z2548 121),(R Z6990 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4332,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5323 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1790,Z6026,Z1790,Z1790⟩,⟨(R u63 Z2836 63),Z7370,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4575 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,Z5449,Z1196,Z1196⟩,⟨Z1960,Z6714,Z1960,Z1960⟩,⟨(R u121 Z3059 121),(R (R Z7739 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4931,Z599,Z599⟩,⟨Z1389,Z5645,Z1389,Z1389⟩,⟨Z2204,(R Z6840 u28 28),Z2204,Z2204⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4223,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z5245,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5794 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z7025 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z292,Z4440,Z292,Z292⟩,⟨(R u93 Z1054 93),(R Z5359 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1824,Z6166,Z1824,Z1824⟩,⟨Z2885,(R Z7491 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z467 76),(R Z4614 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1225 84),Z5470,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),Z6741,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3204 126),(R (R Z7766 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4960,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),(R Z5674 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z6864 u104 104),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4256,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z5266,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1730,Z5829,Z1730,Z1730⟩,⟨(R Z2664 u116 116),(R (R Z7165 u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4484,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z5379,Z1114,Z1114⟩,⟨(R Z1866 u104 104),(R Z6442 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2941 57),Z7587,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4682,Z493,Z493⟩,⟨(R u121 Z1276 121),Z5500,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6771,Z2083,Z2083⟩,⟨Z3319,(R Z7823 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),Z5006,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5700,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4299 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),Z5290,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1757,Z5958,Z1757,Z1757⟩,⟨Z2738,(R Z7297 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),(R Z4520 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5408 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1919,(R (R Z6550 u28 28) u104 104),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7667,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4710 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1341,Z5611,Z1341,Z1341⟩,⟨Z2151,Z6810,Z2151,Z2151⟩,Z3378⟩,⟨⟨(R u71 Z746 71),Z5042,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1581 93),(R Z5728 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u112 Z2490 112),Z6950,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4113,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u112 Z800 112),Z5210,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1654,Z5774,Z1654,Z1654⟩,⟨Z2576,(R Z6995 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4348,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5341,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1797,Z6070,Z1797,Z1797⟩,⟨(R u63 Z2843 63),(R (R Z7390 u104 104) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4579,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5454,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6718,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7744 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u93 Z628 93),Z4937,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1393,(R Z5654 u107 107),Z1393,Z1393⟩,⟨(R Z2210 u171 171),(R (R Z6846 u28 28) u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4233,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z5250,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5805 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z7062,Z2632,Z2632⟩⟩,⟨⟨Z296,Z4452,Z296,Z296⟩,⟨Z1077,(R Z5364 u107 107),Z1077,Z1077⟩,⟨Z1828,(R Z6286 u116 116),Z1828,Z1828⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7506,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z476,Z4632,Z476,Z476⟩,⟨Z1232,(R Z5476 u107 107),Z1232,Z1232⟩,⟨(R u71 Z2019 71),Z6748,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z3231 63),(R Z7777 u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z679,Z4964,Z679,Z679⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5678 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u112 (R u76 Z2286 76) 112),Z6868,(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z5272,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1741,Z5835,Z1741,Z1741⟩,⟨Z2669,Z7185,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),Z4492,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,(R Z5385 u107 107),Z1124,Z1124⟩,⟨(R (R Z1870 u104 104) u116 116),Z6466,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7593 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z522 76),Z4687,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1288,Z5506,Z1288,Z1288⟩,⟨(R u57 Z2093 57),Z6776,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,(R Z7828 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R Z5012 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),(R Z5708 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6920,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4303,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z948 84),Z5301,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1761,Z5978,Z1761,Z1761⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7308,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4540 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5413 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1923 u117 117),(R Z6610 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,(R Z7676 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z585 76),(R Z4714 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5619 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6814,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3386⟩,⟨⟨Z758,(R Z5047 u117 117),Z758,Z758⟩,⟨(R u93 Z1590 93),Z5740,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6965,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 Z804 112),Z5216,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1659,(R Z5779 u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7000 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z268,Z4358,Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5348 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1816 u107 107),Z6102,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7447 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z436,(R Z4592 u107 107),Z436,Z436⟩,⟨(R u84 Z1213 84),Z5459,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1981 7),Z6722,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3118 u116 116),(R Z7748 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u93 Z641 93),Z4946,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u76 Z1426 76),(R Z5663 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2244,Z6850,Z2244,Z2244⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4243,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z871,Z5255,Z871,Z871⟩,⟨Z1712,(R (R Z5811 u107 107) u117 117),Z1712,Z1712⟩,⟨Z2655,Z7076,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z4462,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5369 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1832,Z6358,Z1832,Z1832⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7520 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z480 76),Z4641,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1245 57),Z5483,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2033,Z6758,Z2033,Z2033⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7799,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z689,Z4989,Z689,Z689⟩,⟨(R u93 Z1487 93),Z5684,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2306,(R Z6874 u104 104),Z2306,Z2306⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4280 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z5277 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1749,(R Z5857 u117 117),Z1749,Z1749⟩,⟨Z2677,Z7201,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),(R Z4499 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1128,Z5391,Z1128,Z1128⟩,⟨Z1879,Z6506,Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R Z7616 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4696 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5590,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),Z6790,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R (R Z7835 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),Z5018,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1546 126),(R Z5713 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 Z2415 63),Z6928,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4308,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z969,Z5310,Z969,Z969⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u126 Z2815 126),Z7335,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4554 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5437,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1931,Z6650,Z1931,Z1931⟩,⟨(R u57 Z3022 57),Z7698,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4722,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1372,Z5627,Z1372,Z1372⟩,⟨(R Z2185 u110 110),Z6818,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3424⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5052 u117 117),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1614,(R Z5748 u117 117),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6975,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4212,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),Z5235,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1674 1),(R Z5784 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2610 u116 116),(R Z7017 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z288,Z4422,Z288,Z288⟩,⟨(R Z1044 u29 29),Z5353,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1820,Z6142,Z1820,Z1820⟩,⟨(R Z2876 u127 127),(R Z7452 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z450,(R (R Z4608 u107 107) u117 117),Z450,Z450⟩,⟨(R u84 Z1220 84),Z5465,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1990 7),Z6728,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3123 u116 116),(R (R Z7754 u28 28) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z653,Z4954,Z653,Z653⟩,⟨(R u76 Z1430 76),(R Z5668 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6858 u104 104),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z5262,Z883,Z883⟩,⟨Z1723,(R Z5824 u117 117),Z1723,Z1723⟩,⟨(R Z2660 u116 116),Z7122,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4474,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5374,Z1103,Z1103⟩,⟨Z1837,(R Z6394 u116 116),Z1837,Z1837⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7530 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z484,Z4676,Z484,Z484⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5494,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2052 u48 48),(R Z6762 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R (R Z7810 u104 104) u116 116),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨(R Z702 u110 110),Z4996,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5695,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6879 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4292,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z5283 u107 107),Z915,Z915⟩,⟨Z1753,(R Z5864 u117 117),Z1753,Z1753⟩,⟨(R Z2689 u20 20),(R Z7273 u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z333 71),Z4505,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z5403,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1898,(R Z6526 u116 116),Z1898,Z1898⟩,⟨(R u121 Z2961 121),(R Z7641 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4701,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1337,Z5596,Z1337,Z1337⟩,⟨(R Z2131 u107 107),Z6797,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3359,(R Z7849 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5025 u107 107) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1560 63),(R Z5719 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u112 Z2431 112),Z6939,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3854⟩⟩,⟨⟨⟨Z194,Z4324,Z194,Z194⟩,⟨(R u84 Z1001 84),(R Z5318 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1779,(R Z6010 u104 104),Z1779,Z1779⟩,⟨Z2825,Z7352,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),Z4568,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5444,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6682 u104 104) u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),(R (R Z7725 u104 104) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4922,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1379,Z5638,Z1379,Z1379⟩,⟨Z2194,Z6832,Z2194,Z2194⟩,Z3430⟩,⟨⟨(R u76 Z785 76),Z5196,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5756 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6980 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30335 ok30335)
