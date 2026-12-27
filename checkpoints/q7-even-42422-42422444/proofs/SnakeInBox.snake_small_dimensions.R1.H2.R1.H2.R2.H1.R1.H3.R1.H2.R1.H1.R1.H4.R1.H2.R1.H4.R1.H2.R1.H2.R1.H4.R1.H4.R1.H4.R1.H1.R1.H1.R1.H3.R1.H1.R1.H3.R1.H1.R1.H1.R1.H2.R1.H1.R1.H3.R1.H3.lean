import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s22919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008922871206674486) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 134701180977188) (lf 12013854883) (lf 12013854883)) (lf 131956429389968) (lf 3162407)) (node (node (lf 1302673) (lf 12885770304) (lf 1302673) (lf 1302673)) (node (lf 24741830492172) (lf 138001460822078) (lf 24741830492172) (lf 24741830492172)) (lf 1576312102422429726) (lf 1008922871206674439)) (node (node (lf 84022336846697872777953286) (lf 868454) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 828753601236353050) (lf 12148170899) (lf 12148170899)) (lf 62129856929895) (lf 10201382936)) (node (node (lf 990879889489084556) (lf 1130514567077117972) (lf 990879889489084556) (lf 990879889489084556)) (lf 105565935485086) (lf 140754200461496) (lf 123156845821996))) (node (node (node (lf 872488965) (lf 1080989262411497526) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 137999850078246) (lf 11611185285) (lf 11611185285)) (lf 46734747664404) (lf 3162431)) (node (node (lf 1450129) (lf 119860995244116) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 134706147213400) (lf 7449485359) (lf 7449485359)) (lf 1859683) (lf 868363)) (node (node (lf 48930482233365) (lf 137999715434504) (lf 48930482233365) (lf 48930482233365)) (node (lf 30239992635415) (lf 101166076330020) (lf 30239992635415) (lf 30239992635415)) (lf 7584202800) (lf 1080949679992520732)) (node (node (lf 12819112095) (lf 1130507970141470742) (lf 12819112095) (lf 12819112095)) (lf 1153027620231119008) (lf 17248952545) (lf 12080037940))) (node (node (node (lf 9739988966106397196292) (lf 918836585679126586) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 1130534359763107882) (lf 12416508069) (lf 12416508069)) (lf 1549304248486494232) (lf 3309929)) (node (node (lf 46732801122323) (lf 14227947604) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 101166210138120) (lf 16040583343) (lf 16040583343)) (lf 134155788370084) (lf 1026904284635512856)) (node (node (lf 50031738707987) (lf 16442523656) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622809) (lf 792726998811541546) (lf 16711622809) (lf 16711622809)) (lf 2007251) (lf 9150611967044938924060)) (node (node (lf 87046200935750735069642768) (lf 1130514567479771162) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 99739700883462732043010058) (lf 3227913) (lf 9150539922645040398388))) (node (node (node (lf 95118293049477) (lf 12483117114) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 138001461477438) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9224362949183415074970) (lf 981879282806915079)) (node (node (lf 99516339658901) (lf 125359358771296) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686381) (lf 855785094202769428) (lf 16174686381) (lf 16174686381)) (lf 1621361844068098148) (lf 9150539907251877609496)) (node (node (lf 18143888236565) (lf 137998105378828) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998013082) (lf 130854232637528) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 2007221) (lf 8043618180232095678508)) (node (node (lf 8264866511433774596240) (lf 137999447261216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 15906480331) (lf 3195157) (lf 1080962874132447284)))) (node (node (node (node (lf 286727) (lf 1080980466318344246) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 1130534359360454692) (lf 1351717) (lf 1351717)) (lf 6107586579) (lf 3309863)) (node (node (lf 1187857) (lf 8855392030659290234956) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 134705073340484) (lf 95119232770189) (lf 95119232770189)) (lf 14967070879) (lf 14227767303)) (node (node (lf 10256632915856606773254) (lf 16643981418) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179428) (lf 828752502127362080) (lf 3557179428) (lf 3557179428)) (lf 61030076833871) (lf 9150666008041444212760)) (node (node (lf 2214846491) (lf 1130534358286712852) (lf 2214846491) (lf 2214846491)) (lf 35738289045536) (lf 2056429) (lf 11543560236))) (node (node (node (lf 1409392645) (lf 136347495743542) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 1130534359494672422) (lf 15369281669) (lf 15369281669)) (lf 134154714497172) (lf 3178821)) (node (node (lf 3422724115) (lf 8855446078252865290324) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 1130534363252768862) (lf 4228243495) (lf 4228243495)) (lf 7181459523) (lf 85772107743256)) (node (node (lf 101715094462613) (lf 138000118136840) (lf 101715094462613) (lf 101715094462613)) (node (lf 279253416822489110) (lf 828755801064947750) (lf 279253416822489110) (lf 279253416822489110)) (lf 16175177905) (lf 105563585773596)) (node (node (lf 14966579355) (lf 137998776336406) (lf 14966579355) (lf 14966579355)) (lf 46734412128323) (lf 3162371) (lf 105565196386356))) (node (node (node (lf 1188963496839159814) (lf 8855392020763685584954) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11812520100) (lf 1130507971886301232) (lf 11812520100) (lf 11812520100)) (lf 52232909905947) (lf 3162487)) (node (node (lf 46732801187861) (lf 123159932829786) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 675616915825278988) (lf 62126769446957) (lf 62126769446957)) (lf 57731273482279) (lf 10200989720)) (node (node (lf 85232590957989897410068490) (lf 1130488178260787212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115739) (lf 909820589123387434) (lf 34638576115739) (lf 34638576115739)) (lf 2023635) (lf 10469818396)) (node (node (lf 106113677910173) (lf 137999044902938) (lf 106113677910173) (lf 106113677910173)) (lf 14631403723) (lf 3178765) (lf 8855419039062914973748))) (node (node (node (lf 774704907479523460) (lf 116561118134336) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 837765199746654370) (lf 138003608961118) (lf 837765199746654370) (lf 837765199746654370)) (lf 15101305045) (lf 1116991671687872523)) (node (node (lf 117110136316053) (lf 1117015860944126048) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 720658409657204758) (lf 16174686353) (lf 16174686353)) (lf 60480320979018) (lf 1008889886260592664)) (node (node (lf 144131132739452940) (lf 1130488178797658132) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 35738356244527) (lf 130849266401348) (lf 35738356244527) (lf 35738356244527)) (lf 7986798647) (lf 105564659515436)) (node (node (lf 8265006124671490523280) (lf 1103503965234642976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1062970472097464460) (lf 3277079) (lf 12080463924)))) (node (node (node (node (lf 548883) (lf 14630469686) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 134702523793446) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1794259) (lf 3244331)) (node (node (lf 2214731785) (lf 8855464088253328293964) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907620) (lf 138004682096708) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332622901280) (lf 14630469643)) (node (node (lf 1253401) (lf 134700106678280) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 101165807730720) (lf 99517816152213) (lf 99517816152213)) (lf 16108085422) (lf 8855211860285916020764)) (node (node (lf 2080595991) (lf 1130493676490096662) (lf 2080595991) (lf 2080595991)) (lf 4362469408) (lf 2105565) (lf 9150666019036560490540))) (node (node (node (lf 4630683653) (lf 868406) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 1130507971483648042) (lf 125906229436549) (lf 125906229436549)) (lf 1826967) (lf 3195211)) (node (node (lf 10403094675) (lf 9150611997831264501844) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 81369766199304) (lf 11879702695) (lf 11879702695)) (lf 1876069) (lf 9150359763266782461976)) (node (node (lf 101165338640532) (lf 16845832200) (lf 101165338640532) (lf 101165338640532)) (node (lf 531458844581478422) (lf 101166210383910) (lf 531458844581478422) (lf 531458844581478422)) (lf 974931) (lf 116558702215196)) (node (node (lf 8191210140627843104918) (lf 1130534358420930582) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11953940565910645915652) (lf 3227907) (lf 9150503893848021368884))) (node (node (node (lf 614411) (lf 119859250413626) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 134701986283568) (lf 1400875) (lf 1400875)) (lf 51683154083866) (lf 774702701744422923)) (node (node (lf 83418980840616371656237060) (lf 1080983764853375066) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 91882494649641645491191824) (lf 101164465717260) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 65428391780391) (lf 8043645190834743672856)) (node (node (lf 120409073885339) (lf 1130496974353940492) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820293658) (lf 1071953475720118320) (lf 34088820293658) (lf 34088820293658)) (lf 2056371) (lf 136349911810076)) (node (node (lf 106113677893785) (lf 1130494776672829472) (lf 106113677893785) (lf 106113677893785)) (lf 1786059) (lf 3293453) (lf 1008905279691817012))) (node (node (node (lf 918828892453707908) (lf 9150593972437638709312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102266259726498) (lf 134702925643838) (lf 102266259726498) (lf 102266259726498)) (lf 14832803997) (lf 112155286749195)) (node (node (lf 117110136283269) (lf 125351439941732) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 765694405930991638) (lf 3691421747) (lf 3691421747)) (lf 16175177957) (lf 1026904284770107416)) (node (node (lf 88521223397525) (lf 1130494775867523092) (lf 88521223397525) (lf 88521223397525)) (lf 11732417495893935505438) (lf 66528373178456) (lf 954857686116761644)) (node (node (lf 2886000675) (lf 1130534359092019232) (lf 2886000675) (lf 2886000675)) (lf 1843405) (lf 3195163) (lf 981886979388424246)))) (node (node (node (node (lf 1335429) (lf 1080987063388209206) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 134701315031078) (lf 15369281699) (lf 15369281699)) (lf 48933972369429) (lf 3211569)) (node (node (lf 11879456909) (lf 1117004865827815500) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 134703731245130) (lf 1433647) (lf 1433647)) (lf 141302345490593) (lf 15033171979)) (node (node (lf 18143619768329) (lf 137999044263944) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098977826827436180) (lf 909815091565248544) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1974385) (lf 981870486713974812)) (node (node (lf 6375596055) (lf 1103478675795738646) (lf 6375596055) (lf 6375596055)) (lf 141300197744801) (lf 1153058959936815324) (lf 1026919677798301748))) (node (node (node (lf 11074183301) (lf 7527136375461634375738) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 1130525563669954602) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 53332287332377) (lf 3277151)) (node (node (lf 14161240211) (lf 1117009263874326612) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 82470351585288) (lf 12819226795) (lf 12819226795)) (lf 57181383442468) (lf 98966247473176)) (node (node (lf 32437539397651) (lf 138002265882632) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622837) (lf 101166210678822) (lf 16711622837) (lf 16711622837)) (lf 679987) (lf 9150593952646429409308)) (node (node (lf 53330676293661) (lf 1130496975293464602) (lf 53330676293661) (lf 53330676293661)) (lf 58829040083011) (lf 3293443) (lf 8412670159695316156468))) (node (node (node (lf 81000833945388945089052676) (lf 125356808634426) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 134701986414640) (lf 58827831894059) (lf 58827831894059)) (lf 120410684874907) (lf 864776894657298443)) (node (node (lf 99516339626131) (lf 131956025983066) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 675621313871790100) (lf 16174686383) (lf 16174686383)) (lf 66527500755045) (lf 112160387203096)) (node (node (lf 981886983952629915) (lf 1130507969470382092) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911211163) (lf 122058139484228) (lf 105015911211163) (lf 105015911211163)) (lf 9224480056518695862450) (lf 918828887084285996)) (node (node (lf 123708011454621) (lf 138001058627616) (lf 123708011454621) (lf 123708011454621)) (lf 5167988748) (lf 3260687) (lf 1026919677932896308))) (node (node (node (lf 647175) (lf 105560230641728) (lf 647175) (lf 647175)) (node (lf 24741897609229) (lf 138001460691006) (lf 24741897609229) (lf 24741897609229)) (lf 53332690034719) (lf 1116998268757737483)) (node (node (lf 7822230218758660702340) (lf 9150666049822886068324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959873587) (lf 1071957876451164182) (lf 3959873587) (lf 3959873587)) (lf 15906676909) (lf 125354526933016)) (node (node (lf 121506840682645) (lf 134702523645972) (lf 121506840682645) (lf 121506840682645)) (lf 106115691405471) (lf 140754200477940) (lf 981879283881033772)) (node (node (lf 11476967587) (lf 138001058660388) (lf 11476967587) (lf 11476967587)) (lf 15101173905) (lf 3211553) (lf 12885426230))))) (node (node (node (node (node (lf 155653) (lf 1026937269984591926) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1130525563267301412) (lf 12013887651) (lf 12013887651)) (lf 1728595) (lf 3211559)) (node (node (lf 1433745) (lf 131954281152576) (lf 1433745) (lf 1433745)) (node (lf 26391299260428) (lf 1130534361105285182) (lf 26391299260428) (lf 26391299260428)) (lf 15101321435) (lf 1008922871206674443)) (node (node (lf 10256524826167014998022) (lf 16107044966) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824099) (lf 101165405077530) (lf 12550824099) (lf 12550824099)) (lf 62129856929871) (lf 1080947480969691160)) (node (node (lf 990878240020267148) (lf 1130525562193559572) (lf 990878240020267148) (lf 990878240020267148)) (lf 105015844126878) (lf 2056411) (lf 1026915280154820652))) (node (node (node (lf 1409359877) (lf 1117018059967332406) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 1130525563401519142) (lf 15369347237) (lf 15369347237)) (lf 48384216432660) (lf 3244351)) (node (node (lf 1204243) (lf 8412724220483030745172) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 138004682096728) (lf 3154468903) (lf 3154468903)) (lf 6913040483) (lf 16643981319)) (node (node (lf 48929945329673) (lf 134701314785288) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638307581975) (lf 855774095059959844) (lf 34638307581975) (lf 34638307581975)) (lf 7584153648) (lf 10469425180)) (node (node (lf 14966595743) (lf 134700241289238) (lf 14966595743) (lf 14966595743)) (lf 1153027620231053472) (lf 17248952513) (lf 7084387492795500675124))) (node (node (node (lf 9739988966106397196292) (lf 112162668904506) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 134702523875376) (lf 12416589991) (lf 12416589991)) (lf 1549304248956297240) (lf 3342697)) (node (node (lf 29139004497941) (lf 9150666041026793046100) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 104465953177608) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1099008066820260004) (lf 83569729257496)) (node (node (lf 85231410240267290920763402) (lf 134706147213320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998273120764056) (lf 101166478983210) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 2007219) (lf 125354795368476)) (node (node (lf 87046201075363972919820304) (lf 137999044771866) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 99740291179273090748661770) (lf 3260681) (lf 116560312827956))) (node (node (node (lf 112710479093893) (lf 136351925076026) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 16443179076) (lf 102816082665643) (lf 102816082665643)) (lf 15101305051) (lf 1008900880973791243)) (node (node (lf 117108525703317) (lf 1080987063388258400) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 909808494495481876) (lf 132504104607917) (lf 132504104607917)) (lf 61030076801067) (lf 116558433779736)) (node (node (lf 18143888236557) (lf 1130534357749841932) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126002723126591642) (lf 130854232637544) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 2023543) (lf 9150422824656682041388)) (node (node (lf 8265006124671624773784) (lf 1130514567882424352) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 13758980237) (lf 3277077) (lf 1116991671688282164)))) (node (node (node (node (lf 548871) (lf 1117009263874179126) (lf 548871) (lf 548871)) (node (lf 29140078338083) (lf 1130496976098770982) (lf 29140078338083) (lf 29140078338083)) (lf 1745107) (lf 3326247)) (node (node (lf 1140957193) (lf 116561923440716) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 138003608223812) (lf 97318390243469) (lf 97318390243469)) (lf 123160269373598) (lf 14227767307)) (node (node (lf 10268893331) (lf 136355548954736) (lf 10268893331) (lf 10268893331)) (node (lf 3557179412) (lf 828753601639006240) (lf 3557179412) (lf 3557179412)) (lf 110620845065368920025317422) (lf 131951596797976)) (node (node (lf 2214846487) (lf 1130488178931875862) (lf 2214846487) (lf 2214846487)) (lf 4362584112) (lf 2056413) (lf 1080958476085968940))) (node (node (node (lf 2483134469) (lf 835638) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 1130500274902138922) (lf 99517413499013) (lf 99517413499013)) (lf 1098999269653364884) (lf 3195205)) (node (node (lf 5570207763) (lf 123159530176596) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 134706147213416) (lf 7449468967) (lf 7449468967)) (lf 106993846205060452603936802) (lf 7084324427007554584600)) (node (node (lf 101715631349911) (lf 134701985955848) (lf 101715631349911) (lf 101715631349911)) (node (lf 531458844581576742) (lf 828759099599880230) (lf 531458844581576742) (lf 531458844581576742)) (lf 17248952497) (lf 8855355975473992138780)) (node (node (lf 12819095703) (lf 1130525562327777302) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 3187075) (lf 8265060178308352278580))) (node (node (node (lf 106507) (lf 9150539925943575281722) (lf 106507) (lf 106507)) (node (lf 12349391012) (lf 134701986119728) (lf 12349391012) (lf 12349391012)) (lf 52232909840411) (lf 3252619)) (node (node (lf 46732801122309) (lf 1026940568653824090) (lf 46732801122309) (lf 46732801122309)) (node (lf 62125695672337) (lf 828750301761896460) (lf 62125695672337) (lf 62125695672337)) (lf 61029942616103) (lf 8043618169236979400728)) (node (node (lf 102815008792731) (lf 1130491476795719692) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 1071950177185234986) (lf 34638576050203) (lf 34638576050203)) (lf 2023603) (lf 1080949679992946716)) (node (node (lf 123705863954589) (lf 1130534358689366042) (lf 123705863954589) (lf 123705863954589)) (lf 1671371) (lf 3195149) (lf 9150566944242804670516))) (node (node (node (lf 918820095555379332) (lf 981890278997311552) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 95669055742114) (lf 16443179112) (lf 95669055742114) (lf 95669055742114)) (lf 15101305037) (lf 12080021515)) (node (node (lf 99516339626117) (lf 15033253984) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 720658410730946582) (lf 132504104607889) (lf 132504104607889)) (lf 60480320978986) (lf 8855446045267516456984)) (node (node (lf 17594132414476) (lf 1103469879568367636) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356211759) (lf 999910174259609674) (lf 35738356211759) (lf 35738356211759)) (lf 1684412239321022518) (lf 112161729380396)) (node (node (lf 1335331) (lf 1130525562998865952) (lf 1335331) (lf 1335331)) (lf 6375989323) (lf 3293463) (lf 9150666023434607001652)))) (node (node (node (node (lf 548899) (lf 1026943867054456886) (lf 548899) (lf 548899)) (node (lf 10773348927598900822020) (lf 138001058676774) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1728659) (lf 3260715)) (node (node (lf 3288473609) (lf 9150611993433217990732) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907596) (lf 134703731114058) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6510329888) (lf 1080987063388209163)) (node (node (lf 18143619768341) (lf 137998641561608) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 909828290536620064) (lf 101716973625493) (lf 101716973625493)) (lf 16108085422) (lf 8855247889082935050268)) (node (node (lf 4228112411) (lf 1103473178237517846) (lf 4228112411) (lf 4228112411)) (lf 106115691389105) (lf 2007277) (lf 131952938975276))) (node (node (node (lf 4630814725) (lf 1117024657037197366) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1130514568553513002) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 2023575) (lf 3260747)) (node (node (lf 12013707411) (lf 125358553464916) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 720658405899026440) (lf 12819243183) (lf 12819243183)) (lf 57731139264549) (lf 94568200896536)) (node (node (lf 101165808427158) (lf 134702925594632) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526453) (lf 909828290939273254) (lf 12953526453) (lf 12953526453)) (lf 974899) (lf 8855419025868775440412)) (node (node (lf 1318945) (lf 1130491477735243802) (lf 1318945) (lf 1318945)) (lf 1663051) (lf 3252619) (lf 112162266251316))) (node (node (node (lf 1155085) (lf 1008908577958264890) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 138000521166896) (lf 32438747504683) (lf 32438747504683)) (lf 50033282596890) (lf 864774695634010123)) (node (node (lf 86321931657363) (lf 14630568026) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161333678096) (lf 909804096448970764) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 495453140528414758) (lf 8412580072309605793816)) (node (node (lf 120409073901723) (lf 1130500272888872972) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820228122) (lf 104465953390654) (lf 34088820228122) (lf 34088820228122)) (lf 1859795) (lf 8855247897879028072492)) (node (node (lf 123705863938201) (lf 1130496975696117792) (lf 123705863938201) (lf 123705863938201)) (lf 1679437) (lf 3162383) (lf 8855446060660679245876))) (node (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 138001460527166) (lf 1417261) (lf 1417261)) (lf 14832738461) (lf 442379)) (node (node (lf 6641530511650192507012) (lf 1117018059967348836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 792716003695263766) (lf 3959857203) (lf 3959857203)) (lf 16175177933) (lf 1026904285038542872)) (node (node (lf 88521223397517) (lf 1130496974890811412) (lf 88521223397517) (lf 88521223397517)) (lf 11732417495893667069982) (lf 8121139304) (lf 8855392013067104190508)) (node (node (lf 3422871587) (lf 1130494776941264932) (lf 3422871587) (lf 3422871587)) (lf 1974477) (lf 3244315) (lf 102261695397942)))) (node (node (node (node (lf 1335443) (lf 1117015860944044086) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 137999849914406) (lf 99517413499043) (lf 99517413499043)) (lf 48933972254741) (lf 3244337)) (node (node (lf 1187981) (lf 13691043916) (lf 1187981) (lf 1187981)) (node (lf 3288719403) (lf 138002266128458) (lf 3288719403) (lf 3288719403)) (lf 15101304993) (lf 15301640199)) (node (node (lf 48930482233367) (lf 134700912082952) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098979476296204436) (lf 87967910264864) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 62129856913457) (lf 1026906483658768412)) (node (node (lf 6375858207) (lf 1130500273559961622) (lf 6375858207) (lf 6375858207)) (lf 106115288670369) (lf 17249018097) (lf 98962892046388))) (node (node (node (lf 73735) (lf 8043645209526441345082) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 134701583761450) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526426865689) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 14227914836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 101165807435784) (lf 16040452267) (lf 16040452267)) (lf 55531914428452) (lf 864774695634255896)) (node (node (lf 50029725442067) (lf 16442392584) (lf 50029725442067) (lf 50029725442067)) (node (lf 136901614280857) (lf 1071957877524906022) (lf 136901614280857) (lf 136901614280857)) (lf 64877763379250) (lf 123155772080156)) (node (node (lf 53330676293657) (lf 1130500273828397082) (lf 53330676293657) (lf 53330676293657)) (lf 58829979623499) (lf 3318163) (lf 954862083894837300))) (node (node (node (lf 81000834017446539126980612) (lf 1080966172667330618) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 138000521297968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9224371956933029675210) (lf 1116978477548142603)) (node (node (lf 117108525670547) (lf 136354072559706) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 720657310145576980) (lf 132504104607919) (lf 132504104607919)) (lf 66528037642343) (lf 8412670144302153367576)) (node (node (lf 981886983818403986) (lf 1130514566540247052) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 102816351084699) (lf 111063023157322) (lf 102816351084699) (lf 102816351084699)) (lf 2040053) (lf 1080958476085542956)) (node (node (lf 123708011454617) (lf 1103486373048336416) (lf 123708011454617) (lf 123708011454617)) (lf 42336164282380) (lf 3293455) (lf 8855464075059188760628))) (node (node (node (lf 647199) (lf 12885737536) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 1103503967247908926) (lf 26941055082509) (lf 26941055082509)) (lf 12913153249393756454942) (lf 12885426187)) (node (node (lf 7822230220957683957892) (lf 131956697071716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840787) (lf 909809594007109654) (lf 3959840787) (lf 3959840787)) (lf 15906480301) (lf 83569998086168)) (node (node (lf 121506840682637) (lf 138001058529300) (lf 121506840682637) (lf 121506840682637)) (lf 105565935583406) (lf 1153058410315284664) (lf 119858310889516)) (node (node (lf 12013838499) (lf 1130507971080994852) (lf 12013838499) (lf 12013838499)) (lf 1974497) (lf 3244321) (lf 1080976068271767606))))) (node (node (node (node (node (lf 286725) (lf 116555078336566) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 134701181108260) (lf 15235113123) (lf 15235113123)) (lf 6107603027) (lf 3227943)) (node (node (lf 1433759) (lf 136352327729216) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 138002265882692) (lf 97318390292645) (lf 97318390292645)) (lf 123710025195679) (lf 1080980466318344203)) (node (node (lf 10256632912558071889926) (lf 16643981414) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12550824083) (lf 1071957876719599642) (lf 12550824083) (lf 12550824083)) (lf 62129856929839) (lf 1116976278525526040)) (node (node (lf 990879889489035404) (lf 134700107366420) (lf 990879889489035404) (lf 990879889489035404)) (lf 1581121) (lf 2056379) (lf 125355869110316))) (node (node (node (lf 2483101701) (lf 15301640246) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 134701315325990) (lf 12148056197) (lf 12148056197)) (lf 134155184283858) (lf 3277119)) (node (node (lf 1543675923) (lf 1008922871609426004) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 134705073422430) (lf 4228243499) (lf 4228243499)) (lf 7181475939) (lf 16643981323)) (node (node (lf 48930482233353) (lf 137999849668616) (lf 48930482233353) (lf 48930482233353)) (node (lf 65425170161703) (lf 909817290588504100) (lf 65425170161703) (lf 65425170161703)) (lf 17248952559) (lf 102265050841116)) (node (node (lf 10671579287) (lf 1130514567211335702) (lf 10671579287) (lf 10671579287)) (lf 1153027619828400288) (lf 17248821441) (lf 8855274923874838855732))) (node (node (node (lf 1188959098322862084) (lf 8412670162993851039802) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589989) (lf 138001058758704) (lf 12416589989) (lf 12416589989)) (lf 1794139) (lf 3244399)) (node (node (lf 46731190542357) (lf 131955623329876) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 12348751880) (lf 1450033) (lf 1450033)) (lf 134156258156708) (lf 1080947480969265176)) (node (node (lf 85232590831888008332066826) (lf 138004682096648) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 101166479114282) (lf 1531963) (lf 1531963)) (lf 2056439) (lf 1080949679992913948)) (node (node (lf 87046201075363972919787536) (lf 1130525562596212762) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 99740291233317385855918090) (lf 3293449) (lf 8265123228703135580212))) (node (node (node (lf 112711552835717) (lf 9150503900445091135552) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 138002266783818) (lf 102815948431523) (lf 102815948431523)) (lf 14832853205) (lf 94565113888779)) (node (node (lf 99516071190661) (lf 15033221216) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 1071938082557329428) (lf 12953460881) (lf 12953460881)) (lf 61030076604459) (lf 119856968712216)) (node (node (lf 15944730714125) (lf 1103464382010146836) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 909831584239665214) (lf 1564735) (lf 1564735)) (lf 8121147495) (lf 102266124582956)) (node (node (lf 8265006124671624773776) (lf 134700912541728) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14832738445) (lf 3162391) (lf 12080431156)))) (node (node (node (node (lf 286731) (lf 14227767350) (lf 286731) (lf 286731)) (node (lf 29140078338053) (lf 1103478676869480486) (lf 29140078338053) (lf 29140078338053)) (lf 14698586323) (lf 3162411)) (node (node (lf 2214731789) (lf 123158993305676) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 16442523716) (lf 130303739076749) (lf 130303739076749)) (lf 1843297) (lf 119853881704455)) (node (node (lf 10671562903) (lf 134699569741832) (lf 10671562903) (lf 10671562903)) (node (lf 29140413874196) (lf 765699903489130528) (lf 29140413874196) (lf 29140413874196)) (lf 13503516619794991923246) (lf 136349643374616)) (node (node (lf 4228128799) (lf 1103469879702585366) (lf 4228128799) (lf 4228128799)) (lf 4362584096) (lf 2105589) (lf 1116987273641803820))) (node (node (node (lf 4630618117) (lf 131948912394294) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 138001058709546) (lf 125906229502117) (lf 125906229502117)) (lf 134155184283796) (lf 3342661)) (node (node (lf 1812127763) (lf 1026937270118940756) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 675621309442588680) (lf 7449600047) (lf 7449600047)) (lf 15369789603) (lf 7822194189957278826520)) (node (node (lf 101715631349909) (lf 138000520839176) (lf 101715631349909) (lf 101715631349909)) (node (lf 531458844581576726) (lf 792724799788285990) (lf 531458844581576726) (lf 531458844581576726)) (lf 1153054011731837104) (lf 8855392004271011168284)) (node (node (lf 14966579351) (lf 134700241584150) (lf 14966579351) (lf 14966579351)) (lf 11953868503918561476612) (lf 3195139) (lf 918833286875807796))) (node (node (node (lf 221195) (lf 116560715481146) (lf 221195) (lf 221195)) (node (lf 12349472934) (lf 138000521003056) (lf 12349472934) (lf 12349472934)) (lf 50033349713947) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 125358956118106) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681342992) (lf 828753600296828940) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 65427989127207) (lf 9150422813661565763608)) (node (node (lf 102814874558611) (lf 1130493675819008012) (lf 102814874558611) (lf 102814874558611)) (node (lf 32439015923739) (lf 101166881636400) (lf 32439015923739) (lf 32439015923739)) (lf 2056419) (lf 1116978477548781596)) (node (node (lf 123708011454623) (lf 1130493677161185312) (lf 123708011454623) (lf 123708011454623)) (lf 14631403723) (lf 3244301) (lf 119858847760436))) (node (node (node (lf 918828891648401540) (lf 119859653066816) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102266259734699) (lf 134706147819630) (lf 102266259734699) (lf 102266259734699)) (lf 15101304989) (lf 105557411676171)) (node (node (lf 117108525670533) (lf 131956428636256) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497320592) (lf 738672808166719510) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 60480320782378) (lf 9150593950447406153752)) (node (node (lf 15944663597068) (lf 1130491477332590612) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638576148527) (lf 1071967769371279434) (lf 34638576148527) (lf 34638576148527)) (lf 2040055) (lf 8265096202707324796972)) (node (node (lf 2617548835) (lf 134700912672800) (lf 2617548835) (lf 2617548835)) (lf 7449731147) (lf 3326231) (lf 131953475846196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123152148201526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 1103486373450989606) (lf 11611185315) (lf 11611185315)) (lf 14698569875) (lf 3309867)) (node (node (lf 3288604689) (lf 125358016593996) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 138002265997386) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510280736) (lf 1117015860944044043)) (node (node (lf 13745439023113) (lf 134700240912392) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319140) (lf 101165807894560) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16108085422) (lf 9150395794262824747036)) (node (node (lf 6375596059) (lf 1130494776001740822) (lf 6375596059) (lf 6375596059)) (lf 106115691389089) (lf 2007261) (lf 136350985551916))) (node (node (node (lf 10000375941) (lf 16107044918) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 134701583630378) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 135254830104726) (lf 3277145)) (node (node (lf 14161191059) (lf 116555346919508) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 101165136265224) (lf 16040468655) (lf 16040468655)) (lf 57731139018789) (lf 810731502655930392)) (node (node (lf 101165808427156) (lf 138001460477960) (lf 101165808427156) (lf 101165808427156)) (node (lf 106115288703129) (lf 101166210547750) (lf 106115288703129) (lf 106115288703129)) (lf 811091) (lf 119857237147676)) (node (node (lf 35736342732825) (lf 1130493676758532122) (lf 35736342732825) (lf 35736342732825)) (lf 50033081294923) (lf 3260675) (lf 8043735278220454035508))) (node (node (node (lf 42334217805837) (lf 8855446063959214129210) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827026571307) (lf 1103503966308384816) (lf 58827026571307) (lf 58827026571307)) (lf 122610245066907) (lf 1008889885857349643)) (node (node (lf 99516071190675) (lf 1080983764853407834) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 1071933684510818316) (lf 11879702701) (lf 11879702701)) (lf 531485236149411878) (lf 9150449835259330035736)) (node (node (lf 837756402579759250) (lf 138001058463756) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 32438948806682) (lf 1071961177267748926) (lf 32438948806682) (lf 32438948806682)) (lf 1859763) (lf 9150395803058917769260)) (node (node (lf 106113677893777) (lf 1130500274231050272) (lf 106113677893777) (lf 106113677893777)) (lf 42336231399437) (lf 3211535) (lf 9150593965840568942644))) (node (node (node (lf 647185) (lf 1026926275271098432) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 1130514569895690302) (lf 26941055131685) (lf 26941055131685)) (lf 1826911) (lf 12482723851)) (node (node (lf 7822122132367603810436) (lf 15301656676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 855785094336987158) (lf 3557187619) (lf 3557187619)) (lf 16175177901) (lf 8855464059666025971736)) (node (node (lf 86322065875085) (lf 1103478675661520916) (lf 86322065875085) (lf 86322065875085)) (lf 11732412989545260630046) (lf 8121139288) (lf 9150539918246993887276)) (node (node (lf 6644097059) (lf 1130496975964553252) (lf 6644097059) (lf 6644097059)) (lf 1679505) (lf 3277083) (lf 1116994970222805046)))) (node (node (node (node (lf 10872832132) (lf 15033172022) (lf 10872832132) (lf 10872832132)) (node (lf 125906229436579) (lf 1130514568285077542) (lf 125906229436579) (lf 125906229436579)) (lf 48384216547396) (lf 3260721)) (node (node (lf 11879587985) (lf 9150666036628746534988) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 1130534361910591562) (lf 3288719399) (lf 3288719399)) (lf 17248821409) (lf 15301640203)) (node (node (lf 48929945346057) (lf 137999446966280) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307680295) (lf 1071944679627096096) (lf 34638307680295) (lf 34638307680295)) (lf 7584202856) (lf 85768752513052)) (node (node (lf 10805829787) (lf 134702523662358) (lf 10805829787) (lf 10805829787)) (lf 141300197695649) (lf 17249018081) (lf 98963160481844))) (node (node (node (lf 188423) (lf 864793390150582330) (lf 188423) (lf 188423)) (node (lf 11678310562) (lf 138000118644778) (lf 11678310562) (lf 11678310562)) (lf 66526963769369) (lf 3342687)) (node (node (lf 1220629) (lf 1080980466318524500) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 87966836064264) (lf 12819226791) (lf 12819226791)) (lf 134156258156770) (lf 954846689523843096)) (node (node (lf 50031738724379) (lf 16845045768) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526425) (lf 1071947978161979430) (lf 12953526425) (lf 12953526425)) (lf 2023669) (lf 1026906483793362972)) (node (node (lf 53330676293649) (lf 138001058578458) (lf 53330676293649) (lf 53330676293649)) (lf 58829979639883) (lf 3178761) (lf 954862084163272756))) (node (node (node (lf 95118293082253) (lf 12483084346) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 1130534360165761072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9224371956933029675162) (lf 10469212171)) (node (node (lf 117110136283283) (lf 1026943867188707424) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 720657311219318804) (lf 12953460909) (lf 12953460909)) (lf 66528037642341) (lf 954846690732048408)) (node (node (lf 981886983952621714) (lf 1130525561656688652) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004372998078634) (lf 111063023288394) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2007269) (lf 11543167020)) (node (node (lf 123708011454609) (lf 1130507970812559392) (lf 123708011454609) (lf 123708011454609)) (lf 5167939596) (lf 3326223) (lf 9150611980239078457396))) (node (node (node (lf 647215) (lf 1080969471202246720) (lf 647215) (lf 647215)) (node (lf 26391299309604) (lf 1130525565012131902) (lf 26391299309604) (lf 26391299309604)) (lf 12913153249393756454942) (lf 112157300195339)) (node (node (lf 7822230220957885309060) (lf 136354743648356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550840499) (lf 82470352125974) (lf 12550840499) (lf 12550840499)) (lf 1080994217999302828) (lf 1080947480969658392)) (node (node (lf 121506572181645) (lf 1103486372243030036) (lf 121506572181645) (lf 121506572181645)) (lf 105565935583390) (lf 1153058410315284664) (lf 1008900881645305900)) (node (node (lf 15235063971) (lf 134701180813348) (lf 15235063971) (lf 15235063971)) (lf 1843345) (lf 3277089) (lf 1117004865827602486))))) (node (node (node (node (node (lf 548869) (lf 116555346772022) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 137999715991588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107586627) (lf 3260711)) (node (node (lf 11678236816) (lf 8265096220299510841420) (lf 11678236816) (lf 11678236816)) (node (lf 97318390292621) (lf 16442392644) (lf 97318390292621) (lf 97318390292621)) (lf 15101321375) (lf 1117009263874179083)) (node (node (lf 10256632915856673923078) (lf 16107044970) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1482805) (lf 909811793030365210) (lf 1482805) (lf 1482805)) (lf 62129856897103) (lf 10201415704)) (node (node (lf 1302559) (lf 137998642249748) (lf 1302559) (lf 1302559)) (lf 35738356162593) (lf 2105595) (lf 1116987273641771052))) (node (node (node (lf 4630585349) (lf 131948912361526) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 137999850209318) (lf 15369412773) (lf 15369412773)) (lf 1098999269653364884) (lf 3350935)) (node (node (lf 1812111379) (lf 1008922871877861460) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 138003608305758) (lf 7449468971) (lf 7449468971)) (lf 7181492323) (lf 9150287705672744402968)) (node (node (lf 88520954929301) (lf 134701583253512) (lf 88520954929301) (lf 88520954929301)) (node (lf 65425170161687) (lf 1071946878650351652) (lf 65425170161687) (lf 65425170161687)) (lf 16175194289) (lf 9150449837458353291292)) (node (node (lf 12819095707) (lf 134700241453078) (lf 12819095707) (lf 12819095707)) (lf 5033730115) (lf 1157561459784024256) (lf 9150422829054728552500))) (node (node (node (lf 1188963496369373188) (lf 954865382429720634) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101166882275492) (lf 1103486374122078256) (lf 101166882275492) (lf 101166882275492)) (lf 52232909905995) (lf 3285391)) (node (node (lf 46732801155093) (lf 136353669906516) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 6980042760) (lf 35737416622125) (lf 35737416622125)) (lf 61029942616163) (lf 1116976278525100056)) (node (node (lf 85232590957989897477251082) (lf 1130485979237498892) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576115755) (lf 855777393594843178) (lf 34638576115755) (lf 34638576115755)) (lf 2023651) (lf 1116978477548748828)) (node (node (lf 88521357631641) (lf 134700510019610) (lf 88521357631641) (lf 88521357631641)) (lf 99740291233317385788735498) (lf 3326217) (lf 981883681659109428))) (node (node (node (lf 112711552966797) (lf 954868680964603968) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 16443179096) (lf 102816082649251) (lf 102816082649251)) (lf 14832853149) (lf 864790088797028363)) (node (node (lf 117108257235077) (lf 1080987063388291168) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174817457) (lf 828750302432985110) (lf 16174817457) (lf 16174817457)) (lf 58830516477995) (lf 8412724187497681911832)) (node (node (lf 18143888187405) (lf 1130485979774369812) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 1071961172301643838) (lf 35738356244535) (lf 35738356244535)) (lf 8121147447) (lf 864785693569187884)) (node (node (lf 8265006124671624741008) (lf 137999447425056) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 15906480269) (lf 3227927) (lf 1116991671688314932)))) (node (node (node (node (lf 286739) (lf 1080983764853276726) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 1130500274633703462) (lf 55528894341157) (lf 55528894341157)) (lf 14295916691) (lf 3195179)) (node (node (lf 3288473613) (lf 1026932872072429644) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 134706147213380) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332690018337) (lf 1117012562409111563)) (node (node (lf 86871620378770) (lf 137998104625160) (lf 86871620378770) (lf 86871620378770)) (node (lf 3557064724) (lf 855785095008075808) (lf 3557064724) (lf 3557064724)) (lf 1966319) (lf 8043555121041219354652)) (node (node (lf 6375612447) (lf 1130491477466808342) (lf 6375612447) (lf 6375612447)) (lf 35738289045536) (lf 2105581) (lf 11543593004))) (node (node (node (lf 2483200005) (lf 136347495776310) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 1103486373719425066) (lf 125905692565637) (lf 125905692565637)) (lf 1728663) (lf 3162443)) (node (node (lf 10134659219) (lf 8855464092651374805076) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 720657306387382280) (lf 11879702699) (lf 11879702699)) (lf 15302680738) (lf 8264916047727113371672)) (node (node (lf 87971199107220) (lf 16443179016) (lf 87971199107220) (lf 87971199107220)) (node (lf 531454995955236886) (lf 855785095410728998) (lf 531454995955236886) (lf 531454995955236886)) (lf 974947) (lf 9150539909450900865052)) (node (node (lf 14966841503) (lf 137998776467478) (lf 14966841503) (lf 14966841503)) (lf 11953940561512599404548) (lf 3219847) (lf 8855355988668131672116))) (node (node (node (lf 352267) (lf 981886980462428218) (lf 352267) (lf 352267)) (node (lf 12349472932) (lf 1130514568956166192) (lf 12349472932) (lf 12349472932)) (lf 51683154083914) (lf 3219847)) (node (node (lf 83418980732527781374738436) (lf 119853881802842) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795126800) (lf 909828289194442764) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 61029808365607) (lf 102264782405656)) (node (node (lf 120407060603027) (lf 1130494775330652172) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820293674) (lf 909823887658270768) (lf 34088820293674) (lf 34088820293674)) (lf 2056403) (lf 9150666010240467468316)) (node (node (lf 88521223381137) (lf 1103473178908606496) (lf 88521223381137) (lf 88521223381137)) (lf 14631403723) (lf 3260685) (lf 1008905279423381556))) (node (node (node (lf 918828892453732493) (lf 1008911876493148224) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102266125508770) (lf 138004682702958) (lf 102266125508770) (lf 102266125508770)) (lf 14832804045) (lf 112155286749191)) (node (node (lf 117110136348821) (lf 136354475212896) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 828753600967917590) (lf 1466419) (lf 1466419)) (lf 58830449360938) (lf 123155503644696)) (node (node (lf 17594132365324) (lf 1130493676355878932) (lf 17594132365324) (lf 17594132365324)) (lf 96111964126363120197550110) (lf 2039929) (lf 954857685848326188)) (node (node (lf 2885984291) (lf 137999447556128) (lf 2885984291) (lf 2885984291)) (lf 7449862223) (lf 3162395) (lf 136351522422836)))) (node (node (node (node (lf 1204357) (lf 123152416636982) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 1130507971215212582) (lf 12148056227) (lf 12148056227)) (lf 1744981) (lf 3178801)) (node (node (lf 10805715085) (lf 1080976068271980620) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693858444) (lf 1130525565817438282) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101321377) (lf 15033171975)) (node (node (lf 48929945346069) (lf 137998775795720) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296319124) (lf 101165808025632) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1958062) (lf 98966515908636)) (node (node (lf 4228112407) (lf 1130496975025029142) (lf 4228112407) (lf 4228112407)) (lf 106115691323553) (lf 1941725) (lf 981883680853508148))) (node (node (node (lf 11074117765) (lf 16643981366) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 138000118513706) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66526963769429) (lf 3342681)) (node (node (lf 10403111059) (lf 1080980466318491732) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 82469277843464) (lf 11745452199) (lf 11745452199)) (lf 57181383442500) (lf 9150395792063801491480)) (node (node (lf 1269787) (lf 16442228744) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 999900283486847014) (lf 12416622745) (lf 12416622745)) (lf 811059) (lf 8855446047466539712540)) (node (node (lf 53328528777241) (lf 1130494776270176282) (lf 53328528777241) (lf 53328528777241)) (lf 50032947060803) (lf 3285391) (lf 8265096207105371308084))) (node (node (node (lf 80999653353768227677749252) (lf 123157785346106) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 1130525564072607792) (lf 58827831877675) (lf 58827831877675)) (lf 122610245001371) (lf 810733698323546123)) (node (node (lf 117108257235091) (lf 14630600794) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 5903633724897170210836) (lf 12953460911) (lf 12953460911)) (lf 62129454243941) (lf 105563317338136)) (node (node (lf 981871590655615122) (lf 1103486371706159116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911276715) (lf 111063023042628) (lf 105015911276715) (lf 105015911276715)) (lf 1728691) (lf 98967589650476)) (node (node (lf 123705863938193) (lf 134702523744288) (lf 123705863938193) (lf 123705863938193)) (lf 5167988804) (lf 3244303) (lf 123157382692916))) (node (node (node (lf 385035) (lf 125357211287616) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 134702925807678) (lf 26941055131661) (lf 26941055131661)) (lf 53332690034767) (lf 954868679756480523)) (node (node (lf 7822230220957885309074) (lf 15301689444) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187603) (lf 101165136805910) (lf 3557187603) (lf 3557187603)) (lf 15906676941) (lf 9150611964845915668504)) (node (node (lf 88521223348365) (lf 1130500273425743892) (lf 88521223348365) (lf 88521223348365)) (lf 106115691405487) (lf 8121024600) (lf 116559775957036)) (node (node (lf 11208532131) (lf 1130500274499485732) (lf 11208532131) (lf 11208532131)) (lf 16175079629) (lf 3178785) (lf 12482723894)))) (node (node (node (node (lf 1089541) (lf 125351171489846) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 134701315194918) (lf 12148121765) (lf 12148121765)) (lf 48384216547348) (lf 3309873)) (node (node (lf 1319057) (lf 136353133035596) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 16442523736) (lf 4228259887) (lf 4228259887)) (lf 1153045214564941984) (lf 131948912394247)) (node (node (lf 18143619751945) (lf 134701180551176) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307680279) (lf 828753601907441700) (lf 34638307680279) (lf 34638307680279)) (lf 62129789796400) (lf 85769020948508)) (node (node (lf 10805829783) (lf 138001058545686) (lf 10805829783) (lf 10805829783)) (lf 1153027620231119024) (lf 17249018049) (lf 1080962874132054068))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 1103512761998884906) (lf 11879637157) (lf 11879637157)) (lf 1549291054346960920) (lf 3162467)) (node (node (lf 29139004465171) (lf 1117009263874359380) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 87967909806088) (lf 16040452263) (lf 16040452263)) (lf 1099008066820260004) (lf 1008889885857595416)) (node (node (lf 50031738740763) (lf 138003608223752) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 828759099868315690) (lf 16711688377) (lf 16711688377)) (lf 2056437) (lf 8855464061865049227292)) (node (node (lf 87045020344130017658339344) (lf 1130507970409906202) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 58829979607107) (lf 3211529) (lf 8855392017465150701620))) (node (node (node (lf 112710479126669) (lf 1080966172667363386) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 134702926594110) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 9224371956933029609626) (lf 810742494416699403)) (node (node (lf 86321931657349) (lf 8855464099248444571744) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686289) (lf 828753600833699860) (lf 11879686289) (lf 11879686289)) (lf 1621357445551800420) (lf 8855392002071987912728)) (node (node (lf 1286173) (lf 134699570495500) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 12348883032) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2007253) (lf 7084387488397454164012)) (node (node (lf 7084274890716363292816) (lf 134700912377888) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 14832738507) (lf 3178773) (lf 125356405981236))) (node (node (node (lf 81605370723245044590002182) (lf 1116998268758081600) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299309580) (lf 134702925938750) (lf 26391299309580) (lf 26391299309580)) (lf 1576312652513787934) (lf 13690830859)) (node (node (lf 1237015) (lf 131948912394342) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 1071939182068957206) (lf 12148170915) (lf 12148170915)) (lf 1957999) (lf 1116976278525493272)) (node (node (lf 990879889489084564) (lf 1130507970007253012) (lf 990879889489084564) (lf 990879889489084564)) (lf 864796144299262110) (lf 136905708437688) (lf 9150593961442522431532)) (node (node (lf 11476983971) (lf 1130514568150859812) (lf 11476983971) (lf 11476983971)) (lf 1974417) (lf 3195173) (lf 13690830902))))))
set_option maxRecDepth 524288 in
private def p22919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eec1c1838500da01a40c381af035606841e9815f07a214b40058bed133626444c589a5135609d4272844b0ef12fb601e8bcf09ca1e3c27283ed0b062fb413a89b51406281c225851b11a92fb64ea89bb125a04640488c028017002c4cb4bcf854e013c52789ff13c62a5c13a809507de2f2a005c9d3145626e451c8a33012a0a8402680ad07de112c00542598b0a304209cc5890b0a096409c8bcf057a2fb41488c1183fe09c2548c1ef009e0f8c5488a9d00660e9c00a4c018b0a30025e7c13904b216242c28c11030e2f3c4f883970522304e15c83829823304452e8bed8b0a2fb41bd4c11827228a412c82730b1216141628291057209c400d8bf1139601346088c0f012a27c45ff8a6e98230ae45dd8bbf010e06bc5544c0f853a00fc2c28c05981a2f2a09cc139030e301412c82891482013c1458a5d053606bc5548bbf035626c401e81a113e2025403f85d30b56185c13982cd0b0a30361c2837a8273161409c8bd7857a0e0a09ccc0504b20a2c52e894501260a245208a2903e200fc5eb815f17fa272c01b8bbb00d60a6c02782730b0a0dec1c282cd0c2e16ac1f185a90c1a2a4454e825b004e0e9c09c801497b7160c5e58bbf17b5302e0c8810097b305cc5fe4bd797ae2514602825917de0af4514828b14ba16141bd838517b130263268600980b258c12c8633072e27c4046804b0b1230145208295181206bc0d581a7155226c44e58c0b02322512605c03d177e2f3c5fb807f054608fc5144c0984b218cc159858517da0dfa603c64f0be130164b182590c660e5c4f8808d179e0acc02582730b0a160c14282711412006c0158bf11396058c02b85c90b5617bc602837f035e06ac1e88aa913622a74056844b0289301612c8bed0c6716242c28293052e0ae42dbc1f904e1002e0a285f10bea16bc2db85d50c6601fc00583c0872f06842c282b3072e0dfa12cc25914dd300e01e804f0b0a2fdc03f825304aa21825fbc0ad007a2fda5fec5850b06056212cc58504b22ffc5fe8a5d18030e4c1bd4bff8b0a06841ca837e97fb2f74520825913e2251401d8095179e0a6c0278bef035e06ac0d38aa91362272c5df811917f702b45fcc07f17ef175c5f9c5b30bce040a5f8c1a706f9096612c8bdd148216140418085057a0acc5148a5d04ea09dc5048963006e01a40af837b070a0e544f8894517b32f64088811f023226244d88be5815e043a5ecc095179e00fc0df85fb0b6617040244bc58bd2191c3034bbd820201042f2864d0b791c3e2fc86618c9e178212cc5850cc209641bd46618b062f6404081af0356069c0d08aa91362272c056870f177909662c28383070a2f7452085830b0a2f943b0877904b219845ec804f01060acc52e8bc513e20e545374be597ba2f945204bed872629ba5f2cbdf070a2f945ec8583009e2fb45548bef01060a6415e82b31452297401f8bf297db013c5ef838517da2f945ec858507062efc2c18299057a0acc5e68a2914ba272c01f8bcb0896023c5f88a9c97eb0f8c1e64bf1879a0f8c4b14bed97be2fb455489b1007a2f945ec8583070a2fc4041829905660ae452e8a41009e2fce5e28b8913e12fc65f28bef8b0a0e0a5f6c9b1007a2f942c28bbf17d2014422589cb17be0e141c185830b0a05645ec808305320acc52e8bc5179627c4047817312c52fae2f581f1046a16ec3044be98b062ef25f3c4a509d12f962c181af034e2aa44e58be388962ef25f0c60900fe16ec2ed4bdf8b0a0dea5e6c5850b062f325eec585057209b25edcb8915512f665e78bd793e229bc5eac58517a70e541bd4bcf830e16142c1818903162f3a5e8c1f104692f3e4d889cb179b02dc0ae4bcb859a2f2603f8617178f19342e94bc58b0a160c04a82cd0c2e18742d585b70ba617f403f8bbf1552122c24681c302be2f0c0ac89ca8e1f272c4f88bc3177e01342c5858308961c3c0a2818102fe17d401a806d0b6e0f4c31983c1074e2a425e1c15f02c2058c4c48963178300d40344bbf8b060fac5dec3d115392eee2c280811773020c1c14bb7844e224a1bec5850b0605721bdc37d010a0dea5dac55f08de10922bec55f0af92eb62398bac97670b941d24bb187fe021a0fdc1fb0039109e2ad840b084d114620284508677038419d4baf83760e32213c0ef084d0cee2ad82fd06760c5a071c55f081611c407184268af306e41c642eb8ab615e216dc58506be0d84181826a83af0bac16d808680bf11cc02f81d703012eb60ea805f03012eae15c826897530adc1354ba78aba12f42cb8424913b0d7c1b181f911330ae413548938ac20ccc18a48919122224c26b84dd1131224e44e84d9112d2246449889109b6223a2c0c59d0b012e9616786011747193430b43638b0a0d8a310c64d0c412e8632385e883fb0bf418a41fb83f607f42ac4b9f8ada15e25cec5470aa610d25cdc59f0b012e662228b8917192e5e09381e9815e03d20f1c1e90102078a5cac55b0b012e4e04281e4972316144304b8f813a0bb224dc49d093616625c6c939089624fa5c5c561044e13125c4c1a3092e122a10ec231043a00725c3c567087a15d25c2c4730b312e0e1dd844e97030aec1364b7f83fe09a25bec3bb08a52dee1fe8086817302e40ab4b798ace15d25bbc40f00392dd62ba853306112dce281850500fd2dc617c8367069d2dbe0ff82b70479) (ReplayFast.packedGroup 6 0x1fa2286cbbb0c0604e41f68051148a0a843198bdd0a1a225c4e98929007e062c03f85d70b6618142e985ab0b7a04640208005147a132c11b489797aa16ba42dc07f0bae16cc2f381088a1b2f7428646339776180c01f813907da01441658a45054209cc319885b147a24a428d8093119e061c0c58c1f17b2274a42dc63304e62eec301813907da014452285890b0e16142c182b904e20d3400d8bf11826303c04a89b30a5a27bc28d84cb11a2216c47f83bb00ce225a609c18b032226ca5ddc60302720fb402882cb148a16145dd8997057209b4138834d04e6006c4c78bf1012a262c0c48c0e977713945dd46198c320b3a5ddc5890b0e14b44d78a278a36132c47f45af8596267c61081a10b0a0dec2d781910332160c4de8a2714d116be1658c21069a0ae42c2837b070a06845dd860302720fb40288a450542160c5168bcf12aa2f644de80ad171229a422585af012624c22d7c03f181e01fc13982750baa27e42d780370be201a40af8144929b09d44a646038016180c5094bd380460102513cc4717f9180e00585850c062f4c4e846038272002c52282cb132a00f41f680510542161404a818b00fe174c2d58617144e146c301434d8b0a30d2165cc1300160d341658c058d3e28725e4c64f0b95233e5e482ce8d3f160c1e842cb82720b2c1a6858309960f4454d4603981a0b4a1a6c1ab179a0b2c0058139069a26dc26589c8869b04e4301800b069a139434f843114450d3609c860309ca0b2c26884cf119e113429d834d1721233e2c188d68d3f160c22588d68c0706ac5e68c23059604e452282a1001616142c18a0b137200fc1e884310a1a28cc51c83ed032a112c03f85d30b56185c1bd838505a6140446b450b806e01a2165c1ab179a04e452282a10016160c1e884310596304c5058a39137228cc1f780510a1a00fc2188a390b0a065460284311472112c0ca8051007e142c03f850d812624a2285c27300a200fc2ea85d70b5e16cc2f886310c0a08dc0078013177605141e0815f07a601540378950859706ac2188bcd02722914150800b0596142c2728603136e14345114603809e00fc0f88bf504ba180c327860e8a1b04e40058a4503560b2c28584e50b06112c467450b809e06ac218858307a22f344e08a1d152e06541f78c0f012624e2165c04f0862160c1e88bcd054209cc13a82770a16146c165850d1382287454b8195007e2fd41f78be08d1b309c302450d8b060fb4272869f0a1a00fc625868c8a1b0fb4272850d0b6618145fa8a268c8b07641d2450d8c8a143234fc04f12ba280c5118037007e026c0368bf507a6180c54585af074e306a285c431179a0a8462483ed09ca142c32285b30c0a1a7c51188d5807e2fd234fc5890b0e14b42c1869f11aa2fd4625c44b136d312613b827504e6013c218858307a20a844ad8a1d13fe2a5c01f8bf5006e0fbc30186050b5e16cc2f885d70c8a142c12b858307a22f344e082a1013601a4218815f152e0fbc0ca807f0286025405389e3183a2602616c585185a23fa5d2ca1d12722fd40498ba4988706240b18c4180fe016461fc5d30c9a172242dc5850b06234442d813d0e8930f62eb807e982706ac6094c3783d609c25fac1f1046d296e2c18bf4948b296c4968091148a2752616c25710b530862c385851859296e09c8c030016283c155803f0b0a30840428187034e26ec026807f0bae16cc3028a5b099608dc0f581f104e228aa610cc370016283c09c8c49182628ac61e8c21187d30f60f882ab007e30f45e689bb18060aac01f85830c0a16cc2eb807f1882065462189d4982716146094c498b0a013402789bb14560df415c8c45803609c261fcc03055600fc2c2807f0bae16cc3028383057228ac0f88c3c948b1614522837a984331046108c3997b2275261bc1391806002c50782ab007e16142c1863312a62f740258a2b06f630e461f8c3700fe31044ea8c45133630840cc8bfd14ae311e0ec848a988b160c5e689bb032a310e5c48a56988306240c589bb179a266a61fc1f1055600fc2eb85b30c0a30f611b8c3b8996296a61cc58506f6254c04689d5148b0e545224c378096061c0d0807f011a2752601c58307da01e61e88a4e8017161415e800b030e0e0a005c1391806002c15e858500f230d60d0838280f3161c2c28c2d054e013c3198bdd057a1614120837b07060e140d781ab00f230d45e7894b128e253460b890e986b27544fb892d182e266a5e7c04f04ee023c00440798b0601e41f683d1179d300e005863317ba0af409c858518060e0a619c5e7020130c62c183ef171228e2617c3d11381187e020800302010b46168807e8c33193c30c400b801609042c385850c3e0684616c3a506f530a6614807e9857192c2f34c298bce309e32585d68c3f0af45f742d18bb60b442ddc5bb0c3d00261508583059a2f2c30b8009007a16ac4cb860d07a20974612c4e51349308e026804f137130864dd81911335307e4dc8191132d30760bb8bc0983718c41e14c198c9a17925fdc03d17f5305e01e80250122046460ac041182301fc5e3cbc70b79002e15e800b0479300e0d081a7035606bc0c38a2b1372265c51c89d30542013401e83ef012a01fc2e985ab0c2e0a842c2837b070a0b4c5f6c51b14791de632385f48017006c5f880190b120af412c82910272161c2c2858306f6)) (q (ReplayFast.packedGroup 6 0x29f40c3803b186a2564025807f18d30fac3834c6794920c8c4cd4c65985617ca2dbc58513ee16dc5154c6398c6272a62cc1f918b1318e1a58a4098c302bc5ee42878b0a0a1c1364c3f987e01fa62fc5d500fd0bee048808b13a20bec4a74c5d814e02944db8bcd1329316e515834b149131662c2828504dd279e08a89e698af27240df46338f1618ca62ac03b0116015c0218c5392c21732465c0ad0201223e46583bb111d3146027825a989f0abc1384c4d8b0a18525e3c5db00fe0fac34f89e2974700ec048818b037e040461585fa93cf047c4c749a98c76174249ec0990516142a30ac1ff056e09c22dcc615002a18ec2dc487d978e010a3c5c78b131e049448b478b823a046c48e46339352279c08c893c8c33161c0948127074118362938512897f26fc5e689a084b30bcc18542538b06094c25f878b10fa2f343198a49134200f430689dd012a062c30c8085035229f45d18a3104b2285c1e8829d14ea01441f588cf0a32144c522ca4515052e8e5d18c498a2e2a0a5d1c3ef174518665e68633134218344ee818b007a29242c585830b0a05740ac801b01620614624861917fd312e1e88a7497470a6c027809517452ffe04d80868c332924518829b009e02542c183d114ea2ffc15f8a1703e20974287860f0a3218625ffca4914620a6c027809517fe2a0a624cbcd1342062c04a803d0b0616141a3827100ce0a6415d83cd150629d40288bff87da2e8e4678a458a362a02306c633179a268401e8a490b0616140ce815d02b22f6400d80b102be25644bf804b011e00a402b85cb0b92193c32685d50c1a2914138829905760f445418a7507da01fc5c4819914f929164ac804b149228c414d825d03e207bc50b89fb04822982503c271146118ce2c3858912de1e3c43a839f07460ccc0ce8bd9052e2e443f482f30c6521f63c589bf10fa25be1c28767172121f6129878b137e12fc4dd829f12de26e4611887d136e07c448c825d012618345d182cc92df161c25f878b137e21d41cf833304a22e443f4835585e60d5243ac58510e921f62c4878f052209044de4879807e16145e88235186e26e243ac76710791e2e25f8a4517fe26ea3c1c605046912fe12984bf148a094c25f858506f60e4c4de44bf972212fc503876790620d9c44044bf92de0b14540838b0a9a14fc1228589097e1e0c3b3887505c221f426b88788f070b7419f82e70f161e0c26e878c92df25bc503c2dd0f1d25be4408b9114c20d9c418425384a62e424aac1d907451e765308241048627ec13a8a488e0f1a7c53a45e194ea0fb454143478b0a0d1a1bec1f904dd0d1e137826d003602141be425384a60d1c1aa82f910610d1e1a388308aa3009c0224347868e0d94139853f0a9a161c2c48367110215444de8241048a0ccc19e89b713760e8c1918277131625240cf810f006e006c2bdc4bd0465154629f85510a9a16244da88930fd2083c25f88f6868f0d1c1b2853f0aa215342c3858910620d9c440857b11261fa42f0833f12121c1c0ce83a305ce241c25f88f7041e13745034707867a1c1c2a888930fd22f3429f85830a9a16242c2815d01621e7425f88f7041e25bc4e6479d84a20e6c5ec894d12a609e44fb45e18b0e0e840ce8bd912aa09e44fc457b8b0614fc2a885450b0e16141048633074206742bd815d02b2242405881d103b20c5c38388eb0bc21fa2319c2090c65178621e8b7485f706745ec425386a20d4c17d82f905e6094c2f08935148a24622f0c5830b0a1e744df8bcd134231244ee819d02ba2f64058895912fe022c08a85e098932f344d08091023217825e6c1a517991786623803b04e601042de85bf0c9a193c30085e117a2285c624895904f209dc4fd823f149131262c18585186a25fc066815f02b2056c040801700d130d62c185851869311e2c185850042008c4ac897f186b02c40ba815a8f3b00ec0278585185a29143ce837f030e06ac0d781a1131627144d98091023204042f486470bb201fc613c3eb0d3e27023cec9bd06661e72522cc2d0b0a069c6138a4506fd30b616082b3059529160d38585148a0b5c1c14a45834e29141608bee984f069c2c282c505960b041c14c1d812e3072610c5e10c9e16fa60fc2f306a1306e4dc84e513812e365c6891898270a6c14e8a0a981f0fac2d54c0581022f024b7c96f022626425ffcbd517e30b0428b4bdd8356043a5eac2c5059527be326860c929b27bc4a6895097a7160c5ddc3d114652e963258604947b04540804a278126023c48749ef84f609dc4fa49c98bf6258632585c0912f00fc5e9485b8b060fb42d54603807a216a190c0a3015a180a165c2cb00160c8460242cb8b060f44165832114c90b2e01f8321059604e452282a1001616242c388970a5a1a7c4d289391536146c26586fd0232278c5ff82b9146630b45d248ff85e60c22468c69f13fd180e5f889b68b670f444d245af8d3e29922d5c3d11439143604a809312390c8652281390c0616bc28684e5064202545ef83950b650c8609c850d09ca2eec2d7860307da014452282a10642061c0c581910b5609dc2d983950b12161c2968881059223fc265896117b227222d5c1f10b0a097430685ab0c2e303416648978b0a0cf41bd45b38b12161c2968a2713dd0c8601f82a10b0a303c03f82750bae16cc3028bd106420dec319c3330612) (q (ReplayFast.packedGroup 6 0x27cc4b6c025008119b604880810076010400f8021129e24f40348a0f0512304a2fcc0210bf10bee042885b0a2e28a212ac255023202440068187010a187c1558517139509560c385cd04aa0464048803b1196179432685bd05f6254c01080408b9b0464048829d0c3d0bee01d8119030e232c2f2864d0b7a024404282fb0c3e010415580250a2e17322fcc16300ad17365208c5914110bee08c818701220a8c30f415b82b6162c0d9800d0302095601d8119030e095446585e50c9a16f408c8091030e021401d861f00820a7415182ab004a16dc143896c84ab0464048800d030e021430f829d054626ec14389b882b7003408c8091030e00ec4db88cb0bca19342de8c8d143500360c380850b0616140d381a9033a003433685f904aa0bec50b8a2313a232446498a0b068e09c4139801b02b60f440af8a1d00a217341c38a0f18ee0a1c323894f0b9e015a2e6c11919220bec0df8ba30bfa317432389710b9e30d402b894e84ab02146268c170b9a320c12a45cd8b06013c0288bba84ab31342fc866d033a069c0c3803b04aa28c44e980910232279c03f85d70b9a192c0018c3293cf313404282ad12db145c52045cd8cda067462689d30232024443e42558cda06740d38bcd030e00ec2c185850b9a09544f3811913b22774636896d054a0084058807f02b6174c0af864d0b92015c13b8c8884ab17342fc866d034e061c01d82550006311c08082a5185109562e685f90cda061c01d85830b0a09540ad80a3177917360ce80910a1a022c2e689d484ab067412a8c7d034e09546438187192f00ec60a4c87854a0a6c5244255834e061c042803b04aa173443e807f18930a941538c4890fb00ec43e4c6d929630d44b645cd826e094c0ce80850122252c52d8c8713c509560af813704a6061c01d808b0b9a095460a45cd811617e433681870076015c2e6864b0bce041a60bcc4d0bf219b40ce81a9034e061c01d8a7d13d628e4048804f054a305c03f85d30bae193432585f70bce31b41c38a690486295a60bc1a90b0630da2fcc66d001a06740d481a7030e160c2fc8a2314fa27ac6268a3914d2013c15282411406305c61bcc37192b0f4454b4c37810a0fb428b8aa88bf319b4006819d034e061c042803b0b06161461b82fb142e274408c8c0f1922324c505834704e209cc00d815b07a2057c50e80510bf2193c2e58057129e0a1c5078387053e2f2a2fcc5d50bf201fc1b581be992700346488c0f0cda06744e88119034e285c17d81870076013c1528c1499230084011894f186a25c2647c03b191b009c0214c0f8b06303a61bc085190630da645c2ad1481322612189d4990f139430689f098e70e1c1694c37810a30dc63988d1190b07dc11e49f5989a28b412089f498e7069c61b8707189a2f4c0278c370cda06740c38583054a305c63c4c37989a19b409b8253033a069c0c38051186e139451889d3055a28b41208c6f982e27d261bcc3718dd29be504824114dd31be042823d0a2e07dc5044c3780a23134336819d034e061c0428517150627c452082a5182d19b6006813704a62f344ca8c4d132e1a7c4d284e5136201de0428516801b06740d481a7179a061c042803b00ee00344c789a11356024415485b30cda31bc03f85d70c9618145e3c0850b0a2f4411a8c37132d19b65e681a7001a2684154819d131e024403b813704a600ec2c383a313360e1c3368c72801b06740068bc718fb024428689d4978f01dc0ce81a9179a061c01d8c7d0552187c4f3811912da27ac61a894b009631fc304863b178d31fe042858517a208d461b89d28c3f00ec30f863b0c1208d400780051779003603b819d0352061c042803b0b0a31f41548c7f001a27ac08c861f0c7618245e88235186e28e230fc03b0b8a17ac30f4c7f98fa0aa403b819d030e021401d80910116252c61a828712da274c08a80a517a22f14080400d98fa0aa403b8187010a00ec63f86470bb2181c11a800d00fe320e28b8c8187de2efa63fcc7d055201dc09b8253033a061c042803b18ee19cc63f82e10a2620d44f8850116e61a36346823898ff16143fb83470eba095c4e94c7d80ee069c0ce81870076311c4ee8091023201042de864d0bca041a63dc583102131e61e889e298ef17a40c3803b0232041a638c07f06e61764323862498db061c01d85830b0a046408081bf014631b203bc077026e094c0ce81a7179a00ec2c3898f134202441548c710746319c1c3867b18e72f340ce898f034e26841c381a9135616cc0c38585179609cc1a3899704ae20fa638cbcd035226ac2d981a713420aa40ce898f012204dc1298187010a00ec2c1858518de01fc2e9864d0b9231c44a3802118e6279c4b380b102b6057c02c805707a609cc1e68347134a265c2728c758c1a26c2639cbcd18e2251c01081a9135616cc0d389a1055206744c78091030e00ec0428c6f182931c65e681a9135616cc0d389a1055206744c78091030e00ec0428c6f00fe174c32685bd186a259c011811f008131be027804b132e31ae14389468b67160c1f585b280ef06740d380850076160c2c28323188e27740488119008216f42df864d0c9e174c2f285cb18d601dc14e82a3149228c41a3828704e209cc4ac801b00ae31b60af815a98d7069c0ce89dd0232061c01d8c6b12fe02940814c6b834e06744ee80910352) (ReplayFast.packedGroup 6 0x56c02682a9030e02142c386090c0218ec32685db0c2e0d3463383a305a621d428c8b730a2626c21a6c1ad000200344c58995035e268415481870c1218ec302864b0c46174412a899706960dc212ac00d035a262c02681a3131e0244042858504da0a1c13985f9128d056e02682a9030e02142c18585178e182430086050c76193432585db0c2e188c03f836f0696265c136827307a20b344d2899b07da31d2000c00102b60e241a6825506460dcc05682a906ca03fc0068187007617040d8839b03da04222d7c58307da31e212ac00102b60e241a6832306e600ec049807704aa17042d78aa88b830c8c3c183728b5f013415485850b5e28e41a587f68b5f061c04285830b0a09b413983d117960fb454b425580760aa4191809300ee0dcc026800d030e02142e082550b5e0fbc63845af8b0a2f6c631827304d90dce154800d030e021443c86050c96188c1b9450b810a18321cdc08504aa0d2c2db850b07361fe2285ca2d18b227e21a6c00d069a26fc00089dd02b603fc04285eb0b5e0e244a78a610a1621ac03b8a8290d700344df804d140e03fc0c380850076160c15583ef1352319c4b682370c1218ec2ed807f0d3e022c53a895908960a1c43584e5146126a6155803b012601fc2e985d70c9a192c30b860505a608dc28088808a1700344df804d030e0204042803b0b0a07241cd8c6701260a7403b8a8307de2f2c139826d14622f3c13a89590a1627ea1a6c08500020d345ef808513b20e4c2a7851713e1153e27f82ca8713000400680850a9e17ac1c489bf069a26ca2f5c1a3035e27721c4c08501fe00042a785af070a056c2c28bdf129e0e2414e82a3055617ac6334389940e00ec4d482370c1218ec34f8a7507d60e224d4c0850a2e2a0c4b6c4cb15010e2602681870076176c03f80930711253e50380ad030e00ec4a78109821208d24a7c0850b0a0a7415182ab149217ae5188a8304da0b8428941098c1218ec2f581088b5f29f41a689ea8a9f056c00080ff001a061c04285890b0a0d94154832318f6153c2d787830362253c52b80930c3e04544c187f7069604f451c872304e209b40bb81f9052d253e19185850fee01341548085007616141a5813d147209c4136828703d609cc4ae82350116008402b89a90c111e0e19182a90f051e8e139825a8f07068c2e0c0ad030e00ec08485e90c8e181c63f45af938a068c4d945ab8c961e0a2a7c0ff08ea15162a2854f086909562c287f682b7000400680850b0626dc4e8834d0346285c511815b04aa0c862c1858518f60d9c428415b800227440d18a23181e02141a68a17001a26dc02681870076160c2c2815b1452144c28c8321141609b413983d1143a112c28382e3141e024c14f82d08a0f160c4364321800227440d18a23010a0d3450b800d136e160c2c2834b0642095441d4321810a00044e8834d142e0a940ad8a290a2614640d18a23181e07241908a0f0736284a190c00d136e01340c380810076024c168827304ee09d44a7850b13e5056e00089d10346288c042834d142e00344db85830b0a056c505834b10a2095622585aa82b700044e881a3144602141a68a17055a303c00689b7009a061c01d85830b0a09b413983d1143a112c4368a130736283c0498bca800309540ad80010642279a000c119012200ec00085fb0c9617042f380410232061c01d8003020500062d781190122061c01d81bf02be1e8c2f285e90c9a191c2de86170bb2181c020801f000200140108027149a061c0408085053a0b34169807f046e09cc28c850700d2144c4b147a3830e024408c81c5035e003401d87a3138a123c4e147a3830e02b408145af835e0464048800d030e00ec60089bd14d202b42d789f918660db22d7c00d137a013408c8091030e00ec62c8a2d17ee0a8c03f83eb0b5d0db601d896c84ab056c08c8091001a061c01d825506da17343d189bf149202b44658ba30bca057c0b1864d12b216f4021893d004a27ea3d1c18704aa0db408c80910552187a1b6c255001a056c08c8091030e021401d89b7142e02b44658bbd1746179c4a7815f02c2192c4b88623180a305c50582a506960dba12ac1b3001a056c08c8091030e021401d8255136e285c02680ad063e2ef44a7836d02be05844b88c0504e6305c50582a506961e8c49e89f303de096c5f986108f4700344db8a1714160d2c4b88a130b0e16242c283a305220c4c18587a2982f09cc01d82870512283c4f9829f004a0b34020861d92c2186a1b6cbbd129e00344db815b023202440c38085007616140df82fb0bfa0db41a5864714161874136828704e60b345074bbd801a26dc026815b023202440c38085007616140b181bf05f617f41a586471416173c13682730042015a17dc0ad009a0bea50dc15f182e06fa12ac3231435056e1c2815b177a0952024cc110091286e0068a1a986716f432685e5020530a60138a72940f02142c281eb03e2281a60bcbf30bf52ef6006858506f60c8c50dc9bf015a279e08c81870076040c2f2864d0b7a0464048866d8076012212ac3850b0a056c1bd8119001a061c01d89b7142e0134056836704aa057c17dc14317e617ca12ac00d136e02042c2872502c2058c0dc8971129e215c01a83f100d5056e08c8091001a061c01d815b04aa26dc02688cb0bca17a432686470b7a176417d807f0cda)))) (q (q (ReplayFast.packedGroup 6 0x20fe0008c4d001a1e761298c1b13950f1e27283c685f700340008c4d1372061c01d82fa8e6b000462689d3001a26e40c3803b0b1625440c081630e0e28e417dc1ad132e046446582fb06ce06fa383c58308961cd22edc5db1471142e1528c8a8a07154454543bf82320bea005c50b001300040428009077e292428b800a877f00046268009145600344dd834b010a160c2c283d1149e145c52e838989ca2182193c2a5069600440098149077e0982004c0850a2e140c0068001189a160c0058389064e0004626800b0b6e140c00685870b0a1c1c1b980091366274c1d18765869620fa1b9c3ed06e500260068001189a308c00585b7030e00ec03f85d90c8e18940cf832706e200244cb834b131500260068001189a308c00585b7030e00ec03f85d90c8e189419383710ba6193430b85bd033e140c3838589001228b44fa8241004a0a441668041129a045460e8972801300340008c4d1846061c1a5825304ae0022383c00d000231346118187007627c452081a315522efc03f85d30c9a185c537827505990c9e0008c4d001616dc281800d1846061c01d85830e0e0c9c4e589f118c6067c0d189b1155202b45df807f0baa193c2f88be302910c9e01d800d0002140c0058c4d0b6e1c1c2c1896f10ea13942718373064e30ba1b9c5830b5e0fbc3ce4327869616142c188510a0600340008c4d1846061c01d807f0bb2191c3128375064e067c0d18373063e112464a4327989a16242c289d90482273414882750ec90c7e193831f0a7521d661181870b06274c4dc8c31034601fc51c85d90c8e18e42ed8bba8f3b068c64a4707989a160c1c4c5eb137e2a0c5188a7d07121c1a281c001010a25b4289800b0f3a140c1c38a448a0725b400080850a26002c2c381b307461e7443a8c4d0b6e003461181870076160c2c485851106140c4e58a4118c6174441d883d05262f2c1de8a5b1539140e0068001189a308c0c3803b0a05220e0068001189a308c0c3803b1506140e5e58503110121d60428513148a0b2443a82c90b0a20fc0428513001a00046268c6304ae2fb23cec58703660004042896d0a26002c1d189a90f3a220a4d7c11917451e7662683870f3a28c24d4c001189a02144b68513001616dc2c381b30746220c1c38a8313520fb438349a9801a00046268c23030e00ec467496d8b0e162403b852c929f29f40d689a090f3174c03f475f94b629d22e8c38706961d7a2dbcc87053e28c20adc0930a4e2752000c0850a2e00040d5815b069b0d3415582ad142d0d3651482a91505056e1a68001033e06ac0ad800d030e021401d85850b6e28a44e589f115062aa45df804d00fe174c32685bd0ba2290413881f9141217e601280448ba300344e5804d030e00ec5df807f0baa193c30785f10102160c1a581f104b609cc5e18143028e000c2258a9d079a0f4c6218a5b12c516de1a680010356056c00685830b6e288c53e89c50ba228e41a585f90ff30fb464a45f98ba228e40f8800d138a01340c3803b0b0601fc2ea864f0c1e09842728c948ba300344e2804d030e021401d85830b0a09c40fc83d114062a5c01283ed0f0516de1a68001033e06ac2c185870bf20e8c2e887f90d3e16dc4e88a17143a21e4507486b870e21b22dbc86b0b0e06ac0cf83a3010a160c2c281eb03da281c13885b713a628cc43cc387089621b2435c3ef030e00ec026807f0bb2191c31c85870356067c1d1894f10d621e44f1844b0641253e1f781870bb629d2435c879070e21ac1904879809a0fbc2c1886d135221ae2258a4e8ff3161c00081ab033e0e8c1f7800d030e02142c289b7137e26cc4dd89b9070e09c433d81eb135117462c380010356067c2fc83a307de00340c3804f0ba226dc4df89b3137607c41c389a88bf30fbc1a6800d0b0617e412987f907a2306a3fcc00d030e021401d82871292012c010878380fe18262e9864d0b7a01122fcc3ef069a00040cf81870076013403f85d90c8e18e434f85f90bb6278a2fcc3ef069a061c01d804d00fe174434f85d90c8e18e42e9864d0b9202142c28609089628cc136828704e617e44ad4609830e12022edc44b090117461f7834d030e00ec026807f0bb2191c31280010356160c1e881870b0617441c48a748ba3160c2c2834b10a20dd4430844b0892138c50e85c1864a16ce18e853a84ab160c2c2825513b90e6e272884e869b00040cf81ab02b6003404285830b0a0244049808b136627744f589f113aa252c1438a5b13a609564f1834b09ca112c427400182b600040068187010a00ec4c58995135601341a685b30736265c03b89b1055609542848093011631ac4cd450997c208da1cdc001010a0e6c28b89b0873700040ad89ab001a262c2c1869f134a0e26225836f89ca235a0adc001035a26540d789a10346263c042815b070e25bc190899b18ea0d34006898b009a0aa4048818700760dbc304863b0bb601fc1de83738d3e26921b7c2a9046e095626589ae82b700040d68995069a00344c5804d035e268415481a3131e02440c380850076160c0ad823706de145c4cd89b107a226941f6807f0ba61754326864f0b92183c12a899706961394130436f869a00344c5804d1342061c2c382c5074621d403b89b10a1226a21a6c0850b0a07ac0f88271132d056e01d8001035a06bc4d0800d131626540d1898f0122) (q (ReplayFast.packedGroup 6 0x13242d9413f949e28cc1b285870b12161404f809b13c60e8c4ad829304ee1742006c5890b0a09b4138808703f20032005c00b027e0b040a08a7c827f00042c28141070629f2005c13d027e013401d8147030e0a6415a82c10576002c5188c691492022c0108277187e015a0c3c58307a2051c22580010b0a056e1c18a74828300042c485850696050451c4147800216242c2834b1352050615d826d04e207e428980870a4e003604d8296801327fc03f80250c110006042800d0012024c04580011376252452d860d107d000600081a3033e1512005ca7d12b2112c3af40018012024c04889d5000230044ec400180120244045894b14b6278c00083a713c1000600480910116252c52d89e3000231344e9800b13e2139404989d500e6003461189dd04aa0d2c4f581ad131e02b40a0823f1399050601d802503de16e4130400b80120244042815b0a250026042858300120f4428b883e801300240068001189a308c0c3808500760504005819f0342068c2d889e700fe17542ec864f0c8e17c430786310c72145c2c183d10362051c19380ad02920d2c17dc36f14e9051e4d88147150506c62ed8bd2828f02b41a58148801705040068001189a308c0c380850076160c2c2800b035e06b42d8807703620f4417d81470be2193c2ea83bf00fd051e0a28147015a0d2c4d042fb810a00040d785b1001a3134611818700761e8c17d807e836301dc00581af0282160c2c2815f03620e241e883bf8bba17821c4c15f036201dc0428001001606bc2d881ad028200346268c23030e020401d858300fe174c2ea864d0c9e16f42f8860f0c620efc1e88327015a05241a589dd14ea04641e3800700850c9e4d089a5054f0c9c1e341b180ee0214000800b035e16c40d68c4d0f461cd2005c001189a06c400580850b6204e41538009180228b20d8c00b000200244f38141001a31346118187007601fc0d88c01035604e40068001189a308c0c3803b00fe175432786310282160c1c483d108fa004405683c7134911f64ec800d000231346118187007601fc2eb864b0bce25b21c4c001189a28b20d8c5d90c8e18e42ea864f0c62183c2f88c23030e160c0d88389028e0514008847d06962a0c1e883c714e911f62ec86470c72274c51c847d091e28da1c4c1870102160c0af8389077e17ac4ee83d102c2058c53a897f12b2139401a83c507a601aa2f5c5830b0a17761a58850877f27c45418bc3069609cc0a4800f04b50e262c189d3129a28e423e81b9036e21b430c86e4837f177403f4141801200340008c4d1846061c042803b0b0605040cf81a1034626cc2d889a913ce01fc2ec86470c4a002c1e881bf05160d2c1b98a9708922e44441837486e70d2c2c28388851726ac22589a4837f2aa42258be8828300040c380850b0606fc0d781ad051616c40a085eb07a2145c2f0834b11a20efc1b948d193620fb44d243bf80760efa2f5cc4d0a2e1e8a2d8cc49189a28c428b850a82830a2c0df81ad001a00046268c23030e021401d858300fe175432785f10c1e0f4428b82fb0282050c00780ad04c230944d84141837e0a2c17d85d70c96179c0d78475030e05041a5894f13b90bee2eb864b0bce174c32685f7035e00046268a3105f6274a145c1bf035a17ac03b828b06e70dcc4f8428b800231343d1807d027604f40af8009001a308c0c38081007605840b1828b07da1a7c4d2898112b624f460289ff04e607bc12d86110c96179c43a428b82c601f409d813d0b0a2fa45e18963077a0ed4139828b1082097c5048a910c22192c2d847a397a60fb452045eb837e06bc0008c4d00ee17ac285899e8bd706fc0d781ad00ee04f40af800d000231346118187010200ec2c1807f0baa175c327864b0be2183c31885e70e6a0f443d189f10bd6278c19384e50786097c1e9805504e601bc4a547a3827604f40af81ad001200340008c4d1846061c0b0816310ea259c4a3893d0f451cd60068001189a308c0c3803b00fe175c32585e70ba619342fb800914622f4c4e989970e6a24f463741bf801200340008c4d1846061c01d85851352279c4de81b100ee04e4153807f0ba619342fb88d1130626ac0df89ea9307000462689a9001a26f40d8807702720a9c00489e71846061c2c1844b07a2278c4d2811917f523460068001189a308c00489e7030e00ec4d489bd036201dc09c82a700fe1754327860f0b06057c09e8983027a057c0068001189a308c00489e7030e00ec4d489bd036201dc09c82a700fe1754327860f0b06112c1e889e302c2058c4c0895b127a234460249bd800200244f38c4d135200346118187007606ac4d9834b054a01fc4de85d50c9e17c40a18003001a00046268c23030e1e0e01d878293cf02142c1860d190230da4dec15f000231344d481ab13660a941a5800d1846061c01d858300fe17542ec864f0c8e183c312800b137a2aa44c1c9eb07a205840b18a97130625742728c0504e6097a4dec9b3054a0d2c2c1844b17d20dc44de83d104a926f62c585870b0a06e424f88569367160c53e83d1089629d24d4cbd3089628e24cfca31054e2a0a4a7c875129d06fe08c8c0d037d25b643a899e91a309cc0068001189a308c12d825f03de282427288d0929b274c0b0897291970454021488389c60c7a3d1c997128e264460281ef0f4521d601d81190205) (ReplayFast.packedGroup 6 0x13401d813b069a01fc2ec86470c7200242c185850bba000426783bf1471133e0c9800909010ed60b18706827f0abc04340498902288a004c001001204fc02480890122024c14383b50566021a024c0010b0a133c5eb84e3099e313409f858314920f441a485b70bc20122271c4cf07ef00041fb44cf8a06138c267854e89ff17dc0e244cf89c6000426744e38a0613fc09f858309c60f442f04503827e04e42818139030f0b040c34503801204fc2c18001091604ec246804d142e292453c828707a210c40068b8918261e2c0c48a75134228c402483bd015a07c443a85e50bd2193432385f70c26070409e826089c70d3402444cf8b0a132615983828093002409f804d007610c44d08a79032204740244389856a0eda143c5831712277209fc0090002160c2c2813f01120244049808b076a0e241a582870d3e2e244f189d1086204ec4c789f108930c8c27287f2876b160c5c489d48713160c5c489d30362252a12fca410362258a09fc13f0b060e24004413f827e064c00480010076160c245848d04be10c44d28a95015a047408185e50c9a17dc1da8b8913c607141c38a4f07ef0ac41db43b5934a0a9418f8a1c84bf002409f84c90b060004245848d06960a940c9804d0b0a0fb41da83bd1082112426784cd086217942f48b8907ee0fe4326864713e218cc42f80870bee184c15881c504be0b2452e44cf857e133a224c58509c604ec2248a2906461fca271c3650b06161c2c2896f107a2e241d144d1870e20f2267c3f70a25132609f82a503260024026803b00fe175c32585e709920dcc21889a5015a040c08e8a94899304fc152804d032600ec03f85d70c96179c00484cd069211fc264800b08622692266c03b089202b4081811d154513262c180090002122c09f82a5009a064c01d807f0bae192c2f385d50c9e183c1a5858508fe07c413083bb0016112428783f71085112621889b08017064c026800a827f002409f85830713000424583f1079904fe0c980090002160c1938389027e0fb43d18431189a23445c4885b0646278c2e683bf149d04fe1c482ad03260024026803b00fe175c32585e7027e313412ac431132e02b4081811d146d04fe1c482ad009a064c01d807f0bae192c2f3800904aa112423f813f0862002c4d2413f8012064c156804d007601fc2eb864b0bce11fc226813e88ff00ec2188995015a040c08e8a20827f0ab401d807f0bae192c2f385d30c9a185c1b285850862041c23f826f04e60b34167896f0a0214240f9813e88ff175c32586050ba619342de803b03d607e411a83230bf22642083c03b18ce294c4cd811d020d11f6088810e889300041dfc2af076f02840434255855a01340c98a0b086209521c4c009064e160c2c28a41153a31345148389077a10c44d88b8912de02b419189f10fe604f44d74389948231345148365069a064c0268431001626c2193c32706930afc28b43278002064c09d828b086200345058a37132e0c9608e831f8646187a145c29f0552283a12ac00b132d003615d800c82770ad4306400b815a0c8c30140098b060f440058009155201340008a97027602240488093011627ac52b895d072e29f40d88a3909ca0d2c12a82878562021a12ac09314ae022c4ae81b1147201cc5548a2303e20984308864b0c0a09542658aa684ab01cc01d8bf483630abc143413b80122a5c09d8a7d0016002416580010b0a0acc0d8837e8277002c0048aa9027631341b98a388277002c0048aa907da01340c9803b055a01fc2ea864f0c1e288c09d8a3909ca0d2c0f8826082770024511800b15520fb4026819300760ab403f844d0276295c12a851b154d0956156807f0bae192c3028585119e09cc13781eb0a1208d426884cf0b6504ee2ea864f0b5a174c32685c90012013401d8585055e0a1c136827112ba09cc0f580210282015c1db813b002908fe1fa8086827304e454140098b060f4400441418042016a004c44b00120504225823f1466002414c808300162a742248c81032a0134000803b0b0a0d2c43084e304aa0ac4527809300fe176432386250c720dd41b88385070e278c532831f051604ac0f3848d08fd0956005844b153a08fc519834b00120a646408195009a000401d8585143a07c412a807f0122278c19283230516299409586cf021e02bc54a812313010c9601d83750b56188a12ac44b143a16141a5886109c611240ca85d90c8e18942e08374847f002414c80830016112c6408195009a000401d82b9189a0abc53a8a1d149e024c03f85d50bb2193c32385f10c4a08fc1ba837106460e141c3828b14ca278c09581df021e057c0518142847f002c640804d032a002414c803b08960abc5278093189a287454e82b914ea11241a4813f02b7132c54d413f80fe175c32586050a1208e40fa83250a75002622580010b0a00240ad8087014204fa004c00b08962a746408195009a0024049808b149e0a1c4ad4141985a29d2004c03b0b0a31341388a1d03f20aac004400b8b060f440a0800b009a2a5c28b8299056a0b0452b8a7d0126064c11f83bd172108fe01d807f0ba619342de850283630e4c534418780022fba0a0c517058226cc28b84490896160c1e88140828f024c045895282830aec15f82b5053200ec5198a4f143a024c0f88a9b150a009c02285bd0c9a18045fa8235099a))) (q (ReplayFast.packedGroup 6 0x160c2c2800102ba02c40448bcd020a056c1a68009003e000c12982cb000a01241f583ed077a0952002c34700a2160c2c2800102ba02c40518089179a00ec03f85d30bae193432585bd0bce0c9c1618005192226544658970800b014401d807f0bae192c30285d30c9a185c2e482730006094c1678bcb0a020c842848239077600140f6832300b626441448946858700ec4cd89770586283a165c5830b0a00040ae80b101462f341cd83c0803f000c4e58397137627044db805107da007c0cb80070862262a00fc0930006094c01d858500fe174c2eb864d0c9616f4302801f13160c8c26782350a0207ac281401f8126000c00f80af12d2225c09189c2803f000c01d82cb06da01044da801f03f20072165c00108f909b616589b08477293c51584e514b9056e1a485830002056c24583fb0a1d056e004815b179a15120adc28b000626ec4e089b70126056c218898b1386065c192415b8006000400689b903e2094c27380511376024c01d85830b0a001c4e28c270a1201fc2eb850f0c96146430288cf17a2095c2b4831d10a2111c29d414781360612082ca1d134a260419181150c3d02260008091012630e40a340098006094c2c1813b011204e400484e5189500260448009055e28c2044c13b0002041462682b101120dba082c58307a204ec1a6800304a6000401d85830b0a09b45e6815d0112028c05882af07820f142728a1d134a26040f88323022a04142f486470c0e056c11d43c5979a28cc4cb819707350f0601d89b1148228a40cb832317d60c9a1cdc5830b0a00040ae80b101462f340018253007601441f684e5141625cc4cb8115064604042f486470bb201fc048808b13a62f644a8426d800216141cb82af04da0b7e16f80868113162c2c1858501110e5e001879c86df000c12989cb0d3e306a193c03b136226241618a2885f7065c4d889a5059713944cb42c3864628f2044cbfd02ba02c404480868133008c4654089813202740c24009800600042c18585137e28c4622815c800f065c0cd89ab179a2712001c0010006022400380090596097e16080868013001c0018091072d001e12f80090006022c00385830586256409c8a5b05f50b0e2c285830012177412fc0090006024c003858304be29745158c4d141e0a9e61d88d284bf000c045800704be000400480890b06235c04382d911b2061e28088d2800f000c0498089001200042c185870b0a04ec0038a490696021c15f8a0f04ba1fc41cf8c67067a1b2c08780af14a6048c4bb400386de000c16581870005004e1c3883a8007000c03d803b0b06004c6348a7d050e2e2421889a10c6602b443a85e50c9a16f4614804080270f04009425d8642141a009c00306de00242c1858700263204024825507da09745c483a30b5e0f440838a7484bb160c64a42558b06161c09c8aa917120e8c4f88107870e141a024cc0314b9004e001836f000200345188bd307d60c9c51c4007801a28aa001c36f00060b2c0c38003800e0dbc004804d0076160c0838003189a16dc03f85d50c9e17c43078631009209542f5813907a229d427283c7078a004400983d3028a09740af827304ee2564037c09b00dd09560248107009a00ec003836f000631342db807f0bb2191c31c85d70c96179c518800904aa12041cd40498692000e0838009009a00ec2c182a7069a01fc2ea864f0c62000c1e0813907a229d41e383a714e5000e083804d00760a9c1a6807f0ba619342de84e3020e013401d82a7069a01fc2ec86470c72175c32585e70012000c23f80488007041c026803b054e0d34003836f0012160c2c385890586154400188d70a0214b446c4003800e013401d807f0ba619342de800285870a9c003836f001200042c185870586021c04f83a310d6274a2a8c07f0ba6193430b85850a1207ac190826f04e60b322a7c09b00d1140e1378273119d0a9e083836f009a00ec1538c8700fe174c32685bd0782138e2a88a72878300242f542a786de0004153800d14610a9e083800706de0a7c2a78502820f064c0c4828709c5001e1b780070596061c003c36f0012013401d8a4903260f0452e82ad00fe17542eb85d90c9e192c32385f10c1e18c42f38639000e041c62682a71455041e52481930012283c083848114ad0f061b780090002160c2c2800d18b6214203cc34b06461fc2003c58300f1000e5f48045009a00ec03f85d50c9e18c42f88009003e001c0018021078205142d5896307a6057c13980708b57013401d800906422f2a083c431020d153e000800c8a07013401d807f0bae192c30285d50c9e17c42e9864d0c2e16f40048a0b1462011400180050a1e052411a851906ce0b4a1fbc58311b10dbe1fb836e84ab00ec12a439b8b06161451c8aa907a20d2c1cd8a9689c7064c0ca8a7c86df00042c284c906dd0e5e00082b30b0a0dfc1c9839713b1133e346807e899b0a8c5e8436f899a028400480010b0604ec09c83d114ea021c157836f1461133600480010b06064c26784e309160e2424683d10862234419084cd10b613fe1918810899b160c2668aa3171217943c589f10c9a13fa271c583027632043fc8aa8899f064c02680010076133c1c4834d00fe175c32585e708fe133c0c9804d007600040048389069a01fc2e9864d0bee160c245848d00162e24218898f0c660c840e244cf8326) (q (ReplayFast.packedGroup 6 0x17f21b9c64f06e50efe327862a876b193c2ff439b8c9215aa1cbc63f095500562da801486e716b400a436f8b520052020c091007601021b6c03f09990d86056803d181504f60c4813c86bf11c4213435d8ada15f21a6c55b0b010d2e2ad8b9a8633158418c43478b0a0d7a193c58308b90c962c1845e8643160c230431d8b06116a18dc55d09790c5e2ae84c4862b157426042fb8aba130a165c55f08590b0e2af8428854f157c212428b8abe10aa143c561062d09b62b0831a84bb158418a425b8ab615fa12ac58506c1094e2c2835c847704a463041fd8ac207f211cc001127d08de000891c83e3000448b41b1824a07020c3c19f0256043a020cc57008105260cf812717c904f602680a702c2050a084c3e7093501fe27d829080130a7c04a83870599001e32685ee800b001c00280011272014409b8253179a00042c38935125a245c03f829f007a065c1d1850d123a04241c3834704e600245e5407f80a206745fe817102be2f645e680010b0624b448b8a27121e244c14f803d032e00a409e80570b96193c2ea807f07d62e2449f413d800209cc13b8347125104260288bcd000224b42868917123a00f40cb83870212244c0528113027a06a449f83eb17f104f60008bcd122e00f450d8bfc82130004494892d0b1230d4487829304ee1da2083c0a502260402003c001020e001a04cc1a9076d001e00280070b0616140ce815d0036042409b809904a504262c28c4e820b00044984099800224e449484e502762512003c001126a001c002400b807a00fc4ca4007826e094c5e680010b06249449c891d122e00fc1548051031a0c8c09d894507da1394494834718b206c41398921121e0234015809907762042002c0011232000449a8007069604240828005189a000409e800b048224c2005c001125a160c2c4858512420a44005413d80022e62003c005189a001a084c109000904e60cf808682130004083c243126104160828587020e0e8c0028c4d0b0a042452789e314660e1c3b241098b0e041c1d18005189a00042c18585125224b448e834b027a0e1c15f883d1076144c1dd83f31071041e0008935000224e409d8005000225140008c4d06e624a2002c0050093000448c4009877a041a002c1050b0600145c480088027113429d4009802600242c38589009228745278a9d0a5a052454d40498b0e0024009858902120124511852d0271012608480490b0e16242968139154e052628d84cb120504e62c1844b07ee061c46b404994ae112c52e8a0f0b060a9a005c2750ec1001600089390012004c0008139000a012448e828b00022494084809507da00040058431122d042600089448093161c00483a30002160c48e8b8d10d500162c383a30516064c50789d5009200fc0028a57029207c4218899b18ce02b408441f18b0a07ac0f6826f051227da0e1c03f046d05264a9808d001610c44cd41398b0e00241d18013027204f60008585128a24a448e84e50696134209cc23b18b62e42009c01300f30aec28b401380ee02240048013000e056c2c18b8900120a2c000892500f22e340f88139025609741a58193009a000429f854d0b12043c00d8017014605242fa86470c26096c139827512420ccc2bd40138012160c2c385850746004c5058a0f13a20d2c1c3883d10760eec225883914460fc424540138b0e00241d18583007e004c245813d069608e400085830b0a24741c3883d038620ea11cc00902b504f62c1848b091a161c1d1828b0b0a28ac4e98387012a097409e883d03870eec1f88838827b064c026813d038617f432385d900fe0ef43b3415b800224b2009c58700120e8c00085830b0a24a4496891d171a0d2c00941398b0e0e7c12e40098002246408280090113000449c400982760d34004858b0272056c0d1808918b206c40c0804d0002160c4928917128a2474490890f007e0c8c1f6802b02c6023438f8c4307761c62044c139027602220adc1390002160c4928917171a13fa09cc009033e06b4000858b171a24fc48e85eb125206c40c083b5121d0416000893481130004044892880130efc0044099987e016a004c00100120e243ce8007126a16141a58089143a269419187f681130d2c0008585124a245c224894480f300042c18585124a245c49a8b8d00f10026003813b00121e7200fc2d9010d002600085830b0a24d449c89450696139442784311719001e0008928800b112c12e40038c8e178a000c003185a161400083830007160c0028c4b000600141298007142e313451884e5069204e2003c003000a12fc003819903160a1c53e40078012001400184bf137e160c2c2800102ba02c44bf81150112225c2de864d0bca028c01d8102800b160c1e8800304a6056c0028c4d072e2f3417d815b000a31341cb85830b0a00040ae80b1001202245e6800304a608ec285803b0b0e001c5f489a5130228cc0118115009e21f403f8c81152e2e241d185af070e04bc36b400782b6001462683970b061614000815d016200240448bcd0006094c11d850b0076161c028826d000e01fc1f583ed077a2624554811517120e8c4f8812f070e1b42003c00304a63134136803b0ba619342de800709ca02644b940078ba619342de803b01322622002c15b0012000c2c1834d003e2f340028197031a001c5c4898e800b00240ad834d003e) (ReplayFast.packedGroup 6 0x166c223499180aa0f624a3c94704d5263e01b806a93170bc44c14989886e24d2323c0c90c8d260e104830893030324210c939084125fe1c0825292ef02f412c459d8ab616742cc4973826e06cc0c0497196f220c24b7c2e1052d071e0e3808692db052c0c0496981920962229c45309dd251e157894692cf069405b815692c71cdc21b8b790e4112de25184d7096d257612682850495256e06480c70d5117be2ad85ee92b3140445d49538192193a4a8c0c9083d253e0ce8086929b0824187494b81920c3a4a4c223062d251e15d852c928b02c407d493f833a079249ec41f127314e4185493596f21e82294c4d90c5906c604881b0884f065c294405b814e109a015c02b00b5184604d86108c5f0acc317445f815a117a230c11f08c1116e04a845a91ab06a446a48978352225a23dc02908f5181626b86048ba3119c2e844e38346138a1f2c09707c9041e01e8106926301342c18051185d05662c1858502b20f440d380048cfb0bf412940b9835202e20bec03502f9199615b8b7e88a714d422945eb894e13ba2dbc66b0b7216dc27b867e8b6f1a742f585b709f619f22dbc5b70cc919f62db867c925b13742bb4929823e008c2bd492585fa0d1a490c2750011247601c80fa92332d745b184e51689245e1d584ba92270eac1ee444d8042113207ec1a901f9243e1b1838283ff07fc5d448d588ae122a468c0b717b9233e178853a919711cc0c2446f88de0a2a44ec0bd0c95225e22b81569107062c43ec0a5020521e61648390863f065c18f447b82ce023402c442780520594067405b84f6016a0dfc1bf084e11ea43ac25716e10a8e107830e83eb0a8c46a41f383ea07cc29d431f85520c7a435c0211829218627f824c90bf101420e485b89e20c6a428c0270086213e1d78843877e16fa420c61d059d0aae562811b156907b60f682ab038520fe07c80f3107b11c4153483b812e05cc034483988ae0f223fcc1b307191b0e36184d90d8105be02a816e8fef16142cc47f38b4a1662298c531083d1fc60d082b88f47165c0c0817f006a01b23cec501094e13a23c5c4fb00ce0a4a3b4cb291666139459d4767817a0c323b2c21f04d91d862b484a70a751d7e05e841e8e6b128c29d471f83b60e9238cc3ab08391c1e063830a8da3032418546cb817a191a346c2f101860c2a327c2f1061519362cb82928c9711a41654649894a12e2323c4370ba9183621c860c8c870eec2774641880a10e4063841e8c7f0d045ca463d8ac216620a0c0210086314c0a0463b886e2de231cc257069d080e10182050ab118de2ac820506c518d605084008c6700fc0f6836e885b01441f5842c8c630cd4072c0e504d905560d3835902a918be04e85f284d30abc14281f904d118b62b285728987089426144bb894a12ea306c405083d14ce164838a888715b43064331888610942e34329865214cc198462b84ea3142313c03901f1189604181e68c4713941e1461f880a2e0a260c03109810ae615c80868c332e842e180428c2f106c21f46138836010c61080ce8c230f9c03684f508010dce1b985be8be70684043445f8322117c2f981428c1f07bc13c8c508c1b1674175437f834e0d641bf43dd80aa0f72304c4eb06ca0944129460788e6019c0c24605894612e2301c339050d0d2e19f834a8c03038414345ff843e09722fec0e9066a0a1a2fcc469054d03f6058815481ef03f400b80f68bef0a9c2a9831a8beb0ae41c0440d881a0a9a2f8c09b080117be2cd85988bd7012c027820f050114de29b84ba8bd3026c03645e785e20c222f2c465081a0a2a116c22d0631178e2d182e70a59178620582c28b4316842cc45dd82162e722edc5a503b20e822ecc04d00a216ba2ebc5a305ce0e921bfc2b906fd175620f85310ae9174e256801c8ba30544208832684ff0b2413f45cd819205b22e5c22704b9170615d81f904d516e6028804b07b116de028804f0b6116d6026804b0b6706e40b545b1894a13ba2d7c40508a516b65d6808689c7027c27145ab834616a604f80868b03009c2bfc093008915f6236818488ab069405b81548173115405c457b870e06340204101832e0c8c080456b8822118c241831c8aa302c40ce817102a9151623885988a7f0acc17643e587ca05ec0354529864602941b68bc50201149e20582a68a2b125c0f3450b8086142662980588a0f00e40578313025203ca281c52705d913fe29585290b31139e04580210085138e24b81e489a30de404343b7856606bc1db425f835e097a267c40b176906ae0d5825e899b2db41f78b6a898b16f460c847c851b0a342cc417d813605f41f2806a86a30be41a844c3842e0072260c41b019d12fe1608514897b040c63281448007000c00a44ab8ac2156c1a1448180d604240f2447f8936079a23ec191015a040a230c18902c2008c020445f9856040a22ec09f03c1116e14f8c72889b012c62a44498b0a2272083c18b020d05060258140808b00ec02240478076011a021c03b0085050e0268142846b00fc11a405b8096016a0a2c04d0289015e0258056878701441e14103807a040a080c03d02010166025805884c3013c13044478ab62e7a1cdc64d07350e5e3268396885b193443c436f8c9a0dba215c64d0c5d10a63138642884f189c31e44258c4e18da1fbc6270c590f1e31d8640878b191c31a43c18c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x27642e5433b8f660eec4cb89d90f8506f603184a90ef606563e6820f0bce204206fc0030b0a11cc27980df11f6037c001847307a6018c254819510ee2334071834511ee1e143ef88b3059206f422881370efa20920dec40505921a7434d847908ee27342828391037a123c62f841f180e2f2409e847b0b5e139413f419581be000c43b806d8f0a01b437c40df8b0a11cc2798063032a23643c980df0fda083c2f3883481bf0bf419d835f0e16037c4624601818e0c3a254c56d0672096a0cac56d095206522fac56d0951172e3e183db841e179c4064195832a018c2e583db0bea1acc3ab84cf0c821dda2fac3db032a01b435c84ef841e179c36443db80c611cc0ca85cb05fa0d7c27783db0d660d7c3bb843903760ce41438171162913be17e8879036606ec371840509de114409b8363030209442eac05304fd13be24784ee8b971dec03686e4832b15b40ca84a98682096a0cac06310da1b5c0ca87a9099e190443441958dae0bf41af886901bf12a4306406382a2119c0ca846702a2156c2b685d1082212242e589f100c626d406f86250301172e2c286371131037e06f8063030514d625284ea89df107c254c0bd0c05122e107830888bf031c32743db85fa112419c81fc875f122c21a420d806a03e2001c00302a20ebc001815108ce065620883da80db0b240ca400380da15bc00182fd041a27cc11841f3866e1802036c06d11b607cc22f87cc80db01b4254800305fa2eda263c3350c0112a61a5806d898e27642548003110a1e544638a21026e249403683650a66242a254c1f313b212a422f87c2895307cc22f8a23088e04dc2c789a888bf0bf419c85ca8463089c18a420d81d608c418c41f3860e07cc1a5820d08ce05442e889d3075e124c2ab83db87960c82106c3db041a276426384ef0a6a1014254890311361e2443d882b143a0b2409b8a0308bd12a62ea82f1095117563b084a9906a12a43ff453591b2234c3bd886d0a022732263c4f714110836106899513b22304440878f120e240446b8831059215a420285230a42131c46744ef9116228445d88c509530eec3ce449386c617d41a344918a020b2428f445f85e2179c1c8830b041206cc05e82fb0b2e05fa1edc99504190ebe27b89a8841b07cc3f7820d13b2000c0a881f308ce174423a87c3075e0f6a203c58f07490f6e3e18437092108363eb81f39416000c2e8847503e623bc0a88467113e124c0d981810822014c4d0832083e7000c2e8847503e6054423389d9041a10dc24883af83661b2c0bf420d892620340d989c483e7000c0a88a03103a0bc44c140cb81061002001c00301961f2c3e289d90f6a10dc3cb40cb80061fbc505800313b2032c4c487c2819727643db84050fa21eac1dd89f9026e08340f987ce80db13c44d440038006236c0368909080a272c41b8761120901b64ec88c68007000c464806d086e2de4408406d93b2228202dc43b0ba9000e505800300b610dc2028b7910be107c05e80c101960ebc1ed8137140601b4177898287b710dc2028b7d12e10ebe21b84b10eb20ebc09b8a0313a22dd21d7c66f0ce210dc2d783a7075e18a41b7820b16e908362b38565102907ce25385eb0a7609444d8405b91d622342028b7d009a057c1a289dd0876117c34b881d05e2159c1978309061607cc017805a828713c418b400387b6050c4ec815f068a23041dd87770d161a2440682f10ace2de4185843d06120834105805b080e000c1ec4409867a04d21edc9d9111506560dd8390828727640af84b1068a1a0c340876d114e221c1dd880105e2159c1858309041a082c02d8535080e1024277836f04f218a41d883da80b72e0c29d8b7d032a12a4053814280070c2c184820b04f2114c053800300b5050e0a18779002901b6501844911320bec00c859700d9288e2d787b307761fa2036c17f0306025c0364a218b5e227c1dd8908943b10145be4a1b84520c5a50bc4050ec1283e2b385651009282e27b89a909ee0544504ca0913e60c6a504c47309ee018c4f14a07915610f437149f3895a27ca501c555095a2262133c9f104a5081e1038267010d1e5e5bc879693ff159c2b849fb874209141d149f98f8a1eac5be87d093ef06840bf49f593e20d1a4f9c9f1003a053444c49f186060c1400e49eb870e2c624f3c17f0306025c0f349e387a20fa24f0c2af04d51c3e067870f038127765bc881c9307260c18a49a9863626a418b49d988e2149a4eac0bd1299274e04281af05b51df6178830b072202f40d9817e8bdf17bc3be49d184120c524e6c2c90a4127164e2817e91d313dc18d48178f1e1e3610785e7106117be10785e7102d13ce27985ee8e9b1d3443f88e90b661e32403c20f100d272e178883691330d8c44c8346900f201c18649c5817a193a4e1c4ad04320bea2d9c0550b6527063278807817a0a2a3b8c8070ee10ba616282e8937f0eac42f45378a6e0c224dbc7e90f1e24244db88ea937b16145c249bb8aca159c41549b9841e179c41b49b7886e083c5ba49b587020b6a2eac0c70ba91926107864880d3025c03449b3818a1ae24d8c2ef06c514e629c830c935f10dc3e74807841e179c40349ab85ce0e7a4d4c5550891077e04281de934b014c14142e983660e4200fc2e9003d26861d983d8933f083c2f3499b883612ea4cbc3ab0b620f6c13c8916932b) (q (ReplayFast.packedGroup 6 0x158445c80c90fc51f2e3a384d70e9d1f160e3859517fe061237fc55b0ac21bfc06387e28a8b157c2a247bd84ca0d8a038c03500e11ede27c82fa8c9306a432447b58abe160c23285988e1f02940c5870e8f57118c23681568f4f00dc2f447a189ee0c5a3cec3e3006a17a23cbc0b1016a0c9a2d4c2bb0b511e4e01383a707aa213c045804485570aac092811915ed1e3e00d80f280af008402b478d87060af4124477f815a05123bec5bb08b51de60cf81e68c17279c0cf817e88532374456843711e507b626581ed0c1610a426f47718ee221cc36b81b70e511dc63b8873b036a1bba3b8c1bb03721aa22f1c4f10bc500fe01e803f065d1dae2c782908d5f114c33e813f073d0cae04988410089096e2b6825a81ab13cc00e80d5050d065e195832f032e040a2a5c5570a9610d2356c76b0d5e10dc356476d8eea1dfc21c86b08ed710f421d876c8ebf0b8c344c5a3074517c61f185f0802b0e9c019801482c3008c05381610122051434480428ebb066443e450b87aa142a0d8c48f031e06c23acc0b7112d18660cf812b03c1184e011861287330e642cc41078122041c011861886e70dcc022475785f20d9c19546cb89ea168c171852c8d4701ac14b469f8226220a34dc4f9129100ae047802a88f3119c23c440d88ca1032240c09b0901134626880028d2f098c12a441f818a107a289c0850a251a2660385be8d0704340994681830a060405886268bdf17bc4424671821602ea268c58509a119be13a838a839f2d0c5a6827715a1038607081cf030919260d7834688f3053c23c463785fa0a1a087c1a5016e043a314c1a702b918963128adb1562046456c46258c1a2adc08f8ae88c1b044c08a8abc8b97172c3aa46038d3e00122d0c5a10f2917be4318367106d175617986388ba32d3459082751685172e3d382570fcd1686484825710c5156617d8555095a0c64291c0d9003913ce17f8301003913964dd85748917122c4f344d188da1682263c84d11fe1f0a25dc3670d9d12a65618ae1023e2c3a059c0b3016a15620e3c1cf038d122e0d1817e88f31054193445386ee1342228c46d0fe50cfe19f834c889f0f842cc44238ace20d21fcc4d909ba1f821c0c08301020e02159c2b307010f6e261825c877b0fec001420787e2000a06fc14b13a5018e1fc80868007037c001806311c107ce25384ea80c7018c06f8003040e11c420580e3077a1f7c0f989c1087a1b021dec281040d0d7e238828a840f018c06f800303e610dc4594205887a1b6a0f9cb791049018e00180df00c623f206fc20503e60bf406f85ef0fa1037e0f98557107a0d7c103820501be08143c040df8846037a1afc20503e60bf43eb4207840e2774102c1f30aae20f410281f305fa081c1af84370ee21ef21afc20512e2081a102c1f305de155c102844f06be0ef4228435f889e08141af843707b61dda1afc44f040a07cc177848b06bd113e0f98557107a113a228c0e306be10f4359444f83e60bf4102844f086e1f0a227c4510f850e3e0e8838e840b081410381f305de155c0318795077b11c4403420583e60bf403187ee83e707cc10283bc8847083c25443bd8f02267c40e41f3840a07cc14087d683e7108c1de820511561f5c21d81f30ddd108e1de820513b90ef610280630faa0a04103420593b2081219dc5a313550a06077847105950816103833b05020814211843706be0ef432489ff0f410ef61af84dd089e083c4cf89170779113e3e687ed137e0fcc3d9435f96f21d72140c33b0502081c102843706be1014199875f050d0d7e26386e5170e2042102c20505010cee14082070eee172c26386e3101a10f42b3857109ba2314449833308920a1c0b885d68503081c031835f050210dc19d89b708a6113c4df87b307e624b43f644538ef613943e64451926a2de4272875c86770a0421b8971086e15dc26e833b16f20ef63ff83f310690a063bb85cb101a2e1c0f986e2840f018c001828111f908160a88363089222640ff815106c608141a3837908ce10441908207175a0f2a1c7c33d0bad0a06031879500c60a044dc87ee8503018c14088ee86bf054424989d30ba10a06291828106be018c46d82fd0c1a0ccc143435f85fa1752140c0630f2a018c2918837121213cc30189250cfa04dc12882fd02be1a8c352888511b60d7c22983bd08a211e41c7836b0c1a0c64104828104fa12ec047802d1881183605e80e10c1a1c32301c4f306ca0e3e44288db06be227c1c783f3121513ce17e815108ce24941b1849306ca09444e98325076616c427945d582a21124449452380c6231a282c1ff0491139610782a313362dd2227c43716ea217c25a8576871f0b241c78473059210140d9844f0a0a148a227c1b3080a123c228844f139a04dc27285d50301141620f841d017a12d44d288ca86770eac19d44f390fe0e340dd81f30e0912a625d81bd88360c3a031c1bd00c6000c47041bd80c61e042548063037a20742f387d6837b083c3eb40df933e2002031c34b00c501b609b817e80c7000c03180df037a21dc466889511ee01b44ca88fa80db0eec3c2856d00da0b241ec80e300a622cc1758391143a16444b94423902e1fa21afc3bb132d0cee2118917017a082418c41bd81be12a40de833b0ed61e3c1dd83d7075627643bb433b86761e343f4433b8676083c2f387ff122e) (ReplayFast.packedGroup 6 0x19c14a41f585f20d9c2b3875716f20cb421d81f48c7f18fc0bb80f301ee02d45da452381d6148a322c5a50c8919be1b3866f16e11ba603386e89093155c14345fd886e1f5a19ac5fd0aae0cd4424893501a9212617f85fc8bef0bac2c785910bed211e30a82909083039c1614415882a02ea392c0931082160220fc41f0e492116482890b09ae23f23e0c9030a5223ea39dc8c7087223ba398c37b13e2124a27cc0230122047c02140e188ce0382117c4f9045d1cbe39d84370e61088e11181428e53046c556422f845e0c6a38bc717108a1cc406187c2845f174c11783168dc30854110801c883f107c39446b78d6e1cbc06280c30f811ade37086a701921ada1a8c43b06a11c8e42a84db10a51c1e42484db108d107e1b3872286a3030c49c841e869f0bcc38341f586a20d3c23e8bc503e9039e06b80e700391ff60c487fc82c306240b04883804e23223eac2a9110514560d185148fa316943ea47b589f625223aec5a30f690ad605082b48e6b1f4439a4117822e1d7231fc1770c7d22960b888a492e7102c2fc460d822e183204ec083013a217e42f824c83f700e40fd47fd811a1ff243dcc2b174a21ec080405784ee015a4b8c1a516f525be0d382b892b7000c27d89bc91e723cc365493581ce0b0a036c0bd00d91f5623687d4925b0d041a647f789f61fda480c8dd16de094a280c9051216140448447ff8ffe2b0a435c04b0076022c435428380aa0a0a479c33b0bae140e04f850291bb0af411e468983ae1a22311c18b0381058608f816087db0fb431148d78032006c07a41df8106077a469c3130c4d233e2d287f69197111c1a14843896a011c42183b0919306c44e4887e8c27029c30948b9830200d40bf48b1807200dc0c148a780f22fc412947b589ea1ed20abc0b102ad2296058819d02ad18fe04b806b806a01aa2cdc59b0c7d228e27a822112dd223618d8a1b0ba5213e18a855506311ba627d82968dbb1b7406280c70e251b7639680c30f7d17ce37486dc8603163c1cf42ab8556213a116c30101b208b22a4c2c30aa6216a25ec5470a922e9a056c0ad097908ae11580f10631153e2c8858f0a9e0fa2281c2c10be5025604a888c856b0ad42814623874e188a44dc2fd0631225e026816c859f0a6c167488d854230f2100c2010479221e0c7842c91070c8c11a4881888a0f4243fc091024a010a1e1c3a70785144615f851090fb013c1528c3c90f7003c11a42cf84ea0b3a22bc45707a121e621d843d11450bde27a82e105ed21ce1c38b0c90db216442e85290bdd217643d885d06ce20aa42cc82510ee0d9c42c44bb8d9212ec36b485f990a093a427cb1515760474573484d90d221cc21b88848f031e543c084370eed1f9e3f3870c8f730474091812515ad1db64bc87b914cd1ab6356876c908b1c5c37141418116050207dc03501f520f60a3891090630f8c1e5415382a62492417c363034e094a38bc95b13661c5a414c80d109a0d9c434481788e60602403c3670c711ffe587811915e91ff60b181c085ef087c14840bf85ee02fc185462d89b21bf2102c3f90fb2136c3ed41478c5a051c10247e78df214a4380462d828e156c2af88bb0c5a231a3eac1d9093d1ee60a38a6a8dff08f412344cb937615ca102c41b1519051e2ae855b0ac2051c10287b90e6a132c37f47358aba156c2af87348f7308141fd87e70f72156c2b08439018e1f523f3c55b0e191ee62ad855f118d110629e85410346067c21a42058aba081421d87b907f6110437887e189b61bd23dcc43b086e1ba426c86e6840b15742af87d107f61b7426c820511451b76452843d0db9132e26587dd09ae1faa374c43708761ba2397c72f018e1c52220c7d109ba136422046eb886e10ec37547359162230c26b88b8899715742ad86ff018e1c2426b86f6888310ec37e4147828e156c22089050996157439a88f50e9f137448147358b1a157c2c9856107f60b6429682bf0492082439a85e70f751cd621b85e70f9d132e2ae855b0abe2014414881f086e137440a83fb104d11060a3858d0ab6157c2c9874f0f72135c220883310160b641f9852d0ffa0afc12484cb105d11060a387b909ae16342ad855f0b26158422087c10fd60b641f9852d0f620afc12487e70997082448b44418ad2051c3dc84d709461ffc220892309961f844a144418222008c02385c3078a110420c87348fff16342ad855f0b260afc158852d1186106446747f383a2102239ac2f10ad21cd43dc47e1856a262c12447b98aba156c47e474f8aba136426d874f086e1ee41fd88fa8f731574470474f8aba150c2c6855f0b2615843e887b905b214b415d82c1057e094c12488450e6f082447f4147817a051c3a7855d010e0ff41ff87d1086e1f8446f84d90e6d1f862ae855b0abe136c26e84288fa315742af87d109b6137445647d18aba157c3e2c8af09b222da3a7c53d0a82043421a81a3025d1cde29e85410fc210d4086808716f60ffc47141c78e6e10dc3964147817a15742ad855f0ac2051c45887dd01921d040e3812f021a1f120a3c53d0a821fcc21a810d028e2ec43e841478a7a150421a810d017a16542ad814709ae021c04f809b07fe06143a741478a7a150421a810d017a16542ad8747010e071c0a347f3817a1f8621885ab025d1f462ad855f0ac21f4426b88c301921faa3e8c55b0abe))) (q (ReplayFast.packedGroup 6 0x136c41540158026016c0e381d7002a1d4c3d7871300aa0f641d9856b09590056246842316f20bc432785e7007e1b7400a872d0e561d2c20d83d707660eec2b58732802b254c05f87730d0a222421f820b07ba01541e2801507b1075e3ad87210ff620b402a83d907960eec2b5880e838f075c0e387bf0c761f4a0e3cb79038e254c46241d78f3e206411088088197032c26e87df03ca032c26e81d710490796065839107e2079210ac1db0811079626e84db0ade0a4c2148b788197004c3f68013019620d40ebc64f02d702f42f040cb8026016c06583f10445032e0b581d70ea61ebc3ed80cb0f7d075e17885e703ca083c25a871113021dca0b5c8210eb6075c39089130ff5032e489871280b71a6c06589730196016c26e84db042a05ac37888ad0fb20d4439e405b819625cc02d41e5915e1b4439f405b8026032c10a816b03ca08a426c805a845322bc3f4843b0de907961fc87da82d70b7431e40cb8d36004c0f284cf019608a410a82dd10be0cf40b542298452137426d88728453004c3f484d912a1088e009822309b208a41fc44c78026144a149c81310061e64323871a84e31f4c21b87be8443191c3904215842a0fc426787b503c9085634d854512e61514206856f0026032c2a288910a920f6429385e100a6165c31a8401098e0a4c040838104420854138815713e9152600985490e9e1b9a2a2c69b072326ec2b78013112215d41e585490a8a0e442b588ea8a8b22ec20d83ab0fb2193c40f4391802615bc448839107ae15142a4c4d909b623ea2a2c0130f5a22ec37380c909ba1d121c8c0130ade22441eb87ad0616108417881d68447252446f41fb95ea047456141d79012137440140138026104c00983fb044613d41f983ff03f61d7436585a3079a075c2a28bf1000907ee00982e1044613d40fd8391098e08545bb835f01b61b820fdc01309ea0b841f981fb07fe01e44784517853a0caa0fdc01307e60ffc170822309ea15bc4aa84c703f623c41108b7716de145c1a1824c8a2f039c14544d189b22172263c24916de0a421c8c0611145088e00982230721104e17082f716de087c12441e591d60792201c8470491075e46481d683f7006410a86a283af075c36541e58aea159c2b28a0f08261c74323879a80270fec00981e503f6157427884d11376223400b84030aea265c2638209028507ee278847110b607ec2a989830ba5100e113855885031afc21d880083cb17f4009839108e20a040f284d911ee26243ef41e583ca1e221c8c4e507f623aa009c3fb0025079647a899f0fc901be45d843b0e01004e0f284cf002613c444783911716078c3b8856f028608241a18b1100de152420683d1159602f458983d5061e1eca1c8c1e5002613c44478516802707941ff85b309ca004c098816b8bc6239421e8700802717f42d981e5099e26ec20184d9112a23dc3c2887711c21d0c3ef84a7131206e41788465072205ac2f388cd04ea004c2f544038bfa079447a84030fc917f641284d9105516ce4c584e50b66178e26c88e1087a1be22d9c98b03ca13942d985e311e904c619b81308bc717f42f1843d08061f3a2f1c98b08061ad22d9c6c3087a104e40a84d9102507962b781e50bc613941f9872f132e1e0442688eb09e222344e1830510f2266c3e1888b11561a3432785b308261b8c05e81370ce1266e21b89530fad21e6182887891d723ac26c88b3086e2382475c8bb086e239243cc227113202c444d47bb935e1eea2bcc815086e20120f2c56f0bc6139439789970f0221340f2857911d621d442b45e389ca262c2f984d90db6145e1ff85e303af2fc428b808503ad1b6e43c86da93170cf418045fd86660c06173824f049a321415f82bd0601075e2d181e103ad03ae0758225042e262a263c4c70bce17f24cbc81d086e2032075c25d04da03ac279498b8a4612ce279828683cb0d9c414843710ad04c607481350262067c0f2431985fe0c62201c2f10ace0c2c05e8309096614ec20182c293130bc43b08403138123c6478829092a32de4413480785e2201a439cb79103d08a645b822911c5025e04b82928a27108c2ba43838a260e0a29cc0c90a7225423f4cb7910411f1e5a3887316811eb63f484ad09b61eb41dd87c6927317cc26d854c9153089c18d4219862a0864153484f84120c523e4c5e113aa0c52375c5f9062a08662078218829f034c0a7405b916e016c37e46df8e1610ec462454d8dd622a421e86de895b1ebc3f483bb0f9108a63238744843308a410c801c862f0e841db849e862b0c5418b855312710c6e18a884f095a10520fdc017062e157418d85530a9a151c0fd498381b60d7a1d7c52708ca10d40d783ae91e3263c14941d783ae0e8a447c31b0aa612b442046e7911e23c236dc6e7086e1b6a180c5a3060214b244ac7430f0a015444a441581e210524aac5970b2214b20fdc1fb0515105606e801c829f053c20a49498e7e22bc32387da9273165c15341dd83ba2eca449c2fd11260ccc1128935889218dc387c0b101e918f619e863c8227044c38748f383422ee40f0481780ce205a38fc5a512a918f62d2871e84df11ac31e4203840609ba464c33d11e50b7e16a82de90ab020c5c94853821e182a3abc1a713ed0c6646b83188c7b13ec31e42e98bce193c10480bd0dd20ba43034355826e09441aa429589f6) (q (ReplayFast.packedGroup 6 0xd8c04182d500fe0a3c0ba806a8343065c485819706f224244828795092222120a7c8d70492278412983810a7d03c60a786a681d7065c3ca81971212218c4428875106d0206075808081a722fc0fa884a813b23144ac88c081030204069809c818b065c47e40b3832e2412040c0f101020bf40fe86370bfe0894062408181660d3404080dd832e1c32040c0b3069a020410f87650bfe01bc1bd81970bde06845f280850402092a040c0b307f60204113806f06f621b40cb850f01b906860fd8b528103020412e855504621f9a040c0f1063209b403780810556077c5c786fe8167096c0d08225043e03c405982fd1269031638784488167068410f806f01660684037837b044e03c40f180c50ffe07a418884a8836f06dc0da887082df135c38440c58bde20a421d841f0bde05bc41480c503c906860788319049e092c158823c82df216426885ee81e303c410b821d062209c20a7c6ed03721b52078c25d04da03c427940ef832e17ba06ec50116a9020603781e917ca0c44040824e8167065c36686c705f2065c25d86b10d9a18e43824081810a0204176406f80de075c04e406f81660fec199806f04da0a1c11284f280df088c113821f066602cc0ee856100de191423682d701ba0dcc1c188ce81bb041406e406f844602cc037821f112602cc111821700de0ccc07785a5073e089407a80b10622087c5d583a50342243c15e824c81df088c11280b300de03d410f8333062207a4113820905ae09a40b780ef029d05be2d28281092e27ea0a7c14f039a2dea0a7c34d058a16941d082ab062e12fc23583c903da246400988910e120a0c37b40ef88c61e5a037c46900de0a9a06ec5db0c8a076423684510992069c0c083e70f4502ce1998223044a12cc19980b30676175c0d08223042e148c22e40b3816603bc199834b01ba08640a740dd816603bc111822702de139205fc0dd0f2902ce111821f016602fc44942198e761c320b7c6db0a5217ca06ec751043205bc44f40bf8446085c05f40b38446089410b82ff044e0ccc2b082210b0e167c05f80f5095e02cc2b183790ae6140428e890a817f0ccc06e80be86e7052c1b94383847e13f217fc2230666096c1138217044a0a4c16282ff06f3004c42242ff85fe2d7a141c4d709ba1d1c141878686e70de4492435189ae0cd626e890484470ccc127833305ae088a17fc2ff0a3e132c28042ff91da153446284390e11088e12e824b05fe08f20f8c5850e3e056c1118bd4809306240c58049179a07c2181c3a50a060e7a149c4f3043909c642482c2845f2cd408e8aee82332c6c563811915f908b61ef83ca8453024c169861d008507b638181ed0df50786041808503c1088e1608382838b02440e24221874a23cc1cf41dd8b4a077210ec415050d086638688ef036e1d420fac2570ee907a612e8287007207a20f6c6050de5053e280814e83cb14c42b84157860609941b1882f02ad065e00984ca81db03b406d85d2829f143c5b04135845a08ba074c08b01d102ee2ab80ba80af022c02b4131813e1452097c03b06e5042e012884281d300b428540e58246184a06ac82f12fd034e11280e4817f1054261826c81770bfc20a846e813b0cdc27980d480df0ccc2ab840f07b5016e0098572805f1f4424383fd16f6114c16b871e802700bc26d882b005e004c26d84dd11e9005621b843b0ddd004e03780150432027401784db00b601bc00a8b790f760bc42f3864f041202f43f980bb10ce1a6c45a84db0026000c3b788070e0d02ee017801309b6016c03780150ace10dc20c886f0a7607d425087230f6e000a04ec01300b624e45bc406f8026016c2b38221115224e42ba405b80b600bc26d806f002a074c23687e50c9e02f4097810b111a163c218849e80df1bac037405b80b60884037cb79005e136c037405b8c960c6c06e821c805f004c017803f0526004c01781e50442005407180bf044615d2017c09d03ca038c009829300b6079404e802f09ee11cc474888d0aa61554069810b025e053c05d817313c500be00982930452079404e80e316f209c417884b102be159c088864f0bce00bc07488bd0d0a222445b84a70ec202ac06785df1832065c31981ed077213a2074c4370832239c3b088e2813b005414981e5066e0d4407483350262027409a435186a2004c149805b80b618ec3e240d581aa006c1ed435183ca088400a4293802620d40f28293002a038c00983f1079615ac46287ed120e240c46c82f1142d0a4e11480130f8108a60f28221844e088419b825c83cb07944ec8228843311c410c42298026231400982290e150a060d784c88447159441342218aaa08c20f2c221002a004c454842304460792114c43b098d079600981e50ae9088e0098221002a22a436f8b788443088c4b9801300b600fc5c382208447004c26388c50876088631686f483cb202421d86c483af089431841c78a220932065c281086e10f435e40bf903210dc404405b91be1364471403f904213644134015802a133c06580150f42082400983f1007e136c3f285e70e3a20142bc8538807f08243f6803f12c61cb201fc5e71032202421b8538802b032c00a805b09b600fc05f87e480b7004c0658015081a016c3e487530f5e1c4c2568990817f0bc44278308802b005426d87e5002a136c05f874912a622ea05fc015007f) (ReplayFast.packedGroup 6 0xb456f8165044e064c59787f10c5e03a2035c69f15dd00f659a802d15be2b0404880e5166100b6040802d12e600f457780af16622cd456080ad01722c2a016cac1044e00b404083f100d62b34045803b0b860f042de803d15de1234091814916161ff4580896712e20a642188b370176221c22c8b32817700f45778081015e06943d5802d12ce0fc41e5831c807b2cc4091803d01622c045608027098a09aa01ec0ff007a2c0407d8ac116162cc459a802d010212340918227015a04cc2e183c10ffa2b3401a8bc100d603d407980bb01a903ee01e8b01166a0204246812308fa17b45d084250b8610fc20b8ac1017300b40408123044e284c2738acd093a2f04035826f01f500f601e80b9166e066407e802d0aa222942068141158202040ed8345088a067409182271422284c24e894f0532058c2408acd09ce022c2de842d1666086c1e54163853202042468123006a00e45668b1f0096139c04585bd037e27bc1f7860f046e2cea07ec0b9166e2cd4598812316162b04013819704b502e607f802d010202e407e85f9028204cc24b8080828303dc07a803903f902b6013887e805b2cc40168acd02ee2c2c0ba8b01031202040af848d02462b0404880ac805b00b459840e99652015c595402d805a022c560402d805a2cd2056c1c104ba17ea016c0ad15de00b45608b010102123409184e70b860f043fe8246805b05c458580ad15de00b40af8081091a048c07483d300b2173c1e081c1031e058a074c171161600b40af8081091a048c11380e900b217242e7842b0782070403d818f031a2cdc597883912de097c5998769078503a61ea8141166502b6016815f024603a42e7805907a60f5459983c9088a05045808191015905060af883902e22cdc5858883158103a60af8081091a048c5d083c108fa188c5808171161502060918b31010203a40af814107a60f8c566802d158205e6273808b0a1105060748141161605e411384011426284443041418102089c200814101d22cc4566815f02460f2459a8ac1088a139c44185bd166e001c41c8b0103121dfc11541418a3202045988a11142600d40be879d0c2209cc2cc84ff0a4a2cac59d82a10e4a2b02074c081044e03a41f1806a81d32b04566812309ce16f460c80e9015e02c411740e98466092c037891c81032cd40748acd046602040a0808101d22b345608b3102be05dc585888302c710c459b4141815e01bc07d40e9967208cc0408ac116622ccc1d3812301d2139c04583d502be16f40a08851085609cc25884b5163e00e45cb821f16162ca40b1827707da2c045958b3b034a0e22040cb3316622ce459a8081006a00e45668ac1163e12d43c9408195de2ccc59882330246089c560802704d209ac2de8c1908fa2c043878945026606744528551127e1abc2d18453080202042a7426b9582048c02342699662009c091815f01d22b340bb817516162c04262887e845f08bc577425d92c2323a12dc48f066221fa123c149161505be0b787e10ded05be26c816e846708c45998b31074e105c091852702fa2b3401683d5075a0fdc2e384e7158108c6267840d079908be23e8b00824708cc5858ac1166a08bc0918230846f0aec59440b581ee03cc05a82a684672b040928b348463052456f422b88622bba113c0a1049908964c389850b31060e1aa81828093012411b422387660f5a10ec265040d01b6036838c843325dc3fc860680db06cc0364217842e1f720d6c0190f1d02660e8833d05ca0b5c1738099076e176c20085ad035a04ca0eac68903aa021a065c21d0196202c21c881a802b005410c422187f6088208dc11b023a2afa110c00306f9087e0fc806f0465087606586c684370f7c22741218c4a1ee410d860d02422aca10dc7b90e522aba00bc01b002e08ca04bc09711e101a601b8068842f1fac26b87e28403227c1d588c683f700e411941f58522185412341ed829a0d8a00ac015140d07a6087843483cb0b7409ac33d026901b612c806d183d077e11d88d102fd0776107827c83af16fc02341cd8946083c25c4185864606120dbc4bd0bed06a620583ae834300d431f4185855221ea0a9c185016218a20a7c40b108104d60e883a481db154c076835e81d706a404340d58456097410d8292810b174c42d40818cfa054c131823e80ff208426d881e80df020419c806f032e01fc06a808504a20bdc2d040bf832e2212042c86316e220da041c1b7010a06ec39c406f80de104c03f406f80fe0ef403782fd114d01be03f806f044e050a037c07f01020cdc19c806f099e0fec04180bd1136085c112824516ee25541454083832e02fa037c06f01020ce40cb82fd00fe020c44d8209089204dc1f983fb113e23f446389170e99020e17e807f01020cdc18988d71202020a042c6d5036e1c9a041c2fd0632020c00f824881070214135882e80ff020419c8197121601bc0418081067201fc34d80ea80ff065c040833901060bf406a807f026a140448289090f2a129c304853280ff020c113831b00de065c0408339121224142538083044e140444d82fd066e0c6448084eb029e094403f40d580de065c04083391109020e0408339032e242c037819701020ce4280808306f617bc28780c50166135c5b3408380de020419c81a100fe09440cb8501121214d447e407f843e226c17e806f01aa)))) (q (q (ReplayFast.packedGroup 6 0x17042824011870a09cc15a40078046063c0b384f90b860f042df8bc908f606c42e283c7076a19842de8c09089a00a40208007019a0344008800f014a02ac054841d0e3227341ea821300760e2c13b82c709da014c19683290ad2070a029cc09046a014a01dc18f00822734604862113de15ec13e803b06ce095c1b6805380a601542ba84e109a90156297856509c2134a029c4df072e15dc1cd853a80770a9413083750ec213a40e1852f065d001e0c78167011a13e42e183c1000e014c01185bf179211ec0d88661077e16f4310844d0052010401d805b0716020c02a8279054a23fc2f3837480ab077413e820b00a9020e1eb888705522d441218b3c80ab015400880c1076101560258055019d016e025808d02ce00a413d82c700b60c2444380c105ea0f5c02ac3a906dd014e025818f02ce023427c85c3078207042df8bc908f60f4c0d886610b7a113401480410076014c0d98055058a09ec13b892905920b1c64b888708ee058402d835307ae0ea404180cd025e0bd4184408384e6028c0608083164617043e3408381060f2c5a440838582020c1e58b068107069c1ac815512de2ec4367815d01c21e9202dc0cf01a202a418440558052059c0c78041089a0e2c1c28273056a063c0b3808d09f2170c1e085bf179211ec1e981b1005201044b081b300aa020c1f5805a81070d9401d887d0f8d01560b384f90b7e2f2423d83d30b860f040d8808d0b7a00ec02a82a9110e016e1e58b4e80ab059c27c85c3078206c4226827303fe2cb2011c04b031e059c27c80290082258401d83ef012a008c4354007831e059c226802900820154163800700470ab41c5400784e613e416385bd000e016c1c582a9054a008c0ff8b3e80b70b1c14c838504e6028415a82ed07160dac1b480bb027a2be458281a5176101560b3808d09f2170c1e085bf179211ec1e981b10b7a00ec44383cb16b5014658e8ae502ce2b52018c0bd0061013e3d8871500aa1d52026c3130a0e00e402680f7035a2ddc5d380b50b22151c21a804f017227ec072404f83c216aa026c31301ee11a40d6803916ee0a9a025c04b00b6012c2b386728097013c06b804d0ca601bc333804b022a030c44b404d80de013c0718115014e0134025834102da02f406a404f80a2013c041806f0cbd020e08a8051009e020c2da86628107013c08a8051009a012c0418651036a042a041c92d014d013e025804f04fe029c04180f301e2166c34940f18b6a0452041c0f3022a020c2da8654810703cc03780f10226020c3eb4113822a06d4026804b0217030c0b440f38886029a071c0f101ae013402586590216199a028c0e3009a0144348807f01e5038e07181128217173433b40e3822a035c33d85b50d320c1c05380f101c616dc085411581e21972089c06f0cd5042e231859c814f042c078865b009a012c0b680bd0bca029a085c0f10cb6035c33c804d00961a3c2da869502da02f42ec864b0d0d029e34385cd014d03c635280d7088603c207ac0c7115503c607880030cea013402780f506a5041e1f185e881eb19ec33a83670ce503c607887b500a2013c34e85b10d4103ce2d7868a81e316e433f40e382b224c206bc34b0d49029e0378668810716d432b407f8bc2035c03f85270b22111c07280f102fa19345b7895c80ff01bc293859701e21784041859100fe05f4053864c80ff020c10485e1017a0c3c2f0840b01ae020c01c883f015e1a6c1a58973099e1ae40168401013e01fa041c5270b22111c06b89d901c625cc08381e3032e020c0728b090d360b840f180e501062c4458b80f3096a03d403788230d1a1f72083c2dd01c7149c2cb85e102fa0a5a06bc52701c6165c07885e101ae10340a786e102ae100a078c973099e0b8431a401d803a27c43de4083810603c203fc119023601fa07ec1c9074503ee4bc897b0b3101fe55c812515d500fe01f84dd00fd03d63e5874081e705bc37e83350de103a614d81ef0c5502560c783ef01290396037834281ab0b2c2c8835c8177045408340b992e606a2053c28500f214b2045c5e70d71020623587f680e70c4c48e406b83f2251a032c2970ed60194132801c808720cc26b8822807b098c1bb8254806311cc0338183052900b6102821680472cc40168adf1582008c09181d7005a2b7c59a841b02462b0401e8b33074e008c59c810b163e00c45858227077e19841d683d307aa2b344c7815f02e602042604031966a00f45998051166201ac1f5818f0062022c560403180e62b040168adf166200c403581230086170c1e28b35091e185a035c02d15be2cdc59a8ac1004621fc2de8c19086201aa045c03b012230440564081814e2c0201ec03d10622b3201ecb35005a2b7c029802901022c2c046816701722cdc01e8b011662106c0458aef0226123446a408b8eb215f446a403d81022c2c0168adf02ce00f2040c3b301162cdc560808108ae2c02040c02d15be059404040b98766022e560808b16662cd456080b9079600b456f80230246089c5088a1307a60f8c1ef83e1159a010c0bc85bd02be059c0b2862118322c2c5808117129e24fc5778299070a0e6422a8b2f068a066c1b840b9891a2cd40168adf1582008c09180430b860f1430b8b30810300b456f80290246139c0bc83d3079220e42228b01005a2b7c0b280a70b7a16fc0038bc9028a) (q (ReplayFast.packedGroup 6 0x16ec53b829f08b60b4c4f283850b5604c415f8111063e287a00dc431000100562138910800314f42a08435001200642c9858d0a5a0fec1ff802b004a14640d5800114aa2a2453d8093053e16042e285bb05a6116c1c289e902561de2000c0090a32009401583ff07f600642c9858d0a5a006c0008a71148e276c04985810256067c30c85c503ce07542dd838505320b4a000c0090a32009401583ff07f600642c9858d0a5a006c07f819b005a009c00a8a5101260a7c19580010041005600483fb005603fc00a8147003d00562ad855f002900b62ad855f150e277c095801480370064048801b14962a1c09281ab0cda29c43be85c48037006400d8a510b0206ac2e2877d14ed006e00c855f0ac2123c09280ad110622ac3eb85c302be03241e0801b005a25d41c381ab12f900b62af8561025203da015c0250012146400c858d0b2600ac521802d13ae0ffc5338a630a5a02b42e281ab0b76116c52f402d801200ac016819f013e0fec0f381270ed900b600c858d0b2600dc296402b8a7a150421a40258a7a150421a80251276006449580090ab6157c2c98561028e2444057820d0c4e243414b891f04f60fec3564025925e04a441e893a803f007c09681291319007e4b5812b12c9006e0c781c48013007c00c8009003624ac01582490aba156c00988f90a3614444a1401b801200642ae855b0ac2006c5288a4b005a1cd4009841b120a193c021401b803e00641248025003e006c004855d0ab615840168735002600cc28d82a111f20cac107803e8067002400f855b0aba1cd42b0802d004a00cc01fc1bd13f900ce004855b0aba1cd42b0802d004a00cc01f8511151d00fe20d82588067007c00d8093008a16f44f780e916de144451f4025803e006c0498009008a17142dd8a01004a00cc28d8511154100ce1678b6f146900ae48f84b5126d009600f802a80132a7c00f801b1282006452c8093008a16fc1da85bd183227bc00485950b1a164c0a38225140a006452c8365049e09245b788dd047628ec0f589ad04ea0a6c628811d08fa307c10840098012143c00f8019128229645028a7f154a2aac0498025053e066c1f78020805700641244009803e006400d8a8d1282296450280930012027c2d5849708020f4c02285bf17920efc015895f0be22a641d383ad003216542c685930ac22a7c20d822502ee068442a812d073d002600c8a591282007c5028093003627b402285c50b76092400c8a5914fe0e1c14f8543124200240288a3b04e6257c15b8665013603ac1a3401b803624dc019891e803f157400f8053007e014c025814716f1014e00f82090aba156c2b089050086179c01640438aba156c021404b803e156c2ae85610095007e00f8209003216542c6855f0b261584546894114b22a7c0138053044a15fc2de85bf18322f2402a88d3015e02c44d689c7023a022c1b04055867a306400c8a59025226b41208a25025a27b40498111063e29fc0c5855f020611f405189c700e605d41bf815f12be015c51d4053828e2a7a00fca63003e00642ca855d0b1a156c2af85930ac2290c4978a6d0542009c1268a6b03ee146c195827303f603ec533841b032e230a01bc0190b1a0c0a00fc019038d006e013802513f900660cb80190036156c28785011555006e2ad80190aba0de200cc01900360b9c17084ab0aba157c2b0824b002e189c3b6401b85ce0b8416c855b0a7a150c2b085411762043421a8649032e17bc01b40198562090c11e801900a6007a00cc01b0032157c2b080f90ed9014e220868280a3023c13d82cc80972534016404182a6060201dc099026900de3f78795121217544314035892a1f5a014c5570925008e4e180e68043012c3c1401180960b42003c00700fe1dec0cb88db000e06dc466806f0329001e0cb88db000e228403787cd08be2042003c5f50dc900060038011004204ec00083eb04e600a45ad8a93169e00ec569809b006a06ac5718b6500822c64095819f00462d2413a8b25006e1e9c03483e510760f9c0848599073a279a020c3eb00f601f423084f912522c1c2de815f0c4211541a28370806b09cc01d8ad3013608ec01a8bc102ea17a40208b2504ea2d2415d82db1701010609480af099e234a01dc27304f609dc59285c11691008e0cf85a880430fbc008847507d61334418802116962b5413c8277164e2d441228b6080430fbc550847500ea0fbc1f584cd04e620c400083d1079610bc116832707a610cc1f883f5016e06945b08ad50406000c09f802115aa2da45a8827b0b022c9c2df8507179201640c3805080230fbc57f83eb15f609cc09d802315e5001e008803b07de2d841f58b6d070a09cc00380af02521e7456a8041164e09ec13c8b5116960284157806f05da14ac4654041862608c4313400787de2b941f58b6d16c20e14037842f058610cc020812b163a001c4188ad48083043c072871705d6110c2c8860a807700441f78afe80230fac139801100762bcc57d802380462bc413b827515920104576403b80220fac01d827316b6008c0e785d1008300dc083403b802200041f58029169e00ec5a482bb0082027c04d8b1915a60e1c0038b6504762b8a020c1ab027227ac5b2403b95260e14139827704ea2b4c592809b0f4e06ac1f38b65070e2c64095819f08fd001e08f800680530f2c1f9850e8047) (ReplayFast.packedGroup 6 0x37422f8042803f005c0e980430092127c23a861f0119006600c8081002e0c1c00ec09b0085006604f8080802f007403f8017003201bc2f08527028613c405e8591097a082401c806b003e02e413380a10049007e057808480330074062807f00de009400c8050802f178403f84cf003a01bc00f89d90a4e0c540388597010e082401783cb002e0164027802307760134567401f80de007403f80c50bc202f402980b3018a0d4402881cd0049007622385910a4d0066107801782d60c3a009c0170165003e044800f0026006430f802e803311c4021401388e60122007c47508da02242cb800b08e211cc0248045017e010c202806f001e031438c848f01de0e32007c46d008a11c40218089004a165c00580130c82037403d8209111a177417d400b8016003c0218405005e00ac037802505e21d840594017805e016c0f9400f8022003c10480ed05f5003e037800f004900561c780dc802300240378025018a005410780110a6e0c3c44e8074802b000402840118002081a007c5e70055002e04580090016023403b400b8012161404480150002002c00380df093222e400789f106c5003e1e5805f057227d2005c0010aae0d8c44c821d079500260018001805e00240008019001e0dfc045814b026e0acc3c5800a801f01fc007825304c60004004808b002200bc0a5813716fa018c024400f8012022c0078011880a010a007c2fd004a00241ad82ef011604dc017830916fa082414a8048801300042c2869b018a003c004825504a200bc2528017005100260008011003a002424c8816803b0004008801f0d36031401784a5001e007403c82510051007e0d7801908da0184458801f0925004603f8010803f0d5c159828e802300042c28011002f13ec00b401186ca000400c80110366007c016838d10d100b6000869b003203141d58056803f000400c801103a6003c0728097003d00a632180488023000423688b9002200643984011800211b434d80c503961d5c40b88b9017a007406c80db004a010c03a8420801f000400c846d002206040e5800f0052024a008c00100c20174008803d012200b201ec0010032018400881af0e610046008801c801f0f2c03980018002012434d80c5001e00f4044808300fe024c03a8222807b0004017804907761a6c062804907ae01fc03a400f811604dc000802f001701fc03e400180020fcc2d3800f00ce13ec005400f88e6019c007803d047d01de0458089012901ce2c284fb0116005e00b8816806301dc018807304ae031c42b80a3887224f2029c05305461fb2050c03f0619027e327802a808300fc185403180aa00c41a7804080770cfc0378025005600ec327409b804a0324019403b80de00ec44e80bd067e0854034403b8fa2169401d80bd03b211b40bf810f067e048406e409991fe00da04bc445079d001e1938006812b0c9400340938642001a048c485000d023e2448006811b120c003408b82a2001a044c467000d021e232800681071044003408180de009201fc2f305e200fa03ec043143a012203dc309004901e618281ec80af0e3402b400587e61b2c17185a309ea2fc43af800500f2025a002c005002a03f40bd85a90c99019627d86e105be0192009c1970025013e0cb804e80ef065c2e54075832e0802039c19701a501a60cb86b680b7065c2804059832e1ec202bc19710c901560cb877480a7065c3c84051832e1e52025c197121501260cb889e808f065c4314045832e23ba021c197118d01060cb8762807f065c3fa4037832e212a019c1970ea100c60cb8754805f065c484402d8d2e021a015c197106d009e0cb82e70a0100960cb87ee802311e4003400d8c9e1b02005c47302a2278a002c00b0b120b7414886e90b0e056c082800507462f5403b800c800b160c1ca83cd0009002e2c381e5020a180c2c585830b0a09cc1c2839500820e4c12081df00920174033828902b6002c6098bd50a1a097c11c84bf0a320f3400883eb0111006603f802503b21694236806f07f60b740f880190e3e1f4401781af0f1900962d281e4804319bc47f401f96b22d5c2258b0280330064340401b841200c2000c00112b50066000828c802f000424d401580021662009c7ef05e6218a007c1c912d9002604080018032003c4958001001214642c6855b0abe164c29683fb07fe006c12f893b122a24cc00b89230646032c088824d030a186c22d891b034616a40968015124d003e00080090a3200642c6859300360ffc296801f04be003c5388a4b1346024c08e831f0cda28642e282bf0b7616ac22d89de801f006c00f80190026266408e800100120ffc2c9858d0a5a097c5238027008e16f460c8c09002e2834080800f0fa9004e013800100120ffc00c85930b1a14b412f8093008a171400d801f0026005e00480190b2616341a4852c802716ec013800907f6000428c855b002e28944c98a15023a0a7c22d82290e4a273c1c282730025005e2dd8093004e002428c829d0a2e0b4c1c2801702220474255899c802f024c00b89ad063e29fa00bc5bb00121464049829d05a60e1413983fb0002156c00b845b063e2634009c4e30006004c2f7401784e600241f980190aba157c2b08249002e1e9c4ab8277028e28bc4be82211239007e00480190b26163429683ff000214645438a51134e160404985c504be))) (q (ReplayFast.packedGroup 4 0x6ec00f402b802e1f0a009c0170c9e003c40680a31039001e00a85910106001c045808f0126004c18280650795001e04180150b2200ac0f480068017005c005403388720012004c00910a500c600484ba805f0024414402d8012122a000c995000100ae2b680008053002443440278012078a012c0090da5008e00486d6803f00243d4401d80121aea00cc0090d55005622380008027002424940118bea0002007c4430001002e00085f500de1f0c38b864f101900261a58000800b03d43eb4001802e02040008011008d000600c80050002011c39b8005001e000416e8009067a074420381f4801303741a78042800b003c01d8009060e001428c802f0016037401880128017002c1048005001e0cf412782c5004e1482005c009001e002c06e86010131002e01f87670fe50016007804b000a007c00e80090102002c02a803711fe082410781430189002e040800b0096007400780c700290076037800f003a008c005c06f004a012c007800500160102011c33d00d1007e01d800e803b012c180800f801e010c0088081006625a402340118022002a007c00f0002002a007c0bf01de011c040800f00d9006612c806f003900460378011002e010a008c001004a00cc064809e8017020401580170032000c0178011001613dc2cb858f003e) (q (ReplayFast.packedGroup 3 0x862009c00d000f0024005847309f6019c003888107d10036002806f0d721acc27786f88017001400586f90db2005c37183ab096e1c02005c0050e150026002806f0012005c00586b9019203dc006800b0192260400780271296193c25a801d0d7e06e456e40098d52001603780170026007c063880d02221c5c0028365005e179c00b800f0026031c4068029017a044400a858f0b220024015808b029a2234459820f0eee0ba444588c1077602745f34005802e007c00980c70052003c5d7800480570d1c016854a803f005c009800f003e00cc3e1401f801e007a009c00f002601bc3eb802b087201bc00fc0350fae) (ReplayFast.packedGroup 2 0x8011001e0014037800700121a6c35c86c9002e1acc371802112a61b3c00186a8801300140114007800a01bc35c800d004a001c00c820f0bce0072003c005001a002c004806f0d72007400386cf0c9e006c47f400d801a002c004800500de1ae400986cf0062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22919 : (runProg 6 (evenMask 217) (s22919,get4 s22919 0) p22919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u97 := (R u107 (R u100 (R u99 Z1793 99) 100) 107)
  have u103 := (R u107 (R u100 (R u99 Z1796 99) 100) 107)
  have u115 := (R u107 (R u100 (R u99 Z1799 99) 100) 107)
  have u36 := (R u100 Z1818 100)
  have u98 := (R u104 (R u100 (R u99 Z1845 99) 100) 104)
  have u108 := (R u104 (R u100 (R u99 Z1849 99) 100) 104)
  have u68 := (R u104 (R u100 (R u99 Z1851 99) 100) 104)
  have u40 := (R u104 Z2030 104)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s22919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5466 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z6386 u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u104 (R Z2080 u103 103) 104),Z3498⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6596 u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R Z2427 u43 43) u63 63),Z4561⟩,⟨⟨Z514,(R (R (R (R Z5865 u63 63) u115 115) u117 117) u127 127),Z514,Z514⟩,⟨(R u121 Z1271 121),(R Z7322 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2826,(R (R (R Z4897 u63 63) u115 115) u127 127)⟩,⟨⟨(R Z702 u94 94),Z6148,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1604 u91 91) u127 127),(R (R Z3123 u108 108) u116 116),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5496 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z6436 u108 108),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3606⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5767 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1139 7),(R Z6698 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2507,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z559,(R Z5976 u68 68),Z559,Z559⟩,⟨Z1355,(R (R Z7527 u28 28) u108 108),Z1355,Z1355⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z4963 u91 91)⟩,⟨⟨(R u71 Z739 71),Z6200,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1655 u94 94),(R u126 Z3304 126),(R (R (R Z5326 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5538 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),Z6492,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z2266 u36 36) u43 43),Z3799⟩,⟨⟨Z450,(R (R (R Z5785 u63 63) u117 117) u127 127),Z450,Z450⟩,⟨(R u71 Z1175 71),(R (R Z6808 u28 28) u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2610 u98 98) u116 116),(R Z4807 u91 91)⟩,⟨⟨Z618,(R (R Z6022 u68 68) u116 116),Z618,Z618⟩,⟨(R u84 Z1440 84),(R Z7639 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u121 Z2952 121),Z5045⟩,⟨⟨Z780,Z6272,Z780,Z780⟩,Z1893,Z3353,Z5380⟩⟩,⟨⟨⟨Z290,(R (R (R Z5583 u63 63) u117 117) u127 127),Z290,Z290⟩,⟨Z1049,(R Z6536 u28 28),Z1049,Z1049⟩,Z2346,Z4221⟩,⟨⟨Z478,(R (R Z5842 u63 63) u127 127),Z478,Z478⟩,⟨(R u84 Z1221 84),(R Z7128 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2692 u20 20) u36 36),Z4866⟩,⟨⟨Z653,(R Z6096 u116 116),Z653,Z653⟩,⟨(R Z1497 u94 94),(R (R Z7765 u28 28) u108 108),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u126 (R u121 Z2998 121) 126),Z5227⟩,⟨⟨Z806,(R Z6320 u98 98),Z806,Z806⟩,(R u104 Z1953 104),Z3413,(R Z5409 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5470 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z864,Z6400,Z864,Z864⟩,(R u57 Z2102 57),Z3505⟩,⟨⟨Z334,Z5714,Z334,Z334⟩,⟨Z1108,(R Z6618 u98 98),Z1108,Z1108⟩,(R u107 Z2440 107),(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7401 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2837,Z4901⟩,⟨⟨(R u7 Z707 7),Z6168,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u126 Z3197 126),(R (R (R Z5306 u63 63) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5501 u91 91) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),Z6448,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z2186 u98 98) u108 108),Z3632⟩,⟨⟨(R u1 Z395 1),Z5771,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),Z6708,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2524 57),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z575,(R Z5984 u68 68),Z575,Z575⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z7568 u28 28),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R u104 Z2920 104),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z6220 u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1717,Z3317,(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5548,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z6500,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,Z2308,Z3850⟩,⟨⟨Z459,(R (R Z5822 u63 63) u127 127),Z459,Z459⟩,⟨Z1197,(R Z6913 u108 108),Z1197,Z1197⟩,Z2617,(R (R (R Z4812 u63 63) u91 91) u127 127)⟩,⟨⟨Z625,Z6040,Z625,Z625⟩,⟨Z1459,(R Z7674 u108 108),Z1459,Z1459⟩,(R u121 Z2956 121),(R (R (R Z5050 u63 63) u115 115) u127 127)⟩,⟨⟨Z787,(R Z6288 u116 116),Z787,Z787⟩,(R (R (R Z1919 u69 69) u97 97) u103 103),Z3372,Z5394⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5616 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1070 u69 69),(R Z6560 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u126 Z2386 126),Z4307⟩,⟨⟨Z482,(R Z5848 u117 117),Z482,Z482⟩,⟨(R u84 Z1227 84),(R Z7198 u108 108),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4884 u115 115)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z6108,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1555,(R (R Z7814 u98 98) u108 108),Z1555,Z1555⟩,(R u57 Z3033 57),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z810,Z6338,Z810,Z810⟩,(R Z1975 u98 98),Z3427,(R (R (R Z5414 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z6410 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u121 (R u107 Z2121 107) 121),Z3521⟩,⟨⟨(R u7 Z339 7),Z5740,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),(R Z6628 u98 98),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨Z546,(R Z5958 u68 68),Z546,Z546⟩,⟨Z1322,(R (R Z7445 u28 28) u98 98),Z1322,Z1322⟩,(R (R (R Z2874 u103 103) u115 115) u117 117),Z4934⟩,⟨⟨(R u7 Z716 7),Z6180,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u126 Z3202 126),Z5310⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,Z6460,Z910,Z910⟩,(R u107 (R u99 Z2233 99) 107),Z3663⟩,⟨⟨(R u65 Z418 65),Z5777,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R Z6744 u68 68) u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2560,Z4782⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R (R Z5992 u28 28) u68 68),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z7589 u28 28) u98 98),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,(R u57 Z2940 57),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z754,Z6232,Z754,Z754⟩,(R Z1736 u36 36),Z3321,Z5371⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5565 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z6518 u108 108),Z1023,Z1023⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3983⟩,⟨⟨Z466,(R Z5829 u115 115),Z466,Z466⟩,⟨Z1206,(R (R Z6997 u28 28) u108 108),Z1206,Z1206⟩,Z2631,Z4830⟩,⟨⟨Z635,Z6056,Z635,Z635⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7729 u108 108),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2960 121),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z796,Z6300,Z796,Z796⟩,(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),Z3378,(R Z5399 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5636,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z6570 u98 98),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u126 Z2393 126),(R Z4327 u91 91)⟩,⟨⟨Z486,(R (R Z5853 u115 115) u117 117),Z486,Z486⟩,⟨(R u57 Z1239 57),(R Z7234 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2809 126),(R Z4889 u115 115)⟩,⟨⟨Z679,Z6120,Z679,Z679⟩,(R Z1577 u63 63),(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5273 u117 117)⟩,⟨⟨(R u1 Z823 1),Z6348,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u104 (R u100 Z2067 100) 104),Z3443,(R Z5423 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5491 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z6418 u98 98),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2140,Z3546⟩,⟨⟨(R u71 Z363 71),(R Z5745 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R Z6666 u116 116),Z1129,Z1129⟩,Z2490,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z551,(R Z5968 u68 68),Z551,Z551⟩,⟨(R Z1339 u94 94),(R Z7475 u108 108),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2878,(R Z4958 u91 91)⟩,⟨⟨(R u7 Z723 7),Z6190,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1642,(R u126 (R Z3210 u94 94) 126),(R Z5321 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5510,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z6484,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2255,Z3754⟩,⟨⟨(R u65 Z431 65),(R Z5781 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R (R Z6762 u68 68) u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z605,(R Z6008 u68 68),Z605,Z605⟩,⟨(R u84 Z1435 84),(R (R Z7595 u28 28) u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2947 57),Z5040⟩,⟨⟨Z774,Z6248,Z774,Z774⟩,Z1877,Z3325,Z5376⟩⟩,⟨⟨⟨Z269,(R (R Z5576 u63 63) u127 127),Z269,Z269⟩,⟨Z1038,(R Z6526 u116 116),Z1038,Z1038⟩,Z2339,Z4071⟩,⟨⟨Z472,(R (R Z5836 u63 63) u127 127),Z472,Z472⟩,⟨(R u84 Z1215 84),(R Z7049 u108 108),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2668,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R Z649 u69 69),Z6068,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1487,(R (R Z7745 u28 28) u98 98),Z1487,Z1487⟩,(R u121 Z2964 121),(R Z5211 u91 91)⟩,⟨⟨Z800,(R Z6312 u28 28),Z800,Z800⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3386,(R Z5403 u115 115)⟩⟩,⟨⟨⟨(R u7 Z313 7),(R (R Z5643 u115 115) u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1082,(R Z6588 u108 108),Z1082,Z1082⟩,Z2405,Z4463⟩,⟨⟨Z490,Z5860,Z490,Z490⟩,⟨(R u57 Z1248 57),(R Z7256 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2816 126),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z691,(R Z6130 u28 28),Z691,Z691⟩,Z1582,(R (R Z3118 u108 108) u116 116),(R Z5288 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z6364 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 Z2071 104),Z3470,(R (R (R Z5442 u63 63) u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5467 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z6392,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2083,Z3500⟩,⟨⟨(R u71 Z321 71),(R (R Z5651 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6600,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u107 Z2428 107),Z4563⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5867 u63 63) u115 115) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1279 121),(R (R Z7354 u28 28) u98 98),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2828,(R Z4898 u117 117)⟩,⟨⟨(R Z703 u94 94),Z6160,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1605 u91 91) u127 127),(R u126 (R u121 Z3156 121) 126),(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5497 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),Z6440,(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3609⟩,⟨⟨Z387,Z5768,Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z6700 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2509 57),(R (R Z4729 u63 63) u127 127)⟩,⟨⟨Z561,(R Z5978 u68 68),Z561,Z561⟩,⟨Z1358,(R Z7535 u108 108),Z1358,Z1358⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R Z4965 u63 63) u91 91) u127 127)⟩,⟨⟨(R u71 Z740 71),(R Z6202 u98 98),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1656 u94 94),(R u126 Z3305 126),Z5327⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5541 u63 63) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1001 84),(R Z6494 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z2267 u36 36) u43 43),Z3800⟩,⟨⟨Z452,Z5786,Z452,Z452⟩,⟨Z1177,(R (R Z6839 u28 28) u68 68),Z1177,Z1177⟩,(R Z2611 u98 98),(R (R Z4808 u91 91) u115 115)⟩,⟨⟨Z620,(R Z6026 u68 68),Z620,Z620⟩,⟨(R Z1443 u91 91),(R (R Z7648 u28 28) u108 108),(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R u121 Z2953 121),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z782,(R Z6280 u108 108),Z782,Z782⟩,Z1894,Z3355,(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5586 u63 63) u127 127),Z291,Z291⟩,⟨Z1051,(R (R Z6538 u28 28) u98 98),Z1051,Z1051⟩,(R u126 Z2377 126),Z4227⟩,⟨⟨Z479,(R Z5844 u115 115),Z479,Z479⟩,⟨Z1223,(R Z7159 u108 108),Z1223,Z1223⟩,Z2732,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z654,Z6100,Z654,Z654⟩,⟨(R Z1498 u94 94),(R (R Z7768 u28 28) u116 116),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z3018,Z5233⟩,⟨⟨Z807,Z6328,Z807,Z807⟩,(R u104 Z1954 104),Z3417,(R Z5410 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5471 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z869,Z6404,Z869,Z869⟩,(R u121 (R u107 Z2112 107) 121),Z3506⟩,⟨⟨(R u7 Z335 7),(R (R Z5716 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R Z6620 u98 98),Z1114,Z1114⟩,(R (R Z2451 u103 103) u127 127),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u107 Z523 107),(R (R Z5872 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7413 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2848,(R (R Z4902 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),Z6172,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 Z3198 126),(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5502 u63 63) u91 91) u115 115) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z6452,Z907,Z907⟩,(R Z2187 u98 98),Z3633⟩,⟨⟨(R u1 Z396 1),(R (R Z5773 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R Z6710 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2530,Z4771⟩,⟨⟨Z578,(R Z5986 u68 68),Z578,Z578⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z7578 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u104 Z2924 104),Z5009⟩,⟨⟨(R u71 Z748 71),Z6224,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1729,Z3318,Z5366⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5549,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z6502 u98 98),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,Z2310,Z3854⟩,⟨⟨Z460,(R Z5823 u115 115),Z460,Z460⟩,⟨Z1198,(R Z6936 u28 28),Z1198,Z1198⟩,Z2620,Z4818⟩,⟨⟨Z628,Z6044,Z628,Z628⟩,⟨Z1461,(R Z7684 u108 108),Z1461,Z1461⟩,(R u121 Z2957 121),(R Z5051 u117 117)⟩,⟨⟨Z788,Z6292,Z788,Z788⟩,(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),Z3373,Z5395⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5628 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z6562 u28 28) u116 116),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u126 Z2388 126),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z483,(R (R (R Z5849 u63 63) u117 117) u127 127),Z483,Z483⟩,⟨Z1228,(R Z7200 u116 116),Z1228,Z1228⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4886⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6110,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1558,(R Z7837 u108 108),Z1558,Z1558⟩,(R (R Z3043 u43 43) u63 63),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z811,Z6340,Z811,Z811⟩,(R u7 Z1992 7),Z3428,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5488 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z888 u20 20),(R Z6412 u28 28),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u121 (R u107 Z2125 107) 121),Z3522⟩,⟨⟨(R u7 Z340 7),Z5741,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),(R Z6658 u108 108),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4663⟩,⟨⟨Z547,(R Z5960 u68 68),Z547,Z547⟩,⟨Z1328,(R Z7447 u28 28),Z1328,Z1328⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),Z4949⟩,⟨⟨(R u7 Z719 7),Z6182,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1637,(R u126 Z3204 126),(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5506 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z6472,Z915,Z915⟩,(R u107 (R u99 Z2235 99) 107),Z3666⟩,⟨⟨(R u65 Z421 65),(R (R Z5778 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R Z6749 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2564,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R (R Z597 u68 68) u108 108),(R Z5994 u68 68),(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨(R u84 Z1431 84),(R Z7591 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z2941 57),Z5033⟩,⟨⟨Z758,Z6236,Z758,Z758⟩,Z1871,Z3322,(R (R Z5372 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5567 u115 115),Z247,Z247⟩,⟨Z1025,(R Z6520 u108 108),Z1025,Z1025⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3999⟩,⟨⟨Z467,(R (R (R Z5831 u63 63) u115 115) u127 127),Z467,Z467⟩,⟨(R Z1207 u20 20),(R Z7023 u108 108),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2636 u35 35) u179 179),Z4832⟩,⟨⟨Z641,Z6060,Z641,Z641⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z7737 u28 28) u108 108),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u121 Z2961 121),Z5205⟩,⟨⟨Z797,Z6304,Z797,Z797⟩,Z1924,Z3382,Z5400⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5637 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R Z6572 u98 98),Z1076,Z1076⟩,(R u126 Z2394 126),(R (R (R Z4367 u63 63) u91 91) u127 127)⟩,⟨⟨Z487,(R Z5855 u115 115),Z487,Z487⟩,⟨(R u57 Z1242 57),(R Z7244 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2812 126),(R Z4890 u117 117)⟩,⟨⟨Z680,Z6124,Z680,Z680⟩,(R Z1578 u63 63),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5274⟩,⟨⟨(R u1 Z825 1),Z6352,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u104 (R u100 Z2068 100) 104),Z3445,(R (R Z5427 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5492 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R Z6420 u98 98),Z895,Z895⟩,Z2151,Z3547⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5746 u63 63) u115 115) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1132 7),(R Z6668 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 Z2495 104),(R (R Z4689 u63 63) u127 127)⟩,⟨⟨Z553,(R Z5970 u68 68),Z553,Z553⟩,⟨(R Z1340 u94 94),(R (R Z7484 u108 108) u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2885,(R Z4960 u91 91)⟩,⟨⟨(R u7 Z725 7),Z6192,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1649,(R u126 Z3301 126),(R (R Z5322 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5513,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z6486 u116 116),Z943,Z943⟩,Z2258,Z3756⟩,⟨⟨Z436,(R (R (R Z5782 u63 63) u115 115) u127 127),Z436,Z436⟩,⟨(R u71 Z1171 71),(R (R Z6783 u28 28) u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4800 u91 91)⟩,⟨⟨Z606,(R (R Z6014 u68 68) u108 108),Z606,Z606⟩,⟨Z1436,(R Z7596 u28 28),Z1436,Z1436⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z777,Z6252,Z777,Z777⟩,Z1879,Z3326,(R Z5377 u115 115)⟩⟩,⟨⟨⟨Z270,(R Z5578 u115 115),Z270,Z270⟩,⟨Z1044,(R Z6528 u116 116),Z1044,Z1044⟩,Z2342,Z4115⟩,⟨⟨Z473,(R (R Z5837 u63 63) u127 127),Z473,Z473⟩,⟨Z1217,(R Z7078 u108 108),Z1217,Z1217⟩,Z2671,Z4862⟩,⟨⟨(R Z650 u69 69),Z6080,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1490,(R (R Z7755 u28 28) u108 108),Z1490,Z1490⟩,(R u126 (R u121 Z2992 121) 126),(R Z5219 u91 91)⟩,⟨⟨Z803,Z6314,Z803,Z803⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3388,Z5405⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z5646 u63 63) u115 115) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,Z6590,Z1088,Z1088⟩,(R Z2423 u43 43),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z491,(R (R Z5861 u63 63) u127 127),Z491,Z491⟩,⟨(R u57 Z1254 57),(R Z7279 u108 108),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u126 Z2818 126),(R (R Z4894 u115 115) u117 117)⟩,⟨⟨Z693,(R Z6132 u28 28),Z693,Z693⟩,(R (R Z1601 u91 91) u127 127),(R Z3119 u116 116),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6368,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u104 (R u100 Z2073 100) 104),Z3471,(R Z5461 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5468 u91 91) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z6394 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2089 57),Z3501⟩,⟨⟨(R u71 Z330 71),(R (R Z5652 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R Z6608 u98 98),Z1103,Z1103⟩,Z2431,Z4579⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5868 u63 63) u115 115) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1280 121),(R Z7361 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2829,(R Z4899 u117 117)⟩,⟨⟨(R Z704 u94 94),(R Z6162 u116 116),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1606,(R u126 (R u121 Z3157 121) 126),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R Z6442 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z2183 u98 98) u108 108),Z3610⟩,⟨⟨(R u1 Z389 1),(R Z5769 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z6702 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2512 57),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z564,(R Z5980 u68 68),Z564,Z564⟩,⟨Z1359,(R Z7553 u108 108),Z1359,Z1359⟩,(R u104 Z2912 104),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),Z6212,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1658 u94 94),(R u126 Z3306 126),Z5337⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5545,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1007 84),(R Z6496 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2295,Z3821⟩,⟨⟨Z453,(R (R Z5787 u63 63) u127 127),Z453,Z453⟩,⟨Z1182,(R (R (R Z6844 u28 28) u68 68) u108 108),Z1182,Z1182⟩,(R (R Z2612 u98 98) u116 116),(R Z4810 u91 91)⟩,⟨⟨Z621,(R Z6028 u68 68),Z621,Z621⟩,⟨Z1447,(R (R Z7650 u28 28) u116 116),Z1447,Z1447⟩,(R u121 Z2954 121),(R Z5048 u115 115)⟩,⟨⟨Z783,Z6284,Z783,Z783⟩,Z1895,Z3357,Z5390⟩⟩,⟨⟨⟨Z292,Z5606,Z292,Z292⟩,⟨Z1054,(R Z6548 u28 28),Z1054,Z1054⟩,(R u126 Z2380 126),(R Z4239 u117 117)⟩,⟨⟨Z480,(R (R (R Z5846 u63 63) u115 115) u127 127),Z480,Z480⟩,⟨(R u84 Z1225 84),(R Z7169 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2735,(R (R Z4882 u63 63) u127 127)⟩,⟨⟨Z657,Z6102,Z657,Z657⟩,⟨Z1553,(R Z7783 u108 108),Z1553,Z1553⟩,(R u57 Z3020 57),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z808,(R Z6334 u108 108),Z808,Z808⟩,(R u104 Z1965 104),Z3422,(R (R (R Z5411 u63 63) u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z881,Z6406,Z881,Z881⟩,(R u121 Z2115 121),Z3517⟩,⟨⟨(R u7 Z336 7),(R (R Z5737 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R (R Z6622 u98 98) u116 116),Z1121,Z1121⟩,Z2454,(R Z4633 u117 117)⟩,⟨⟨(R u107 Z526 107),(R Z5954 u68 68),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7430 u108 108),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2851 u63 63),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),Z6174,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 Z3200 126),(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5503 u91 91) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z6456 u28 28),Z908,Z908⟩,(R (R Z2188 u98 98) u108 108),Z3641⟩,⟨⟨(R u1 Z398 1),(R Z5774 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z6731 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2542 121),Z4774⟩,⟨⟨Z584,(R Z5988 u68 68),Z584,Z584⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7584 u108 108),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R Z2926 u116 116),Z5018⟩,⟨⟨(R u71 Z749 71),(R Z6226 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1734 u36 36),Z3319,(R Z5368 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5550 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z6504 u98 98),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,Z2313,Z3866⟩,⟨⟨Z461,(R (R Z5827 u63 63) u127 127),Z461,Z461⟩,⟨(R Z1203 u20 20),(R Z6961 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2622,Z4824⟩,⟨⟨Z631,Z6048,Z631,Z631⟩,⟨Z1464,(R (R Z7693 u28 28) u108 108),Z1464,Z1464⟩,(R u121 Z2958 121),(R Z5052 u117 117)⟩,⟨⟨Z794,Z6296,Z794,Z794⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3375,(R (R Z5396 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5631 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z6566 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u126 Z2390 126),(R Z4319 u91 91)⟩,⟨⟨Z484,(R (R Z5851 u63 63) u127 127),Z484,Z484⟩,⟨Z1232,(R Z7211 u108 108),Z1232,Z1232⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4887⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6112,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1564,(R Z7839 u108 108),Z1564,Z1564⟩,(R u121 (R u107 Z3047 107) 121),Z5270⟩,⟨⟨(R u1 Z814 1),(R Z6342 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1993 7),Z3430,(R (R Z5416 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5489 u91 91) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z6414,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u121 Z2128 121),Z3524⟩,⟨⟨(R u7 Z342 7),(R (R Z5742 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),(R Z6660 u108 108),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4667⟩,⟨⟨Z548,(R Z5962 u68 68),Z548,Z548⟩,⟨(R Z1336 u94 94),(R (R Z7449 u28 28) u108 108),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R Z2876 u103 103) u115 115) u127 127),Z4950⟩,⟨⟨(R u7 Z720 7),Z6184,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1638,(R u126 Z3205 126),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z6478 u108 108),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R u107 Z2238 107) u108 108),Z3729⟩,⟨⟨(R u65 Z422 65),(R (R Z5779 u115 115) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R (R Z6754 u28 28) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2576,(R Z4794 u115 115)⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R Z5996 u68 68),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨Z1432,(R (R Z7593 u28 28) u108 108),Z1432,Z1432⟩,(R u57 Z2945 57),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z770,Z6240,Z770,Z770⟩,Z1873,Z3323,Z5374⟩⟩,⟨⟨⟨Z267,Z5569,Z267,Z267⟩,⟨Z1027,Z6522,Z1027,Z1027⟩,Z2334,Z4023⟩,⟨⟨Z469,(R Z5832 u117 117),Z469,Z469⟩,⟨(R u84 Z1209 84),(R Z7033 u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2638 u35 35) u179 179),Z4836⟩,⟨⟨(R Z646 u69 69),(R Z6064 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7740 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2962 121),Z5206⟩,⟨⟨Z798,Z6308,Z798,Z798⟩,Z1931,Z3384,Z5401⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5639 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z6580,Z1077,Z1077⟩,Z2401,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z488,(R (R (R Z5856 u63 63) u115 115) u127 127),Z488,Z488⟩,⟨(R u57 Z1244 57),(R Z7248 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2813 126),Z4891⟩,⟨⟨Z683,Z6126,Z683,Z683⟩,(R Z1579 u63 63),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5275⟩,⟨⟨(R u1 Z827 1),Z6356,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u104 (R u100 Z2069 100) 104),Z3446,(R Z5429 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z5493 u63 63) u91 91) u127 127),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z899,Z6428,Z899,Z899⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3548⟩,⟨⟨(R u71 Z368 71),Z5750,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),Z6672,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u104 Z2500 104),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z555,(R Z5972 u68 68),Z555,Z555⟩,⟨Z1352,(R Z7485 u108 108),Z1352,Z1352⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z4961 u91 91) u115 115)⟩,⟨⟨(R u71 Z733 71),(R Z6194 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1651,(R u126 Z3302 126),(R (R Z5323 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5517 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R Z6488 u116 116),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,Z2261,Z3757⟩,⟨⟨Z440,(R Z5783 u117 117),Z440,Z440⟩,⟨(R u71 Z1172 71),(R (R Z6789 u68 68) u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2607 u98 98) u116 116),(R Z4803 u91 91)⟩,⟨⟨Z609,(R (R Z6016 u68 68) u108 108),Z609,Z609⟩,⟨(R u84 Z1437 84),(R Z7629 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 Z2949 121),(R Z5042 u115 115)⟩,⟨⟨Z778,(R Z6256 u28 28),Z778,Z778⟩,Z1885,Z3351,(R Z5378 u117 117)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5580 u63 63) u115 115) u127 127),Z287,Z287⟩,⟨Z1046,Z6532,Z1046,Z1046⟩,Z2344,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z476,(R Z5838 u115 115),Z476,Z476⟩,⟨(R u84 Z1219 84),(R Z7080 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2677,(R Z4863 u115 115)⟩,⟨⟨(R Z651 u69 69),Z6092,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1495 u94 94),(R (R Z7757 u28 28) u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z5221 u63 63) u91 91) u127 127)⟩,⟨⟨Z804,Z6316,Z804,Z804⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3390,Z5406⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5647 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6592,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R Z2425 u63 63),(R Z4539 u117 117)⟩,⟨⟨Z492,(R (R Z5862 u63 63) u127 127),Z492,Z492⟩,⟨(R u121 Z1268 121),(R (R Z7288 u108 108) u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2821 u117 117),(R Z4895 u115 115)⟩,⟨⟨Z696,Z6134,Z696,Z696⟩,(R (R Z1602 u91 91) u127 127),(R Z3120 u108 108),(R Z5294 u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z6370 u98 98),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u104 (R u100 Z2074 100) 104),Z3472,(R Z5462 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5469 u91 91) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z6396 u116 116),Z859,Z859⟩,(R u57 Z2100 57),Z3503⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z5710,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z1105,(R (R Z6614 u98 98) u108 108),Z1105,Z1105⟩,(R u107 Z2434 107),Z4583⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1288,(R Z7384 u108 108),Z1288,Z1288⟩,Z2831,(R (R (R Z4900 u63 63) u117 117) u127 127)⟩,⟨⟨Z705,(R Z6164 u116 116),Z705,Z705⟩,Z1614,(R u126 Z3195 126),(R Z5305 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5500 u91 91) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R Z6444 u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z2185 u108 108),Z3613⟩,⟨⟨(R u1 Z392 1),(R Z5770 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z6704 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2518 57),Z4749⟩,⟨⟨Z573,(R Z5982 u68 68),Z573,Z573⟩,⟨Z1360,(R Z7563 u108 108),Z1360,Z1360⟩,(R u104 Z2914 104),Z4989⟩,⟨⟨(R u71 Z745 71),(R Z6218 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u1 Z1666 1),(R Z3315 u127 127),Z5338⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5546 u115 115),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z6498,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,Z2306,Z3823⟩,⟨⟨Z456,(R (R Z5788 u63 63) u127 127),Z456,Z456⟩,⟨Z1184,(R (R (R Z6879 u68 68) u108 108) u116 116),Z1184,Z1184⟩,Z2614,(R Z4811 u91 91)⟩,⟨⟨Z623,Z6036,Z623,Z623⟩,⟨Z1458,(R Z7656 u108 108),Z1458,Z1458⟩,(R u121 Z2955 121),(R Z5049 u115 115)⟩,⟨⟨Z785,(R Z6286 u116 116),Z785,Z785⟩,Z1897,Z3359,(R Z5392 u115 115)⟩⟩,⟨⟨⟨Z293,(R Z5612 u115 115),Z293,Z293⟩,⟨Z1060,(R (R Z6554 u28 28) u108 108),Z1060,Z1060⟩,(R u126 Z2384 126),Z4263⟩,⟨⟨Z481,(R Z5847 u117 117),Z481,Z481⟩,⟨(R u84 Z1226 84),(R Z7192 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2738,Z4883⟩,⟨⟨Z663,Z6104,Z663,Z663⟩,⟨Z1554,(R Z7796 u116 116),Z1554,Z1554⟩,(R u57 Z3022 57),(R Z5243 u117 117)⟩,⟨⟨Z809,(R Z6336 u108 108),Z809,Z809⟩,(R u104 Z1966 104),Z3425,(R Z5413 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5485 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z6408,Z882,Z882⟩,(R u121 Z2119 121),Z3519⟩,⟨⟨(R u7 Z337 7),(R Z5738 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),(R Z6626 u98 98),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2461,Z4643⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z5956 u68 68),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7444 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),Z4929⟩,⟨⟨(R u7 Z714 7),Z6176,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u126 Z3201 126),(R (R (R Z5309 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5504 u91 91) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z6458,Z909,Z909⟩,(R u107 (R u99 Z2230 99) 107),Z3661⟩,⟨⟨(R u65 Z415 65),Z5776,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z6733 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2556 u97 97) u115 115) u117 117),Z4777⟩,⟨⟨(R (R Z594 u68 68) u108 108),(R (R Z5990 u28 28) u68 68),(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z7588 u28 28),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R u57 Z2939 57),Z5019⟩,⟨⟨(R u71 Z751 71),(R Z6228 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1735 u36 36),Z3320,Z5370⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5562 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z6512,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3868⟩,⟨⟨Z462,(R (R Z5828 u115 115) u117 117),Z462,Z462⟩,⟨(R Z1205 u20 20),(R Z6995 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2626,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z632,Z6052,Z632,Z632⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7719 u108 108),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2959 121),Z5054⟩,⟨⟨Z795,Z6298,Z795,Z795⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3376,(R Z5398 u115 115)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5633 u115 115),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z6568 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u126 Z2391 126),(R Z4325 u91 91)⟩,⟨⟨Z485,(R (R Z5852 u63 63) u127 127),Z485,Z485⟩,⟨Z1235,(R Z7217 u28 28),Z1235,Z1235⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6116,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1574,Z3071,(R Z5272 u115 115)⟩,⟨⟨(R u1 Z817 1),(R Z6344 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1997 7),Z3441,(R (R Z5417 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5490 u91 91) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z6416,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2136,Z3545⟩,⟨⟨(R u71 Z362 71),(R Z5744 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u94 94),Z6664,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u104 Z2489 104),(R (R Z4669 u63 63) u127 127)⟩,⟨⟨Z550,(R Z5964 u68 68),Z550,Z550⟩,⟨(R Z1337 u94 94),(R (R Z7451 u28 28) u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z6188,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1640,(R u126 Z3207 126),(R Z5319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z6480 u108 108),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2254,Z3732⟩,⟨⟨(R u65 Z424 65),(R Z5780 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R Z6760 u68 68) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4797⟩,⟨⟨Z599,(R (R Z5998 u68 68) u98 98),Z599,Z599⟩,⟨(R u84 Z1434 84),(R Z7594 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u57 Z2946 57),Z5039⟩,⟨⟨Z771,Z6244,Z771,Z771⟩,Z1876,Z3324,Z5375⟩⟩,⟨⟨⟨Z268,(R (R Z5571 u63 63) u127 127),Z268,Z268⟩,⟨Z1032,Z6524,Z1032,Z1032⟩,Z2336,Z4059⟩,⟨⟨Z470,(R (R (R Z5834 u63 63) u117 117) u127 127),Z470,Z470⟩,⟨(R u84 Z1213 84),Z7038,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2667,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R Z647 u69 69),Z6066,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1484,(R (R Z7742 u28 28) u98 98),Z1484,Z1484⟩,(R u121 Z2963 121),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨Z799,(R Z6310 u28 28),Z799,Z799⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3385,(R (R Z5402 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5642 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z6586 u108 108),Z1079,Z1079⟩,Z2403,Z4431⟩,⟨⟨Z489,(R (R (R Z5859 u63 63) u117 117) u127 127),Z489,Z489⟩,⟨(R u57 Z1245 57),(R (R Z7253 u28 28) u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2815 126),Z4892⟩,⟨⟨Z689,Z6128,Z689,Z689⟩,Z1581,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6360,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u104 Z2070 104),Z3469,(R (R (R Z5430 u63 63) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5494 u91 91) u115 115),Z35,Z35⟩,⟨(R u84 Z901 84),(R Z6434 u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3550⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5752 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1137 7),(R (R Z6694 u108 108) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2503 u108 108),(R Z4709 u117 117)⟩,⟨⟨Z557,(R Z5974 u68 68),Z557,Z557⟩,⟨Z1353,(R Z7491 u28 28),Z1353,Z1353⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z4962 u91 91) u117 117)⟩,⟨⟨(R u71 Z736 71),(R Z6196 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1654 u94 94),(R u126 Z3303 126),(R Z5324 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5520 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z6490,(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z2264 u36 36) u43 43),Z3765⟩,⟨⟨Z446,(R Z5784 u117 117),Z446,Z446⟩,⟨(R u71 Z1174 71),(R (R Z6791 u68 68) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2608 u116 116),(R Z4806 u91 91)⟩,⟨⟨Z615,(R Z6020 u68 68),Z615,Z615⟩,⟨(R u84 Z1438 84),(R Z7633 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2950 121),Z5044⟩,⟨⟨Z779,Z6260,Z779,Z779⟩,Z1888,Z3352,Z5379⟩⟩,⟨⟨⟨Z288,(R Z5581 u117 117),Z288,Z288⟩,⟨Z1047,(R Z6534 u28 28),Z1047,Z1047⟩,Z2345,Z4191⟩,⟨⟨Z477,Z5840,Z477,Z477⟩,⟨(R u84 Z1220 84),(R Z7097 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2689 u20 20) u36 36),Z4865⟩,⟨⟨Z652,(R Z6094 u116 116),Z652,Z652⟩,⟨(R Z1496 u94 94),(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u126 (R u121 Z2997 121) 126),Z5222⟩,⟨⟨Z805,(R Z6318 u98 98),Z805,Z805⟩,(R u104 Z1952 104),Z3412,(R (R Z5407 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5648 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6594 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R Z2426 u43 43) u63 63),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z493,(R (R Z5863 u115 115) u117 117),Z493,Z493⟩,⟨(R u121 Z1270 121),(R Z7289 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2825,(R Z4896 u115 115)⟩,⟨⟨(R Z701 u94 94),Z6136,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1603 u127 127),(R (R Z3121 u108 108) u116 116),Z5296⟩,⟨⟨(R u65 Z849 65),Z6380,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u104 (R u100 Z2075 100) 104),Z3489,(R (R (R Z5463 u63 63) u91 91) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22919 ok22919)
