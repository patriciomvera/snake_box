import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805696441352220) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 1035940071595622476) (lf 12819095703) (lf 12819095703)) (node (lf 140750441922744) (lf 747674506507845644) (lf 140750441922744) (lf 140750441922744)) (lf 15504007363)) (node (node (lf 13490069641) (lf 126452897874022) (lf 13490069641) (lf 13490069641)) (node (lf 11745419427) (lf 134699570364428) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964745) (lf 792716003695263766) (lf 48933166964745) (lf 48933166964745)) (lf 7449927727)) (node (node (lf 11879456905) (lf 1026906485001322524) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 1103512761730449446) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 855774095059959844) (lf 53331750363153) (lf 53331750363153)) (lf 17181868268)) (node (node (lf 12282224791) (lf 8043735279319965663286) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296204436) (lf 8191047997842755108872) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287332425) (lf 8191246185913173721150) (lf 53332287332425) (lf 53332287332425)) (lf 3162411))) (node (node (node (lf 1335431) (lf 954862086109429812) (lf 1335431) (lf 1335431)) (node (lf 87046201075363972919820304) (lf 116556286476372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412128323) (lf 855760900920426508) (lf 46734412128323) (lf 46734412128323)) (lf 531485236082262086)) (node (node (lf 112710479126669) (lf 8264952076524132401176) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450149) (lf 1103472078725873686) (lf 1450149) (lf 1450149)) (node (lf 14027399305) (lf 101165404782618) (lf 14027399305) (lf 14027399305)) (lf 17248952559)) (node (node (lf 14161207443) (lf 954857687056285740) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 134702926594110) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 999900283486847014) (lf 132506252353737) (lf 132506252353737)) (lf 3293443)) (node (node (lf 101715094462601) (lf 1080963974181027894) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 747672310840082440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6376087579) (lf 3342661))) (node (node (node (lf 4630618117) (lf 1035933476472012864) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 125352379498596) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342661) (lf 6125057704176870785044) (lf 112713432342661) (lf 112713432342661)) (lf 135805189808295)) (node (node (lf 647199) (lf 8265096191712208519192) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 1103496268250480666) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 855775192826560544) (lf 130306155323533) (lf 130306155323533)) (lf 64877763379250)) (node (node (lf 83418980732527781374738436) (lf 819754096281436212) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 1103496271203270726) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 7305793452179133595690) (lf 14698586323) (lf 14698586323)) (lf 3211535)) (node (node (lf 14698143899) (lf 7822338331533634011208) (lf 14698143899) (lf 14698143899)) (node (lf 12819194011) (lf 7305793433487435923464) (lf 12819194011) (lf 12819194011)) (lf 15101321435) (lf 3178841))) (node (node (node (lf 188423) (lf 1080980466318344199) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 1103489669972656136) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 7010456384819777716246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177957)) (node (node (lf 1695919) (lf 810733702887145500) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 1103486373316771876) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1071961172301299744) (lf 7449731143) (lf 7449731143)) (lf 991351)) (node (node (lf 117110136283269) (lf 8265123228703135580212) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499315) (lf 828743704423596040) (lf 1499315) (lf 1499315)) (node (lf 134154714497172) (lf 1071953475720118320) (lf 134154714497172) (lf 134154714497172)) (lf 3244315)) (node (node (lf 86321998758028) (lf 1008916275747618888) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575583) (lf 828743704692031500) (lf 12953575583) (lf 12953575583)) (lf 53332220182560) (lf 774702707851493400)))) (node (node (node (node (lf 155655) (lf 810742499986800684) (lf 155655) (lf 155655)) (node (lf 53328528793629) (lf 8265123246295321624660) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 936825693675978764) (lf 4765294659) (lf 4765294659)) (lf 55531981545509)) (node (node (lf 1269899) (lf 9329115242) (lf 1269899) (lf 1269899)) (node (lf 15503646887) (lf 1103472078591655956) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 101165136805910) (lf 48933703852041) (lf 48933703852041)) (lf 131957436039342)) (node (node (lf 1204243) (lf 810742498980167724) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 1103496269324222506) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 936838888352776228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7919616062)) (node (node (lf 13745439023113) (lf 954863183674900534) (lf 13745439023113) (lf 13745439023113)) (node (lf 279253416822489110) (lf 891787497707929608) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 48933972287513) (lf 7674737355146901635140) (lf 48933972287513) (lf 48933972287513)) (lf 3326251))) (node (node (node (lf 1597579) (lf 1080962875676033076) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 1035947769116541018) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 891789697939456012) (lf 55531042054213) (lf 55531042054213)) (lf 15504007335)) (node (node (lf 112711552835717) (lf 819738703118647320) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589961) (lf 1103486372377247766) (lf 12416589961) (lf 12416589961)) (node (lf 7181393999) (lf 999883785980084250) (lf 7181393999) (lf 7181393999)) (lf 16175177937)) (node (node (lf 1220629) (lf 1026915281094344748) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 16443179096) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609906966728) (lf 7305793449980110340134) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3211529)) (node (node (lf 828746454143238280) (lf 918839885153534016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639157) (lf 7305703361494888349704) (lf 12416639157) (lf 12416639157)) (lf 14899962066) (lf 3260743))) (node (node (node (lf 9463472261) (lf 954873081225707592) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 131949449314410) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 828753600833699860) (lf 117111747289221) (lf 117111747289221)) (lf 1892581)) (node (node (lf 1187975) (lf 954846691940007960) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 134701985955872) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756332400780) (lf 891806189405683744) (lf 129756332400780) (lf 129756332400780)) (lf 2007219)) (node (node (lf 99516339626131) (lf 8043681235024925491252) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 134704133767248) (lf 16174817457) (lf 16174817457)) (node (lf 1728707) (lf 855785096081817648) (lf 1728707) (lf 1728707)) (lf 3326223)) (node (node (lf 18143888236565) (lf 8043735289215570313288) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752076954) (lf 891787498916200456) (lf 12752076954) (lf 12752076954)) (lf 15101321375) (lf 3342681))) (node (node (node (lf 1237127) (lf 119854821228551) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 1103503963624030216) (lf 15369412773) (lf 15369412773)) (node (lf 13490512067) (lf 891795194289324054) (lf 13490512067) (lf 13490512067)) (lf 15906676909)) (node (node (lf 2214731789) (lf 864776898415689756) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 134701180977188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040730831) (lf 936857579513495584) (lf 16040730831) (lf 16040730831)) (lf 974903)) (node (node (lf 7822230218758660702340) (lf 1008905280631341108) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466515) (lf 666607517547266056) (lf 1466515) (lf 1466515)) (node (lf 14967005335) (lf 107764488273988) (lf 14967005335) (lf 14967005335)) (lf 3244321)) (node (node (lf 2214846487) (lf 1035937873511891016) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 7674512144379207122956) (lf 1581121) (lf 1581121)) (lf 17181712606) (lf 900803497418096664)))) (node (node (node (node (lf 9518817198302440767492) (lf 1008900883591462956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342732817) (lf 1008922871877861460) (lf 35736342732817) (lf 35736342732817)) (node (lf 13356277955) (lf 828753600296828940) (lf 13356277955) (lf 13356277955)) (lf 6778552356)) (node (node (lf 42333143932933) (lf 8486204919017992585240) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368229) (lf 1103486372243030036) (lf 1368229) (lf 1368229)) (node (lf 13490512069) (lf 882787996242837526) (lf 13490512069) (lf 13490512069)) (lf 62129856716849)) (node (node (lf 5570207763) (lf 7822320301741961707564) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 134702523875376) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 828759099599880230) (lf 123709085573321) (lf 123709085573321)) (lf 17248821441)) (node (node (lf 48929945346057) (lf 8412724203990356328502) (lf 48929945346057) (lf 48929945346057)) (node (lf 531458844581478422) (lf 6272631650169745866760) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 66526963769369) (lf 999906875724726340) (lf 66526963769369) (lf 66526963769369)) (lf 3260721))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 8855464099248444571744) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115941660810297348) (lf 828744804740546580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781959)) (node (node (lf 7527046280383705464964) (lf 7527172385566955733016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 828759099600830600) (lf 134700241453078) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 882806692369694746) (lf 1679437) (lf 1679437)) (lf 141303419117745)) (node (node (lf 29139004497941) (lf 94566053920812) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 1103490773108179006) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906933904) (lf 891803991590617126) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3326217)) (node (node (lf 1270031589472165906) (lf 954868682172563520) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12416639129) (lf 891813890416492552) (lf 12416639129) (lf 12416639129)) (lf 122060489244826) (lf 3195211))) (node (node (node (lf 10000375941) (lf 1035937874518523976) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 1103466580228128776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 882786896731209748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175112393)) (node (node (lf 1302667) (lf 1026904285978066968) (lf 1302667) (lf 1302667)) (node (lf 26391299309604) (lf 134703462531104) (lf 26391299309604) (lf 26391299309604)) (node (lf 663631) (lf 96762929217568) (lf 663631) (lf 663631)) (lf 1859795)) (node (node (lf 99516339658901) (lf 7822338320538517733428) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 5460866824533992112136) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 7305793455477668479024) (lf 1744981) (lf 1744981)) (lf 3162391)) (node (node (lf 17594132414484) (lf 954873079279550536) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362592311) (lf 8781650052977196253192) (lf 4362592311) (lf 4362592311)) (lf 1843297) (lf 3342687))) (node (node (node (lf 9739988966106397196292) (lf 123153356161031) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 134699569905676) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843527) (lf 1071939182068498454) (lf 15503843527) (lf 15503843527)) (lf 62129856929895)) (node (node (lf 3288473609) (lf 900805695434719260) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 1103478676869480486) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 122052099637280) (lf 1712209) (lf 1712209)) (lf 2023607)) (node (node (lf 84022336846697872777953286) (lf 1080962874669400116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140413874196) (lf 828744803935240200) (lf 29140413874196) (lf 29140413874196)) (node (lf 16577716375) (lf 999907981276201030) (lf 16577716375) (lf 16577716375)) (lf 3227941)) (node (node (lf 4228112411) (lf 8043735291414593568844) (lf 4228112411) (lf 4228112411)) (node (lf 35738289045536) (lf 675616912067182604) (lf 35738289045536) (lf 35738289045536)) (lf 7181475939) (lf 1026904286984699928)))) (node (node (node (node (lf 1335429) (lf 94567060668460) (lf 1335429) (lf 1335429)) (node (lf 53330676293649) (lf 8855464092651374805076) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 792710506137124876) (lf 15235342531) (lf 15235342531)) (lf 9003074083391570215076)) (node (node (lf 9887797121270329483268) (lf 8264916047727113371672) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1515687) (lf 134700107235348) (lf 1515687) (lf 1515687)) (node (lf 13490512009) (lf 936831191771381782) (lf 13490512009) (lf 13490512009)) (lf 62129789599792)) (node (node (lf 12013707411) (lf 918828890037256236) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 1103496269726875696) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 882806693175001126) (lf 114912724066449) (lf 114912724066449)) (lf 3195139)) (node (node (lf 48930482233353) (lf 8486529194683838267446) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505339063) (lf 828753600028393480) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900403601361141784) (lf 1071971067906162768) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 900825483422728199) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 1080987063388291168) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 7305604288900155785236) (lf 125907840311491) (lf 125907840311491)) (lf 127008828350631)) (node (node (lf 385041) (lf 900803495471939608) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 1103473178505953306) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 44535388872717) (lf 891797394520850458) (lf 44535388872717) (lf 44535388872717)) (lf 974899)) (node (node (lf 29139004465157) (lf 7822239241346715402292) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460911) (lf 1103496271069052996) (lf 12953460911) (lf 12953460911)) (node (lf 5704933443) (lf 999890383050309670) (lf 5704933443) (lf 5704933443)) (lf 3260685)) (node (node (lf 120407194837147) (lf 8855473088855513284672) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 7305766411889671651336) (lf 12953526425) (lf 12953526425)) (lf 6510338079) (lf 3244369))) (node (node (node (lf 13221666949) (lf 112158239719431) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 1103475376321282056) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167501956) (lf 936830092259754004) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131956832239816)) (node (node (lf 1433735) (lf 8486276978811053899804) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 134706147213344) (lf 97318390292645) (lf 97318390292645)) (node (lf 647239) (lf 114361557975072) (lf 647239) (lf 647239)) (lf 2007269)) (node (node (lf 117110136316053) (lf 8043735278220454035508) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 630578720528236552) (lf 12282405043) (lf 12282405043)) (node (lf 46734747664404) (lf 891809489148756016) (lf 46734747664404) (lf 46734747664404)) (lf 3293463)) (node (node (lf 86322065875085) (lf 8855419050058031251528) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228309023) (lf 6051198665889813790732) (lf 4228309023) (lf 4228309023)) (lf 53332287299617) (lf 3187075))) (node (node (node (lf 9740205143287027277830) (lf 125352379449351) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 134702523580428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 747680007421476886) (lf 48933166964805) (lf 48933166964805)) (lf 7449960551)) (node (node (lf 5436219409) (lf 8855419025868775440412) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1103490771497566246) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 765702102512386084) (lf 53331750395977) (lf 53331750395977)) (lf 991320)) (node (node (lf 100615582834835) (lf 900819988146356278) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 675614716802023432) (lf 101716973625493) (lf 101716973625493)) (node (lf 135254830104726) (lf 130854232637528) (lf 135254830104726) (lf 135254830104726)) (lf 3227943)) (node (node (lf 6375858207) (lf 981896877006602316) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 675616915825278988) (lf 141300197744817) (lf 141300197744817)) (lf 7181459491) (lf 1080947482513244184))))) (node (node (node (node (node (lf 155653) (lf 954848891969896476) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 1035940072535146572) (lf 14966579351) (lf 14966579351)) (node (lf 140750441922736) (lf 101164465258508) (lf 140750441922736) (lf 140750441922736)) (lf 15504007331)) (node (node (lf 13490135177) (lf 126453166309478) (lf 13490135177) (lf 13490135177)) (node (lf 12282290339) (lf 1103503963892465676) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852101) (lf 855785094336987158) (lf 48933703852101) (lf 48933703852101)) (lf 110620845065368920025317422)) (node (node (lf 14026940553) (lf 1035913684256079900) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 134702523826218) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 882795692824231972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7449862207)) (node (node (lf 6715326495144419672198) (lf 8265096208204882935862) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 101164196823048) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 936853182003937342) (lf 66526963769429) (lf 66526963769429)) (lf 3195179))) (node (node (node (lf 1597575) (lf 1008905281637974068) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972919787536) (lf 1080980466855444564) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505150531) (lf 7305793435686459179020) (lf 55530505150531) (lf 55530505150531)) (lf 531485236082262054)) (node (node (lf 112711552868493) (lf 8486313005409049673752) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416491657) (lf 1103473178237517846) (lf 12416491657) (lf 12416491657)) (node (lf 936859236700815496) (lf 855768595756744730) (lf 936859236700815496) (lf 936859236700815496)) (lf 16175194321)) (node (node (lf 12013756563) (lf 981879284820557868) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 134703329247300) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 1071957877524906022) (lf 123709085524113) (lf 123709085524113)) (lf 3318163)) (node (node (lf 828746454143238280) (lf 7822320312737077985344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 8191102041038283653128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6107586587) (lf 3162439))) (node (node (node (lf 2483200005) (lf 1080969472745799744) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 1080989262948466788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 6493992585651732906004) (lf 125908377215173) (lf 125908377215173)) (lf 9076870067985174806694)) (node (node (lf 647215) (lf 8486457120597125791768) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 1103503964831989786) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 891803990382395424) (lf 130305886822541) (lf 130305886822541)) (lf 2023669)) (node (node (lf 86321931657363) (lf 864790091615698996) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 134703462678598) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 882798991359115306) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 14698111123) (lf 8265060189303468556360) (lf 14698111123) (lf 14698111123)) (node (lf 12013887643) (lf 7674728314962298044424) (lf 12013887643) (lf 12013887643)) (lf 123710025195727) (lf 3211609))) (node (node (node (lf 319495) (lf 116556286296071) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 1103490769484300296) (lf 11611185285) (lf 11611185285)) (node (lf 12027736542807803314182) (lf 7305604289999667413014) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175177933)) (node (node (lf 7600842271574581133446) (lf 8043600157037493141532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 1103489671851704356) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 891820483057057824) (lf 7449862223) (lf 7449862223)) (lf 8121147495)) (node (node (lf 6641530511650192507012) (lf 8486484157588052852788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 7231790284410349322248) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 1071961177267748926) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277083)) (node (node (lf 10537304204) (lf 1026930674257133640) (lf 10537304204) (lf 10537304204)) (node (lf 12819292335) (lf 7010429357724455305228) (lf 12819292335) (lf 12819292335)) (lf 141302345490641) (lf 810731504870522904)))) (node (node (node (node (lf 286739) (lf 819749699241558060) (lf 286739) (lf 286739)) (node (lf 53330676293663) (lf 981901274113589332) (lf 53330676293663) (lf 53330676293663)) (node (lf 565315) (lf 76971719786508) (lf 565315) (lf 565315)) (lf 6778798148)) (node (node (lf 1400971) (lf 131950456012912) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 1103473178103300116) (lf 127005875298467) (lf 127005875298467)) (node (lf 396360752573235268) (lf 1071957876451164182) (lf 396360752573235268) (lf 396360752573235268)) (lf 1080995317645164718)) (node (node (lf 1543675923) (lf 819749697295401004) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 134701583630378) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 999889283538681892) (lf 114912858317001) (lf 114912858317001)) (lf 7382745150)) (node (node (lf 48929945346069) (lf 954863184614424630) (lf 48929945346069) (lf 48929945346069)) (node (lf 531458844581576742) (lf 936823494652723208) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 66526426865689) (lf 891820484265033796) (lf 66526426865689) (lf 66526426865689)) (lf 3178801))) (node (node (node (lf 1335443) (lf 98965107179572) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 119854821359706) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 999876089399148556) (lf 55531042086981) (lf 55531042086981)) (lf 16577847527)) (node (node (lf 112711552966797) (lf 7822284261949826400280) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515697) (lf 1103489670912180246) (lf 1515697) (lf 1515697)) (node (lf 1486237360290627650) (lf 828753601236353050) (lf 1486237360290627650) (lf 1486237360290627650)) (lf 132507057660081)) (node (node (lf 29138736029715) (lf 8855473077860397006892) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 134705074077790) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 7674728331454972461094) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227913)) (node (node (lf 101165338640520) (lf 8043735284817523802176) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107974297) (lf 7674638242969750470664) (lf 101717107974297) (lf 101717107974297)) (lf 122060489244826) (lf 3293511))) (node (node (node (lf 10000343173) (lf 981894678989979720) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 1103458883646619656) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 891813891221798932) (lf 125907840311429) (lf 125907840311429)) (lf 16175128777)) (node (node (lf 1302673) (lf 981868289704280088) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 16443179040) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131000460) (lf 93464394285088) (lf 129756131000460) (lf 129756131000460)) (lf 2023651)) (node (node (lf 117108525670547) (lf 8265042163909842763828) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 1103503968455868496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 101166881636400) (lf 1728659) (lf 1728659)) (lf 3195157)) (node (node (lf 18143888236557) (lf 8265096218100487585864) (lf 18143888236557) (lf 18143888236557)) (node (lf 11946770586) (lf 936823495189987336) (lf 11946770586) (lf 11946770586)) (lf 14967070927) (lf 3162463))) (node (node (node (lf 1368199) (lf 119855828107354) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 1103512759717183496) (lf 15369281669) (lf 15369281669)) (node (lf 15503794375) (lf 936831191234117654) (lf 15503794375) (lf 15503794375)) (lf 15906480301)) (node (node (lf 3288473613) (lf 7822320292945868685340) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 1103503965503078436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 108857557303328) (lf 14966972615) (lf 14966972615)) (lf 7986798647)) (node (node (lf 7822230220957683957892) (lf 1026919679140855860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8191020976244990836744) (lf 1482805) (lf 1482805)) (node (lf 14161600663) (lf 999906881764573252) (lf 14161600663) (lf 14161600663)) (lf 3277089)) (node (node (lf 4228128799) (lf 1080973869248757832) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 666609716570521612) (lf 35738356162593) (lf 35738356162593)) (lf 140752589668560) (lf 918817895927611416)))) (node (node (node (node (lf 1106053) (lf 1008900883859898412) (lf 1106053) (lf 1106053)) (node (lf 53328528777233) (lf 1008922872817385556) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 7305658327697637818380) (lf 14161584323) (lf 14161584323)) (lf 125909316706469)) (node (node (lf 42334217805837) (lf 702645112806801432) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 1103489670777962516) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 7674737329858134196246) (lf 110514274869385) (lf 110514274869385)) (lf 7584202832)) (node (node (lf 1812127763) (lf 8265042159511796252716) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 1103486374122078256) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 7305703377987562766374) (lf 132506252353743) (lf 132506252353743)) (lf 141303352131776)) (node (node (lf 18143619751945) (lf 8486511180285328752694) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 7231862342004387381256) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426767385) (lf 1071964470836396100) (lf 66526426767385) (lf 66526426767385)) (lf 3309873))) (node (node (node (lf 1089541) (lf 1035927978913873974) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 1026943868396666976) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 7305586274501646270484) (lf 112713432342723) (lf 112713432342723)) (lf 15503777959)) (node (node (lf 7527046286980976582794) (lf 7822320290746845429784) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1400875) (lf 1103503964563554326) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 891813891624452122) (lf 5436448837) (lf 5436448837)) (lf 9445818464107209818288)) (node (node (lf 46731190542357) (lf 1080958476622889004) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 1103496270666399806) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609772716176) (lf 8191246172719034187814) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3178765)) (node (node (lf 10404368998033204142098) (lf 981890279936835648) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526453) (lf 936849886690279432) (lf 12953526453) (lf 12953526453)) (lf 1826911) (lf 3342667))) (node (node (node (lf 11074117765) (lf 109959216431111) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599370608644) (lf 134699301470216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8412634141899923931268) (lf 7674737328758622568468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1974501)) (node (node (lf 1433739) (lf 1035911485232824344) (lf 1433739) (lf 1433739)) (node (lf 26391299309580) (lf 134704133701664) (lf 26391299309580) (lf 26391299309580)) (node (lf 5436465223) (lf 104465953177632) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 117108525703317) (lf 8043699249423435006004) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 828739306377019400) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 7674728336952530599984) (lf 48933972254741) (lf 48933972254741)) (lf 3211543)) (node (node (lf 17594132414476) (lf 8855392028460266979400) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362592303) (lf 5534689831825006821388) (lf 4362592303) (lf 4362592303)) (lf 53332690018385) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 123154362990688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 1103472078054785036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 738672808166719510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584211051)) (node (node (lf 5435957257) (lf 918820093944234012) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 134702523793446) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 130849266401312) (lf 53331750412361) (lf 53331750412361)) (lf 8121139288)) (node (node (lf 10256524826167014998022) (lf 864791192066850870) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557064724) (lf 7231799291609604079624) (lf 3557064724) (lf 3557064724)) (node (lf 16577519767) (lf 114361558040656) (lf 16577519767) (lf 16577519767)) (lf 3309861)) (node (node (lf 6375596059) (lf 8265096220299510841420) (lf 6375596059) (lf 6375596059)) (node (lf 4362469408) (lf 6124994649384040972300) (lf 4362469408) (lf 4362469408)) (lf 6778806339) (lf 1035911486239457304)))) (node (node (node (node (lf 1597573) (lf 94567329103916) (lf 1597573) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 1026937271326900308) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1017928977795809475) (lf 855785093665898508) (lf 1017928977795809475) (lf 1017928977795809475)) (lf 1892455)) (node (node (lf 9887797121271134814221) (lf 774702706844860440) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1368201) (lf 1103503964429336596) (lf 1368201) (lf 1368201)) (node (lf 14027399365) (lf 8781587010278994346006) (lf 14027399365) (lf 14027399365)) (lf 7583957040)) (node (node (lf 14161191059) (lf 8265096202707324796972) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 134701986283568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353741) (lf 891813892429758502) (lf 132506252353741) (lf 132506252353741)) (lf 3227907)) (node (node (lf 396334361072549908) (lf 1026920778652483638) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 101717107859607) (lf 7231871349203642138632) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987383320) (lf 8781650092559614853200) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 954868679756480519) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 123153356243040) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 101165002129428) (lf 125908377182403) (lf 125908377182403)) (lf 135805726941383)) (node (node (lf 647185) (lf 900803496411463704) (lf 647185) (lf 647185)) (node (lf 1342130966160048171) (lf 134702523695130) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 43985633050636) (lf 891802890870751264) (lf 43985633050636) (lf 43985633050636)) (lf 811091)) (node (node (lf 46732801187861) (lf 8043600170231632674868) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 134703328460868) (lf 12953460909) (lf 12953460909)) (node (lf 5704933395) (lf 7305703380186586021930) (lf 5704933395) (lf 5704933395)) (lf 3293453)) (node (node (lf 10537361555) (lf 1035933475465379904) (lf 10537361555) (lf 10537361555)) (node (lf 864792845495992472) (lf 7674701293364533772296) (lf 864792845495992472) (lf 864792845495992472)) (lf 6376087631) (lf 3260753))) (node (node (node (lf 13221798021) (lf 112159246712908) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499043) (lf 1103478674856214536) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 999880487445659668) (lf 1630279) (lf 1630279)) (lf 7449960547)) (node (node (lf 1695879) (lf 774704905868115996) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 1103473179177041956) (lf 97318390292621) (lf 97318390292621)) (node (lf 778319) (lf 12348751904) (lf 778319) (lf 778319)) (lf 2007253)) (node (node (lf 99516339626117) (lf 8265096207105371308084) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482931) (lf 5534689829625983565832) (lf 1482931) (lf 1482931)) (node (lf 48384216432660) (lf 8191246178216592326704) (lf 48384216432660) (lf 48384216432660)) (lf 3326231)) (node (node (lf 86321998758028) (lf 981894677983346760) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732417495893667069982) (lf 6124985642184786214924) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 53332622901328) (lf 3219847))) (node (node (node (lf 10268778629) (lf 125353386246244) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 1103489670241091596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 8781397859094644441110) (lf 40136939708425) (lf 40136939708425)) (lf 7449960527)) (node (node (lf 9731940489) (lf 981870488727535644) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1103496269055787046) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 792723700276658212) (lf 62127843418185) (lf 62127843418185)) (lf 2105589)) (node (node (lf 10671562903) (lf 900819989085880374) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 8191029983444245594120) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135254024700054) (lf 7305793463174249873470) (lf 135254024700054) (lf 135254024700054)) (lf 3260711)) (node (node (lf 10671579287) (lf 1008918473831350348) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695665) (lf 8781325796003048243212) (lf 141300197695665) (lf 141300197695665)) (lf 15504023779) (lf 83570936971271))))) (node (node (node (node (node (lf 286725) (lf 85770967646236) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 112158239965260) (lf 14966841503) (lf 14966841503)) (node (lf 140750441873584) (lf 855760899175350284) (lf 140750441873584) (lf 140750441873584)) (lf 1035953273856082082)) (node (node (lf 7379382255801213173892) (lf 8053932039) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 1103512759985618956) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 891813891356016662) (lf 44535120437257) (lf 44535120437257)) (lf 131957436235982)) (node (node (lf 14027202705) (lf 85769960898588) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 1103486373719425066) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 7674737337554715590692) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7919747166)) (node (node (lf 1253401) (lf 8412670160794827784246) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 855758700152094728) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 8781587032269226901566) (lf 53332287332377) (lf 53332287332377)) (lf 3244331))) (node (node (node (lf 1204363) (lf 1008905281906409524) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972785569808) (lf 1008926171352268890) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 46734412161093) (lf 882782498684698636) (lf 46734412161093) (lf 46734412161093)) (lf 16040911075)) (node (node (lf 95118293049477) (lf 810731503863889944) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515685) (lf 1103478675795738646) (lf 1515685) (lf 1515685)) (node (lf 7181295693) (lf 891797393312579610) (lf 7181295693) (lf 7181295693)) (lf 16175194289)) (node (node (lf 14161240211) (lf 1008900881645305900) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 134703463465030) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 7305766428382346068006) (lf 132505178546321) (lf 132505178546321)) (lf 3350935)) (node (node (lf 84122707067016) (lf 8265042170506912530496) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653868811560468630) (lf 8191120055436793167880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 51683154083866) (lf 3211591))) (node (node (node (lf 4630683653) (lf 105562176946240) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 126451891126374) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 7305649324896429572116) (lf 117111478853765) (lf 117111478853765)) (lf 16175128805)) (node (node (lf 9961593105864873607174) (lf 954846691000483864) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 783720904639398026) (lf 134701180551200) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756332400836) (lf 936839987327189024) (lf 129756332400836) (lf 129756332400836)) (lf 2007267)) (node (node (lf 99516071190675) (lf 864790092555223092) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833297) (lf 1103503967784779846) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 7674737340853250474026) (lf 14295916691) (lf 14295916691)) (lf 3260687)) (node (node (lf 8043492070650799079562) (lf 918844282260521032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752142506) (lf 882780299661443080) (lf 12752142506) (lf 12752142506)) (lf 123710025195679) (lf 3227993))) (node (node (node (lf 581639) (lf 116557293224020) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 1103496267042521096) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106405347334) (lf 101165136347158) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16175177901)) (node (node (lf 1187857) (lf 819740902141902876) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 1103490771363348516) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 936856480001851424) (lf 14027448519) (lf 14027448519)) (lf 8121147447)) (node (node (lf 7822122132367603810436) (lf 981883682867068980) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 7305577260705321746440) (lf 12282388627) (lf 12282388627)) (node (lf 134154714382484) (lf 891820490707484740) (lf 134154714382484) (lf 134154714382484)) (lf 3178785)) (node (node (lf 1302559) (lf 1035937872572366920) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7231790286609372577804) (lf 12819292319) (lf 12819292319)) (lf 140752589668560) (lf 864774695634010119)))) (node (node (node (node (lf 548883) (lf 954857684640038919) (lf 548883) (lf 548883)) (node (lf 35736342732825) (lf 981901275053113428) (lf 35736342732825) (lf 35736342732825)) (node (lf 581699) (lf 1071933684510359564) (lf 581699) (lf 581699)) (lf 6778798116)) (node (node (lf 1155085) (lf 7379400274593406222360) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 1103478675661520916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 360328107062231048) (lf 7674701301061115166742) (lf 360328107062231048) (lf 360328107062231048)) (lf 131407076245678)) (node (node (lf 1812111379) (lf 819749698234925100) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 1103503965905731626) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 1071946878650351652) (lf 123709085573325) (lf 123709085573325)) (lf 17248952545)) (node (node (lf 18143619768329) (lf 8265123229802647207990) (lf 18143619768329) (lf 18143619768329)) (node (lf 531458844581576726) (lf 74772696530952) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526963769417) (lf 8781541999571487998020) (lf 66526963769417) (lf 66526963769417)) (lf 3211569))) (node (node (node (lf 1597587) (lf 98965375615028) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 1080983765390327898) (lf 3422855203) (lf 3422855203)) (node (lf 97926090784102505085681668) (lf 675621310113693716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911047)) (node (node (lf 6346382602072256233604) (lf 8855301930079440338968) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450121) (lf 1103490770423824406) (lf 1450121) (lf 1450121)) (node (lf 1486246156383649858) (lf 7305658335394219212826) (lf 1486246156383649858) (lf 1486246156383649858)) (lf 17248952529)) (node (node (lf 29139004465171) (lf 1035922480349102124) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 134706147819630) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855378520966094717072) (lf 882796792335859750) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3260681)) (node (node (lf 101165338624136) (lf 8265096213702441074752) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526455) (lf 792708307113869320) (lf 12953526455) (lf 12953526455)) (lf 14899962010) (lf 3342663))) (node (node (node (lf 11074084997) (lf 1008916274136809479) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 1103463281693196296) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182341) (lf 101165002588180) (lf 125908377182341) (lf 125908377182341)) (lf 1974503)) (node (node (lf 1433745) (lf 1008889887468552216) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 134702925594656) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027648652) (lf 101166881308704) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023635)) (node (node (lf 117110136283283) (lf 900818888634728500) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 134705073340504) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7305766433879904206896) (lf 14698569923) (lf 14698569923)) (lf 3227925)) (node (node (lf 15944730714125) (lf 8412670170690432434248) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465551409306) (lf 8781587002582412951560) (lf 104465551409306) (lf 104465551409306)) (lf 14967070879) (lf 3211615))) (node (node (node (lf 1630343) (lf 119856096542810) (lf 1630343) (lf 1630343)) (node (lf 99517413499013) (lf 1103463281961631756) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165251) (lf 82469277925398) (lf 13893165251) (lf 13893165251)) (lf 1080994217999302828)) (node (node (lf 5435957261) (lf 8265042150715703230492) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 1103512761596231716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 114355115524128) (lf 16040714439) (lf 16040714439)) (lf 2023655)) (node (node (lf 7822230220957885309060) (lf 1035926878395613236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557179428) (lf 675614713043927048) (lf 3557179428) (lf 3557179428)) (node (lf 16577716423) (lf 936857586492899398) (lf 16577716423) (lf 16577716423)) (lf 3326241)) (node (node (lf 6375612447) (lf 109959216709704) (lf 6375612447) (lf 6375612447)) (node (lf 4362584112) (lf 8191020978444014092300) (lf 4362584112) (lf 4362584112)) (lf 17181712592) (lf 954846692946640920)))) (node (node (node (node (lf 1138821) (lf 1035922481355735084) (lf 1138821) (lf 1138821)) (node (lf 53330676293661) (lf 8486529211176512684116) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 765688908372852748) (lf 15235326147) (lf 15235326147)) (lf 15906676933)) (node (node (lf 9887652997286160605188) (lf 7379472332187444281368) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879637129) (lf 1103490770289606676) (lf 11879637129) (lf 11879637129)) (node (lf 14027399367) (lf 891795195497594902) (lf 14027399367) (lf 14027399367)) (lf 7584202800)) (node (node (lf 10134659219) (lf 900814490588217388) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 1103489672657010736) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 792724799788285990) (lf 123709085556937) (lf 123709085556937)) (lf 3162371)) (node (node (lf 48930482233365) (lf 1008906379203444790) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091751) (lf 7305649318299359805448) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987481672) (lf 936857580050448454) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3309887))) (node (node (node (lf 872488965) (lf 100063611633671) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 8855473106447699329120) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 675621313871790100) (lf 117111478853827) (lf 117111478853827)) (lf 131407143526599)) (node (node (lf 7527046286980775231620) (lf 8043681219631762702360) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 25841543503907) (lf 1103512760656707606) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436448781) (lf 7305793443383040573466) (lf 5436448781) (lf 5436448781)) (lf 974947)) (node (node (lf 29138736029701) (lf 7379517383576880857140) (lf 29138736029701) (lf 29138736029701)) (node (lf 106114751783085) (lf 134702925807678) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 936839987864404006) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 1270064574955216914) (lf 1008911877701107776) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 106115288703129) (lf 101164197281800) (lf 106115288703129) (lf 106115288703129)) (lf 6510338139) (lf 3178833))) (node (node (node (lf 13221601413) (lf 109960223457352) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 1103472077786349576) (lf 11611185315) (lf 11611185315)) (node (lf 8412670170696942895236) (lf 891794095985967124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876169)) (node (node (lf 1695883) (lf 83570937643032) (lf 1695883) (lf 1695883)) (node (lf 24741830492172) (lf 16442392608) (lf 24741830492172) (lf 24741830492172)) (node (lf 6376005711) (lf 107764488110112) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 99516071190661) (lf 8265060178308352278580) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405347) (lf 7231754255613330292744) (lf 3691405347) (lf 3691405347)) (node (lf 48384216547396) (lf 882802289893998640) (lf 48384216547396) (lf 48384216547396)) (lf 3227927)) (node (node (lf 15944663597068) (lf 954873080219074632) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362592287) (lf 5682263784414951669772) (lf 4362592287) (lf 4362592287)) (lf 53332690018337) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 1035953267681312868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 1103473177566429196) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 828753600967917590) (lf 1646665) (lf 1646665)) (lf 7584211047)) (node (node (lf 3288604689) (lf 8855392004271011168284) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1103486373450989606) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 828753601907441700) (lf 62127843434569) (lf 62127843434569)) (lf 991350)) (node (node (lf 10256632915856673923078) (lf 7822320307239519846454) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101716973740181) (lf 7305586267904576503816) (lf 101716973740181) (lf 101716973740181)) (node (lf 135254830104774) (lf 1071971072872398928) (lf 135254830104774) (lf 135254830104774)) (lf 3162407)) (node (node (lf 4228112407) (lf 954875278302806092) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 7010438364923710062604) (lf 106115691389105) (lf 106115691389105)) (lf 7181492323) (lf 83571944275992)))) (node (node (node (node (lf 1138823) (lf 864790093561856052) (lf 1138823) (lf 1138823)) (node (lf 87046200935750735069642768) (lf 1035944469642133588) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 936849886958714892) (lf 1613893) (lf 1613893)) (lf 61029808365607)) (node (node (lf 112709673787525) (lf 7379508360984463310872) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416589989) (lf 1103512760522489876) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 999881586957287446) (lf 114912455598217) (lf 114912455598217)) (lf 16175194349)) (node (node (lf 10403111059) (lf 8412670155297269645356) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 1103503966308384816) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 936849888703545382) (lf 123709085556881) (lf 123709085556881)) (lf 3252619)) (node (node (lf 84122774184073) (lf 1035927977907241014) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 7305658325498614562824) (lf 105015642841239) (lf 105015642841239)) (lf 1794139) (lf 3227973))) (node (node (node (lf 1409392645) (lf 954868683179196480) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 1080987063925211232) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 891794094777696276) (lf 117111747322053) (lf 117111747322053)) (lf 135805726941351)) (node (node (lf 385031) (lf 918817894920978456) (lf 385031) (lf 385031)) (node (lf 1342130966160039970) (lf 1103489671180615706) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 130306155323589) (lf 90165859352608) (lf 130306155323589) (lf 130306155323589)) (lf 811059)) (node (node (lf 46732801122309) (lf 8264961099116549947444) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 1103503967650562116) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 792726998811541546) (lf 6107586627) (lf 6107586627)) (lf 3326221)) (node (node (lf 120407060603027) (lf 105561170198592) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259563) (lf 855758701897170952) (lf 12819259563) (lf 12819259563)) (lf 6376087583) (lf 3293521))) (node (node (node (lf 1105927) (lf 112159515148364) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 134702523547656) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 693636808134836246) (lf 56630151028807) (lf 56630151028807)) (lf 7449960491)) (node (node (lf 1433759) (lf 8043591149838238384156) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 1103478676735262756) (lf 95119232770189) (lf 95119232770189)) (node (lf 909391) (lf 130854232637472) (lf 909391) (lf 909391)) (lf 2007221)) (node (node (lf 117108525670533) (lf 954862084163272756) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 666607513789169672) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 936845485422542896) (lf 117112149942421) (lf 117112149942421)) (lf 3162395)) (node (node (lf 10537353364) (lf 8412724213885960978504) (lf 10537353364) (lf 10537353364)) (node (lf 12953575607) (lf 6272559594774731063308) (lf 12953575607) (lf 12953575607)) (lf 53332622901280) (lf 85771235328007))) (node (node (node (lf 10268844169) (lf 125353654681700) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 1103490769752735756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852103) (lf 828759098526138390) (lf 48933703852103) (lf 48933703852103)) (lf 7449960495)) (node (node (lf 11879456909) (lf 1008892086491807772) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 134701315194918) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 936849888569327652) (lf 62128917192781) (lf 62128917192781)) (lf 2105581)) (node (node (lf 12282175639) (lf 8265060179407863906358) (lf 12282175639) (lf 12282175639)) (node (lf 1098979476296319124) (lf 8781325793804024987656) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135254830006422) (lf 7674737351848366751806) (lf 135254830006422) (lf 135254830006422)) (lf 3309863)) (node (node (lf 12819095707) (lf 1008918474770874444) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272048) (lf 828747003226963980) (lf 106115624272048) (lf 106115624272048)) (lf 15369789635) (lf 83571944390680))))) (node (node (node (node (node (lf 548869) (lf 85771236081692) (lf 548869) (lf 548869)) (node (lf 35736342749213) (lf 1080976068808933452) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 891789696731185164) (lf 1597507) (lf 1597507)) (lf 1876069)) (node (node (lf 1155211) (lf 9060679786) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 134700106776596) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 936849887629803542) (lf 48933166948361) (lf 48933166948361)) (lf 131957436235950)) (node (node (lf 936845489248239752) (lf 1080949680529866780) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879702699) (lf 1103489672254357546) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 891802892078989348) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7919747134)) (node (node (lf 18143619768341) (lf 8486457137089800208438) (lf 18143619768341) (lf 18143619768341)) (node (lf 65425170161703) (lf 882780298318970888) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 1071961172301512766) (lf 66526426865737) (lf 66526426865737)) (lf 3309867))) (node (node (node (lf 1335435) (lf 1035926879402246196) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 1026940569861783642) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 7674737324360576057356) (lf 55530505183301) (lf 55530505183301)) (lf 15504007367)) (node (node (lf 112710479093893) (lf 7822239225953552613400) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351817) (lf 134702523662358) (lf 1351817) (lf 1351817)) (node (lf 7181393997) (lf 936833390257373210) (lf 7181393997) (lf 7181393997)) (lf 132507191877809)) (node (node (lf 7748434236364146507923) (lf 1008900882584829996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 134704134553680) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 855775194571587622) (lf 132506252353681) (lf 132506252353681)) (lf 3178761)) (node (node (lf 101165338640532) (lf 900825486644019264) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719541) (lf 7231916385199915925512) (lf 106115288719541) (lf 106115288719541)) (lf 122610245066907) (lf 3227975))) (node (node (node (lf 4630814725) (lf 954873077803057159) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338083) (lf 1080990362460094566) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377247941) (lf 738671708655091732) (lf 125908377247941) (lf 125908377247941)) (lf 15504023753)) (node (node (lf 1187979) (lf 8855392002071987912728) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 134701314785312) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 1071947978161569824) (lf 114362968211596) (lf 114362968211596)) (lf 2007251)) (node (node (lf 117108257235091) (lf 7822320306140008218676) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460881) (lf 1103512763877933126) (lf 12953460881) (lf 12953460881)) (node (lf 1794259) (lf 891806190613872682) (lf 1794259) (lf 1794259)) (lf 3293455)) (node (node (lf 1286173) (lf 918844283200045128) (lf 1286173) (lf 1286173)) (node (lf 12752142490) (lf 7674737322161552801800) (lf 12752142490) (lf 12752142490)) (lf 15101321423) (lf 3277145))) (node (node (node (lf 1122439) (lf 116557561659476) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 134699301928968) (lf 12148056197) (lf 12148056197)) (node (lf 12027736546106338197510) (lf 855766396733489174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906676941)) (node (node (lf 1140957193) (lf 8043645193033766928412) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 1103496268921569316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 107758045659168) (lf 14966989007) (lf 14966989007)) (lf 974951)) (node (node (lf 7822230220957885309074) (lf 1008905279691817012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466531) (lf 7674512142180183867400) (lf 1466531) (lf 1466531)) (node (lf 14967005383) (lf 936856486981271620) (lf 14967005383) (lf 14967005383)) (lf 3211553)) (node (node (lf 2214846491) (lf 8855473093253559795784) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 7305577262904345001996) (lf 864796144030826654) (lf 864796144030826654)) (lf 15101313232) (lf 864774700399067160)))) (node (node (node (node (lf 548899) (lf 954857688062918700) (lf 548899) (lf 548899)) (node (lf 53328528777241) (lf 8412724220483030745172) (lf 53328528777241) (lf 53328528777241)) (node (lf 811075) (lf 738667310608580620) (lf 811075) (lf 811075)) (lf 55531914428452)) (node (node (lf 42334217707533) (lf 7822122132363240767512) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416508069) (lf 134702523645972) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 7305793441184017317910) (lf 114912455614661) (lf 114912455614661)) (lf 1974385)) (node (node (lf 3422724115) (lf 864785694508711980) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 1103512761998884906) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 828755801064947750) (lf 132505178595533) (lf 132505178595533)) (lf 17248952513)) (node (node (lf 48930482233367) (lf 981884782378696758) (lf 48930482233367) (lf 48930482233367)) (node (lf 531454995955236886) (lf 1071931485487104008) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332287234073) (lf 936856480538820676) (lf 53332287234073) (lf 53332287234073)) (lf 3244337))) (node (node (node (lf 1597603) (lf 864791193073483830) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 8486529217773582450784) (lf 6644080675) (lf 6644080675)) (node (lf 97926681079912863791333380) (lf 6051207677487115059220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015)) (node (node (lf 7526974222789667537028) (lf 864774699392434200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515657) (lf 1103496267982045206) (lf 1515657) (lf 1515657)) (node (lf 1486246157188972610) (lf 7305703371390492999706) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16174948529)) (node (node (lf 46732801122323) (lf 1080958476085968940) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494649641645491191824) (lf 1103489673596534846) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855446076609906966672) (lf 7674737338654227218470) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3293449)) (node (node (lf 1269787) (lf 954868681233039424) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 882806691161735176) (lf 106115288719513) (lf 106115288719513)) (lf 14698561690) (lf 3162443))) (node (node (node (lf 13221568645) (lf 1026930675532202056) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 1103464381204840456) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172896167502018) (lf 7305793440084505690132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892553)) (node (node (lf 1695889) (lf 1026904285038542872) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 134703328296992) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 891809487940616224) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 86321931657349) (lf 900818889574252596) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 134706147213400) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 855780692129726512) (lf 14698569875) (lf 14698569875)) (lf 3277077)) (node (node (lf 18143888187405) (lf 8486457146985404858440) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1071931485487562760) (lf 1564735) (lf 1564735)) (lf 1008928926708908190) (lf 3318163))) (node (node (node (lf 1122313) (lf 1035951068658057312) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 1103466580496564236) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 999881586956828694) (lf 15503777987) (lf 15503777987)) (lf 1957999)) (node (node (lf 2214731785) (lf 900805694495195164) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 1103475378334548006) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 1071971067906097184) (lf 16040845519) (lf 16040845519)) (lf 16577781943)) (node (node (lf 1237015) (lf 98964100431924) (lf 1237015) (lf 1237015)) (node (lf 3557179412) (lf 6493929528659879837704) (lf 3557179412) (lf 3557179412)) (node (lf 14966907031) (lf 108863999901766) (lf 14966907031) (lf 14966907031)) (lf 3195173)) (node (node (lf 2080595991) (lf 1080973869785677896) (lf 2080595991) (lf 2080595991)) (node (lf 4362584096) (lf 8781316788803793485836) (lf 4362584096) (lf 4362584096)) (lf 6913040483) (lf 1008889888475185176)))) (node (node (node (node (lf 1204357) (lf 94566053412871) (lf 1204357) (lf 1204357)) (node (lf 53330676293657) (lf 1026937270387376212) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 7674638245168773726220) (lf 14161600707) (lf 14161600707)) (lf 15369543845)) (node (node (lf 9887797112474236461060) (lf 7822194189957278826520) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450151) (lf 1103496267847827476) (lf 1450151) (lf 1450151)) (node (lf 114912455614601) (lf 8191246163922941165590) (lf 114912455614601) (lf 114912455614601)) (lf 62129789599792)) (node (node (lf 10403094675) (lf 900814491527741484) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 1103490772168654896) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579145) (lf 855785095410728998) (lf 132505178579145) (lf 132505178579145)) (lf 3187075)) (node (node (lf 48929945329673) (lf 1008906380142968886) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091735) (lf 738665111585325064) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210304249880) (lf 999913472794493008) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 100064618807350) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 1035951067651424352) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 828747003763834900) (lf 117111747289283) (lf 117111747289283)) (lf 131407143526567)) (node (node (lf 253969) (lf 8265042148516679974936) (lf 253969) (lf 253969)) (node (lf 1342097980676988962) (lf 134700509429786) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 5167947789) (lf 7674737332057157451802) (lf 5167947789) (lf 5167947789)) (lf 974931)) (node (node (lf 46732801155093) (lf 7527091336166825705524) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 1103490773510832196) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 8781587019075087368230) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 10671595675) (lf 1026926276210622528) (lf 10671595675) (lf 10671595675)) (node (lf 12416622745) (lf 1071957875511640072) (lf 12416622745) (lf 12416622745)) (lf 6510338127) (lf 3211601))) (node (node (node (lf 11074183301) (lf 109960491892808) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 1103473177297993736) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172895966150788) (lf 8191246162823429537812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974473)) (node (node (lf 1302663) (lf 1080947481506611224) (lf 1302663) (lf 1302663)) (node (lf 26391299260428) (lf 134705073340448) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449747535) (lf 108863999754272) (lf 7449747535) (lf 7449747535)) (lf 1108019663920054450)) (node (node (lf 117108257235077) (lf 918833288083767348) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691405331) (lf 7305541231908302716936) (lf 3691405331) (lf 3691405331)) (node (lf 48384216547348) (lf 7674737344151785357360) (lf 48384216547348) (lf 48384216547348)) (lf 3277079)) (node (node (lf 17594132365324) (lf 8265123239698251857992) (lf 17594132365324) (lf 17594132365324)) (node (lf 4228309039) (lf 666609712812425228) (lf 4228309039) (lf 4228309039)) (lf 53332689952801) (lf 3252619))) (node (node (node (lf 9740205143286557491204) (lf 1080989263955099748) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 1103478675124649996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 7305658333195195957270) (lf 44535120453701) (lf 44535120453701)) (lf 7584211023)) (node (node (lf 5436088337) (lf 954848890963263516) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 1103489671985922086) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 7305658340891777351716) (lf 62128917192783) (lf 62128917192783)) (lf 8121139288)) (node (node (lf 10256632915856606773254) (lf 8265042165009354391606) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 7674521149379438624776) (lf 99517816152213) (lf 99517816152213)) (node (lf 122059885166742) (lf 122058139484248) (lf 122059885166742) (lf 122059885166742)) (lf 3211559)) (node (node (lf 6375596055) (lf 954875279242330188) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 7305586270103599759372) (lf 141300197744825) (lf 141300197744825)) (lf 7181459523) (lf 83572212711448)))) (node (node (node (node (lf 1204359) (lf 900818890580885556) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820312) (lf 1035944470581657684) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 46734143692867) (lf 101164465717260) (lf 46734143692867) (lf 46734143692867)) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 7822230218754297856024) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 134700240994326) (lf 11879620745) (lf 11879620745)) (node (lf 13490495625) (lf 1071939182068957206) (lf 13490495625) (lf 13490495625)) (lf 132507192107217)) (node (node (lf 12013723795) (lf 954857686116761644) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 1103512762401538096) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579089) (lf 101166210547750) (lf 132505178579089) (lf 132505178579089)) (lf 3260675)) (node (node (lf 101715094462613) (lf 100063612059702) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 7674593206973476683784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376087635) (lf 3260741))) (node (node (node (lf 2483134469) (lf 1008911876090232839) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 1035953266674679908) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 81369766297620) (lf 125907840344261) (lf 125907840344261)) (lf 131407143297191)) (node (node (lf 385055) (lf 8043735262827291246616) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 1103490770692259866) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 101166210138144) (lf 114912724033677) (lf 114912724033677)) (lf 679987)) (node (node (lf 83417800140907063963435012) (lf 819754095341912116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686381) (lf 1103512763743715396) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 855777393594843178) (lf 1745107) (lf 1745107)) (lf 3162383)) (node (node (lf 14698127515) (lf 1080969471739166784) (lf 14698127515) (lf 14698127515)) (node (lf 12819259547) (lf 8191210127429340741640) (lf 12819259547) (lf 12819259547)) (lf 12913153249393756454942) (lf 3342673))) (node (node (node (lf 73735) (lf 1008922873824018516) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 1103486371437723656) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027628456416746422278) (lf 828747003898052630) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 60480320978986)) (node (node (lf 1695903) (lf 8486313007608072929308) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 134702523777060) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 891817184522125344) (lf 6375989319) (lf 6375989319)) (lf 2023543)) (node (node (lf 117110136348821) (lf 954862085102796852) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 6051198663690790535176) (lf 12148170899) (lf 12148170899)) (node (lf 134154714497220) (lf 999895880608448560) (lf 134154714497220) (lf 134154714497220)) (lf 3195163)) (node (node (lf 10537353356) (lf 1008916274808094792) (lf 10537353356) (lf 10537353356)) (node (lf 12953575599) (lf 6493920523659648335884) (lf 12953575599) (lf 12953575599)) (lf 53332622835744) (lf 702645113813434392))) (node (node (node (lf 110511187435657) (lf 126451891093511) (lf 110511187435657) (lf 110511187435657)) (node (lf 88859811120685952352403462) (lf 1103496267310956556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 7305703369191469744150) (lf 44535120453641) (lf 44535120453641)) (lf 7449927759)) (node (node (lf 14026940557) (lf 8486529180390187106332) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 1103503965637296166) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 101166076330020) (lf 62128917192777) (lf 62128917192777)) (lf 2007277)) (node (node (lf 12282159251) (lf 918834387595395126) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 7305604282303086018568) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568218308758) (lf 891817185730150462) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326247)) (node (node (lf 14966579355) (lf 1026932873280389196) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231119024) (lf 7305604284502109274124) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15369789603) (lf 810733703893778460))))))
set_option maxRecDepth 524288 in
private def p35399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c623b7c7db0f351c863ed876e80231c84008471f8e3e004238dc71b00211c6638c80108e2b1c540084e8381de017c7414e1980c6386271ac11300c238d2773c1e71dcd37ae0458dea9bcf022c6f34db7820636da05ac087016902c604380b086ff1b741bf428d80d60a32162c08b0589158636d856088e701b4239418380d2060a042c067010902be04380ae815b021c05640b3810e02ca30cc6d90c31159636d85648abf1b6c2af45638db6158a1bec6dd06f90e0636e838086f71b741bd4dab811236aa0e2c08903893a160cf8e849ba31b746e84da180d63682777c3191cd13bb637586c09dd7199c3804ee983320872741ce8300e13b9e08681c9036101e62ec848900f13b9625f852c9dc716dc3824e5d81e23972770c66b05d1391617b80f507d60caa3c1ce450f053b7e33584c49dbb173c76dc5470b5d1e563e787948f671e5c3d94ed98a2e13123aec7d90eb93b5e07582cf007e025276ac10b030e05c2769c02d08ad3b4604481ff1d813b3e235857a9b73013c6dc4ecd8dd21b02765c3130d19168e2d186c09d93393c13cc06304f124be033892e8e8b1b9c38240c58e8a0312763c063070a38fa762c1051d8713940714ec1820a139c07148df91be026275fc33901c51d3e3e9874e9d7b0fac10d4ebb8f461c9a71fce3f0189386617d8e189d6b1e943d8c7db0f611e9e045830701c51cfe02f80c50e7e1f643938075000a39da1a2c34501c51d0e062873f0e861f643eb87270f4e3ad422f4eb980d60c240714eb7890a140a03cc0791cca088a75ac00700e93ace1c28e249d630e1438e4eaf8cb61b02756c03501313aae39587849d4f134402f840d1d4d3aa602f8ea788fe1182752c7b50a091d263a480c49d47031439f87d90e4e01d2750c05f031a05ca2bec5d70af93a7e39587b89d3b1cfc0624e779c3609e23bece770ef93a4e02f8e929d371cac3c74e99831a3a5e0778e9580be01e2749c03900e13a460c680ef05ea3892747c05f1c713a361f583309c97175c2844e2580be392c3e7877d04ee002c0028e249c97017c39787591c9538fe71f827c9d17017c0c681749c57031471582229d13390c3b04e2f8022031471787188f0f1f3c3c3479d8fae1e72743c23305d53a1608a8e668f5b1e5c3d648df91be03123a0c741018915f606285090afa1cfa741ce6504353a0602f80e7012a01cc73fc72b0e6d39f672187689cf71efc3cb873c9cf31e1c73bc7cf0e7538363708e0c9cb3021c07e82e11cb11c8e39187be9ceb14dc2c585568e8f1d1c0624e73854a0bba738c2ab073d39be04681e29cdb0c6427486a30d111d2e3a587db0e5139ae29b86c09cd313a4071477581f61dd2733c06904020e5c0c147818fb21e023bcc7d70ef139963b4872b8fae1caa72ec0631cb9398e0c6821a8e3b018438e47559b5a26f238ec0c50e861c743aa81769cc30a941744e5f8f0639141964e5d806e01c272dcdad12611cd63ed87349c2b38541964e5980a602b272bc7db0f0538fe71f87789c9b018c726492b8ce624aa71ec1e7039623fe062809711bf1cfc3ec873291b303ac167832c8eeb021c02480ac8e4b236446f824b11fd1c8e06287250e911c5e3ba877d0e2e1c8c39387ab1c7939563a180c49c7b38f403a4e53818a11843a18e518fae1e9a727c77d0f9e1eaa726c23104f124be2508084925724ac33c892e9c9701c400181709c9302541958e478e6a39163ed878c9c8339040624e438fae1d52720c7551c7f1f5c3a147938e461e4a71ec00708c11d463ec87509c5301847144e3b80c200e4077818d1c7301c4709c0c51c261c9a3b1c7d30ec538de24784529c4338843ba4e3583de05c2719c7d90ee91d7e3ed875e8f471f643d14e31818a1d7c717c7db0e8138b63b2821c9c57384c3b24e298226389e06287430e3a1d540b947578eae1f4c3bd4e2582e201c4711c7511c431f643934e1f8fb61d2a70ec7230ef9386e3be80c50e461d1a70cc23104ed385e1958e15818a1e2c709c7d90e7d384637387069c1f09a46ee4e0d8b1a1bca705c6db087a157a11ec23b047a1b5a704c07d0355381e35f85a49c0b05f41d14e038dc61bca700c6e10e1137fe36e835906f937f611a80309bf714dc2d24df98dd21c226fbc21707dd37d636d853f02a615826f9c12906dd37c610a83ee9bdf1b6c1ad815906f937b61e383c906ce0b1234ec69d0e0137ae1208313058937a605081de9bcf0c3c16245338cce111c26245298a52033c2994de58dd20f441c54de3984a0b3c6aa4de1878e0f2c045823306220b126efc56f0ace049a6eec6dd07660dea6edc11502c5376603686ed08e5375e3e987569bab11cc6e9c6270c621b5a6e8c35b06f508de06a80db006108d611a82370dad373e27780e29b9b1b2c36885789b9713442834dc98b6a177a3e5c7d90f95371e27385309b8b140c3d1857d8fb21ed22bbc57d0d9a15da6e1c5e30e01370638887009b7f15e42bb86ed1b7b1394036848f082211ca6dbc4e51b6d36ee27385ce9b73019c081849d010936de24b853084bf15242a586d50d8e0dec138825f006136d637286f78b221bda6d9c6c71b6319ac3804daf8b76137438245118a22148c0714dad8dc21bd26d5c125038936a637286f69b4f150c2a280309b4b1ae41b64da3864a1a6a6d0c239061e0a326cfc32505a1367627d84ff13f9) (ReplayFast.packedGroup 6 0x12ba844c4130a7e115c3238450a10f018c11487149ef310447bc508589ba103430f8466a107187c232508189b61f3a83fc30103f2395283ec553096627c283dc229049941e61da907782aa0e0283ac05120e703f416d80b0809b013404250718852184220cc5490ada106436b439180d20e427dec53f1f7941be2f8860ea0db016c7a5506ba096038c04483caa0d312d42598be4a0cf40641e55065864a0fb234bc3250d2d418e20684d9090241867d4845ea0bf2fac0c88bd28f93166c3e48730872301b42bb438987121ae41c8505d85920ada72fc65d1cbd416e01a9059896a025a82bc5a10955415624484851921414e02b8168a0a3197425641b183de044c0d85037807e40da827cf010e6d413673f80949e430114790504b81160c44071504981e201c2823c5530b2d1d2e24385530e9601ca822c10b02262f52821c30b07cd1d2e3a581409c4f01847134eab9d560ada820c2cb207f08c415b503d80b600c281dc6010dde1b5a3c1c2f306561e0c15b503985e608ac16482b8a06f12d416780991c8e0cb281ac691066139060f48e4102e940ce32f9031879e40be15983c4a05b1ad4382502b81fa02c2814c3dd204f0d841e250258b7619ec38250238bde1832810c33b0809407e0a8837ca03b09841bd416d82b20ed41be416782da005c0b3501b8ce61c1a80cc31107cd405e2a0855ea02b17b42f484051ebe1002809c6690e0140462c0855a88b3092c16a444f889e006c22c500f81fe02c2806c34f06d9402e3698618a01316d42ee50078a821582802c35b0795400e2a08562a0030d6c1bf4fff8156078a7fec1bf03c10e8637883a09ff7160c3794ff984d20e027fbc7110bc93fd638687009fe71c3429085ec871b0d3c1e8838c9fe314fc2b04fef888e18627f6c6f102fa0e827f5c3cf078d3fa620e855e9fcf1bc40be85789fcb06fc2d54fe38e1e0d242024eeb8db23baa7f0c70f0e013f7e2ab86b70de53f760ae85629fb717fc2fe80309fb313c42ed4fd78a8216a27eac1bf0a8e16aa1a2c33706893f4e0af837e9fa3054c2b04fcf864a0b4a7e6c13b03a93f2e1dc84049f931b6c3804fc784660b127e2c3b31ba13f0e19d83fe9f8308540e94fbf89ce149c0714fbd82be15827ddc0631f73394472a4fb789ba1f3a7dacde901c6021c0ef4fb380aa02ba7d8c7350f49305e07980e701e2305a7d7c4611f5b3aec03a4795839e02521edc2f707d61d1c3ca83da9f5703ac25b804111bd3ea675d80729aa33e9c6ac84871aa13e9e23d84811aa93e9602480ae9f47172c7d0c5470b513e7e33584ca8b4f169c6d54f9d819e03343444f4d812a3d3410e4f9b83f63e660cf81829f2f1b5c11a80310bfa09ca7cac3eb03d63a0a0b8c1f5070a05c27c9c5470b8216a27c8c1ad03053e3e07680410972026272fc2c90456397a7c6c0e10a593e2e05581de9f1300e403a463b8c6a18ec36b4f878c0a1b5a7c2c30b06953e0e20c84170dad3e063d6845e9eff13942394f0f8a7e157a171c2e31e1d3df61148e931c4209da7bdc35906f53de624884729eef13543e74f7580d208040714f7380e63dc673f80969edf1efc2844f6d8406060a716c7511c591aae35886ab0e013dae0738f69806a01c27b3c2ff1ca93d961f38f6386c20f2a7b0c3e101c53d7e18582051d813d7633187009eb708146e74f5982ca05b408c837a9eaf14fc7054f558bb2140a7a9c40908bd3bbe10080691ddd3d4630d84729e9f087404b8f4d8e6a1d9a7a5cef508a93d262778f1e9b9f0c646e74f478e9a1cda7a2ce951d3e140a7a1c4890bb23a547a0ce65043939e607a81cf007a39e279fc4b9012d39e61658e789e7b114422a866709913cee39387511e113ce62ec821c9e6f05cc6eb871e9e6b13942954f338d5a1aa43804f3185ca1c02797c3f70e013cb601784529e57122474a4f29800e117a73ec5d5043a39f40b94f278f9e38b2752c7cf1d493c9601582729e47052412b80309e43154c0a04f1f86321a2a78ec2c701613c6e2b58dd49de33bc474a4f19846a09ca78bc72b00e93c5620884729e271b741dd4f1188121182787c4c101613c361008f0b822a060a784c1ef022605ca72fc2f31cbe0ae2783c41109221152782c7b50a053c0e30b84549e031cac0384eff81fe12fc0584efd8822115277dc0711df31c9c3a887d49cf3025473c82b89def390c0b94ef5882a104c36b4e3580e2388c71a4ef386320f9a778c7270ea205ca724c0eb007e0b3c7244ed58a6e10942aa4ec5831a38d275bc6f107493aa6378839e9d430b1c25880b09d3b393c2304e91822605da03cc05f00f139de0318e769c7f018c71f4e3d81d238f26eac06d1ba91c5e03287169c7707a471d4e8d81e63ada725c4d51c951f6e17b8e8c8fb307a476a47d780da3b123eac1e91d411f4e0f48e908fa3134c754407580be01d2038c05f00e101de02f807680e7017c039427780c609da231c06508c51186032846088bf019422f446780ca119a232c06508c909ee031827a84ff018c13f427d80c609f20bbc06102ed05ce030817282eb01840ba417180c205c238dc7d70e351f163eb87c48ee31f5c3b8474d8fae1d323e7c7d91d391c563ec87148f5f1f643d747978f2e1f423e4c7970f911efe3cb87be8f431e5c3d047c78f9e1f523b9c7cf0ee51e6e3e987c68ed71f4c3b547198fb6)) (q (ReplayFast.packedGroup 6 0x2dec279847501b603240368067179a2f1c531912ca28f17445bd84f301b6035c036806900ce16342c0858f10ca1ff46fa85770b9e401c5e685df17620ee48a34bcd89e62f342ef51598da21b2c2bd4bcd81b6032423a8b7b179a14c435690c722b2457c8b1c6db1e65457e00f8013213a05a28acc0db019211d45bd8bcd0a62432c8af91590b1a1604432515980d6019c5e78ba10c3e19348ac515f80d2019c0d58153077238348a3c805042a21125e6c4f301b60364035806714ca2e7c5e5858d22be220430f8bcd0d161a76350869c96f7451c24086f916f545063d88776a09f0c047594d09855635725bdd1470902413c279847501b603240358b7b0a6234d41528d09007208a41558d5d01e20bd48b187fd00e23df41dc83b10e4e45047198278a2c701a464c818d19d92dee8a3848108f613cc23a8023002619344408b7b22c6194c22a913f0dbe1c128b1cd8f2196364a5bdc48108ea01ac30f8afd16f634d28a3d14722c616342c0858f10ca1ff40ac913f10561bc485c8836a2c713cc23a80db019201b46ca8b43225945863268530a2bf16342c0886522bb1bb489f51598df222028a3c4f30bb616342c08ff110c9447601180130db61b6422a8a92a10b2f5c0f48bd296f7431c5bd504f80d2413c2c78c89031a336a827c4f308ea036c064806d00d601a403381ab0ffa16346b78c891a3e35cc66d81e90a6203bc35186af1af2352c270861f081a44742334f038046004c7814b7b8d5a1c02279c06d00ce2dec2798bb1091235ba7a3d04f012d32960e78f4697ff2ffc65281cd180d2ffe0e781c917fd2e96329845289e72e94244914709e530d60c68c349c8301b40348c69031230f26a3c06900ce0692280c6e10e0913ce5d2848509122dec279850108ea351c37c87fc9a8f01b401180131b1633ac6a38e4108a9351e034806d192a07a40358d310c2e341c74987270ea21f540ba8113070a38ec65c8d7f05f60f046a34e4180da01ac6988069192a036406b913f0de239041dc8bd187ce35fa5d2cb7b00da019c5d285d917112e965bd806700da2f225bdc4ff16f611f437c888a974708a488d4b7b8a0213e4279847d08fe456438786a116f62e8c035806717412e8e2ce8067179e2e0620690851d6a12aa5bdc0db01ae01ac034806700ba173c5d18b7b17a20c0c5d28b8103de1d245dfc7ad21092e9606d80d70b9e019c0358ba317a2187c0368069174a2efc8ae857f0de21bb4419515d80da01ac03486cd0da21b5432183a510652e9606b806700d62e8c5e8861f060603641e083e7174a0e0c118827f22461dda8acd15900ce11dc23f847d1789456e20684aa9c5307bc71451598046004c23a91590ca611528acc47522a63f22720c05d070a0c047205157903220ac125887aa2ab092c30851538046004c331861508a53d1e04b8f4702813ebe00780051f5d45461a790d4a29f1dbc394513180d2019c898514d8e4e1e8c22f4fb19f62025a8a5c0230026185422a5149826e156a8a3c06d00d211fc64a818d19d54516036806b00ce11f42448b9ca2873a6c196514181ae01b40348c991b2a0e1430f8d831de6366289bc0db01ae01b403491370b9d32f66398b97031a32f289fc06d00d244f629f857aa2771b9c89cc6750e0944de2a3857a987730ec0348067226b2ed40c78b70a26330c48988b6100d2019c899c18716e144c60348c311877019c5c14c31987606340c98c30987730ec0c48c64a18f036c06490c6a25f032406d912d9e6614c25dfc06900ce2dec1c28bbe90830f44420512b87a237e2894c1bf03b9200e0858e268fff1ffc401512786c20e92805d00b06f54496035806906b20e8a865c0db0192432a891ce57057b197415e51218e5a1ea423f911f88be001c0394e239c4605d288ec2f51f75446e17a8e768e2f1c5c13c51198da21b54121511786c20f1a88ac40908f2117a889c22922230c0c13c510f88c2030c13c510d8a063c5e78b87b8a217012407d8084a213369c2b15107846e11ca882c4ed08e5440e06780cd0d19440608681cd036543fe2d081b49d2307bc748427f85f609fa87ec0ab0cd6132287dc20d07dd43e61d68400a1ef027c0ef50f58046004c38685ed1fe6146c22948038fbe1fb409d87e28fff43d43ff8137100543d60998131104143ce29f90f18de21b5a877c42921db17c430550eb8de215e21d5c3ab1bfd43a60ef81dd00a202c2873c5ef0c15439604984baa1c71bc42ba50e186be05341bf50df8cd602ac1754ed3802e3b4a86ec3d107dd436e02a80b4a1b3343c32e8d2298fb31f468883851a91435e12582d0a1ab1bac2fa86c0a1a720b409d8806a1a313ec34950cf811216b2866c4ff0d25432e3518530a19313f42ed50c78d5214c2862c24b06e1430e28a85eca18310ac30550bf8cc21c0285ec5830df130de61d8c3703962f8285dc34f216942e61a7836ea16f0ee41d981629d9f1bb476750b582620dba7efc5831fbd42ce2c290b18a6e155a857c12903c142b629b8585026e155a855c5b30b49189631286d6a15317ec36b50a78dca1bd2852c5f10c19428e29884c8a14316d42d2509f81123b6a84ec6dd0e01426e043808903bd4266043808903c1425e18e8698a12b13c434d509380aa02c2848c6791c21423e11f82410dad423636b82410795422e1798746895f136420684671d6a) (q (ReplayFast.packedGroup 6 0xbd407c8e2703d22e22684c06700da01a45ba818b02522e240d281c90fbd341e033806d00d22dd40c5812919e306947f887ec90bf217c2c6886499d71d343b04ce5839e3d3a652c03d01d23292647c6d10ac52d5e37e80db019213045ab852c98b70e143e94c59831a31567a08070989f0b3c04c4c3b87f61c02615c7230a0d2f463a487970b7d2ef61148276977719d43104bb980da01a436886cb0afd2ebe33a8ba587a238425cbc48108f22eba5cac2150bc1117622e8b918b660e425b3c0f105ea2d8e3e78e270e4e000c03847e780da2e943f38481101311fc6b947e79ade122e2448d6c88bb2d9c3f3848b08fe1204404845d055635ca22ec47508f612045b1845d1722210c3804b91855635a2404c7e7091620245b34b7b846239da437c24b06e5202623a847b09022d8c22e880910dd2d8e62b8b3a9013120423d847501b60364064806b00d201740108701108632446968fa71e6603c417a8ce70a5a07a4258866b098213641628c251012350a437c48108f611fc23a8b491b1e1c048a9861518b2452a245cb670fce117424585ec89eb0bec726448b8fce01a403684f5192a33ac0c680ef1ade2dec2458d8b007601c4034806d192a33ac0f4818d01de01ac69880d901ae1cb43b5822307d20aac6ac87d307d60e0c5e8448b89ea13c420e848a89eb2d9c43787e708ba11d4036806900ce121c27a8d65035630ec5c8851b18b5210e06d80c9097a454c29644f58fce121c5b384f5108601b459b8f329087194c87a44f58fce121c5b3845d16f611d403684f519c6210c1558d50908701b40348c8f03d206340778b3700d634a406480db0a5a1f4c1c183851af6210c1f482230e021da4260872b1ed2308a421c06d00d634a417a8b370192036c29684b101b2035c02e80211de63634380866b09820b1461184dd1a82202601a8c5489eb032423a80db19ca14b222ec06d08ba13d440488430bc60aac6ad484380da0aac6ab84891ab113d623f848109ea178c6848d7289eb35dc1558d5e88bb1c3423a80db019201ac034805d01e213d423f847b0902210c5b18d771b22365c64e82a50a5a342c67884b1097e00e40f4845d18552d8e38880d901ae01a42f18ced19321f4c1c1838507ce360a421cd390bc634d227ac06d00d6202427a8d330bc62d8a404cd6f1ae212242f18d6c89eb13d417a880901e201b442182a51a0d210e0c88489108607d475948438e22036406b806d10860f9c70083b10ff913d617a880901e21c4406c80d700da13d45ca8ceb032212247be8383070a0f9c4214b9585ea38ea404c06d00d2325464b84890bc6324a27ac2f501e21c4406084f5172e2e544044b978e22036406b806d172e33ac0c88eb31efa210c1c183e6972f01b40348c68972b0bd4078871101b2035c036806907d6210c1f383830fa63df40cc8c94908735f42f18d80901336b442244f58e1a13d46d6888a8fcf2d9c036806900ce20245d28b9717922d8c5e38b75054a2e5411485ed0e221c341558b891752063c07b87e717720fac70d84f510852ee6033806d01b2035c5dc83b107cd2e5e5d2806717762f2c26982a5172e17b40358067174208a40348b7901b2035c02e871105562e345d681e901ee0bd470d8bbd07ce0e0c6274e1b85ea07a402e8385189f386c13b4bbb974a019c06c80d700d211f45bb85ed0e220aac5c58bab031e1f9c6d6884507d60ec41f38bba8fcf1f9c3fe83eb1c0130ee0118013189d2e96036806717622ed423e8bb2901301a40338809035630ec6d687fc90132024064847501b614b45c98ba4972303245c8511d859e38525d2d12d1e652e4e06484751723036c296802300262e925abc013201e2d56332870090132d9c1c8806900ce4474152912d10122de45c68b97178a07a402382ab175a03d45aa8dc288bb0bd411482cf11be026422e87370ef209e25aac06b00ce2e8417a806d179212c406c805d004219ac26082c516b21364893480996ce0e4488e912d054a178c06c806d00d2019c0108b5516ea2e240c782ab17521c0433584c1058a2d5c5c887e1076e20225aac06900ce11e45b98b8703d20aac5d380f51b86019c0358b9b05ea2e4c25880d900ba008433584c1058a2d5426c8b91007e237a896c06d00ce299c531847914c1449e5c888dea23b11d4672cc57097a2d9c405cdc30721202640483b12172202a5c8c2cb059e2e4262dc44718b3457432c4c578046004c36d86d908a9315616588de98a706fc88b4c5199c611fc6724c4f88aa1144333915e987b3d047494c398b0e1be2619c6f1224d2dae35c836e96cf2dec5b2cdad10e52d8e036806b1a624514697486f96c601b40338b6510de314c2448c5490df019c0368b6316ca315c23a886f18aa121c627806700da2d940348c3318aa06440d28c3d152a008c0098ff10b82114462884bf1872076c5b38be690df2dec23a80db019221cc298864d10de2dac2c38ff110bd2dae701887296c72d8c23d847516d6316488e912e98b3120423f8c5896d711d45b1847b090211fc5b54c5181b6035c064801f038a078c7998ee4979b192422a4b6b98b63fc462c911d0bc62f346284b6783961f7a5b1cb7b00ce2dac6a38067225a11f423c8b6716c6451c3f7859310e5451e0338a4d08ea3fc42f18bcca25b019c5b44bcda2961c025bdc0670ba22dec8a38b690ba2) (ReplayFast.packedGroup 6 0x38a67bc12906e533c60df8c7e99cb0d841cf4ce3822a005c0168ff108a909ee7d7827a999f38840384ccd832600dc7ca4cc986b60f1a661c40908c532ee07f80b2996f0b2472247179f5e1c5a197c7b90d220be472a85090a0a082c2588f1d065d32d627782050b9d09fe118827e9967015c0b54caf885641ba447c13b113a161c452488d911e22342c388929403408c30685f11401279633a867313c932b61e582d91bc13276378856f0745325e50f842b1405309e01a8c26992b019c07d8dce8eaf1d5c0ba4c9384520c0413b4c9181f63e92642c04b022a06740b24c7f8a8216aa63cc0ed09ae237a63bc6d71dea31ce301803098c71b843794c598e1e1aca62bc40b096612aa62ac62d220924be081892e98a308e46f34c2781ce41340384c23823a399a5aac70d16a9304e01b90488d0f04541c98f988d0b1a14070868696ef19d43834b739d1206d242fc2db1087015405647e79ca2117a3ecc04f093e02123bec6e30de911761a786c082e3187c888405d81b60324035806908ea11740b8805d0fce217c240803708f611fc63c8c9119321f641558bf91902039c421852b219612c464f861f054a31cc627877d2225210e03487e702e2117442f848108ea11fc64c847b1922210c5588b911b86327242fc06900ce04a423a8b7908fa11e45bb8b731086217c1c8806900ce293c6e1480b839e202a5ffc6ed0cb12e5e01e8ce4972704a47f84b898d8e1b0c2bf4b5383d22d4a5b8c2b70f0e422a3eccc570fb121ce29b85548fcf21cc3f3845d03122dc2439c7e702e2120437c47e78fce11740c5887316e3019c0948069034a1ff2439c7e700ce11740c5812900d2161c678485f9fe2217c2c0858710e51f9e0b884d90fce019c22e8b8d00ba07a403580671742042c1558bad05ea2d4e07a8e268fcf019c22e81871719017622e806700ba1f9c0c4818b17691f9e0b8806900ce2dc42408c8880bb1f9c033805d02e22d4c5cb8bb496a72e4c258845d00ce017423a8a5d0fb22d4c01e806916e2042c5c181e916ea3bdc39b47d99086036c06484bf0a5609d67fa852c80bb017407780f1199a0174073817108f6120423a80db01921f9c357852d183e12fc6b4405d88ba00dc03887270ea21ca422e803702e21204035806900ba336c6448d1f0fb207a408584d9081a09d25bfc1e9021605ca13ac2750e312d5e0fb817284eb09d43e74771859e08a417a8e4910160fa439b87710ef241ec13b836b07060eea405c2cf012913ce19283f282e301b42798cd702e20aac66747ef83ea413a0b8c45d00da01a42798c69021601ac6618cd702521fbc7208e5d05ea1c9c3c0875102e2337c4058b57180e2ffc1e0904119912d5e22e87ef09e601b466b880b038e01a4634810b025239040358cc31cba1c9c3a881710e5e1e4c17a80f10192004c05682c707de0caa405c06d00d231a408581291c8201ac6618e5d0e4e1d440b88cdf0e521c8470f873501e200dc23a81410aa2202c6748b5719c6107c152908719752d5e03680230026114425884bf012e301a405c06b00da330c07884750192008c00984f1090a3144781845108aa32ec25886070452025c1288c07058e0b240568cc907820772279c7ef00da01a44058b7f16ae13cc0f48c9309123252279c7ef08ba064c036806b00d213cc6978c931aae042c62c44f38fde11740c980ef006e13cc62a4b5796fe1fbc077845d006e01b40348b8909e60aac5ab8c8489e717442794b8990161fbc22e806900da324c085819301de00dc77d4b7f90161fbc22e819301de0324036806b00d2004c0e381cf03922dfc6978c93184e32dc0f480ad058e2e2472c82db1a0a3514749822905f63aaa5c4c06900da324c0358d2f1aae308c72e8eb30e4e35f43c083c1207e35125bfc45d039e071c3f7819301de01b4064806b00d201740098b8916fe321463b8bf7015a0b1c1558c7f1846134472e87270e5e1f3c3c98ba9840e0caa5bfc1c708ba1fbc2428b89039e01b4064806b00262ea468d8c131a5202bc05682ab0986344c2688c6316fe0f0467b8d2505ee38ea631c2ab1cc12ea622e87ef17522e2262ccef91cb92ea640587ef08ba2ea415587e69753308c2688ba8984701b417a830105f635341e08d3a975307a40c980ef006e017471c4b898392064c077806d00d601a402e8cad1966318c0f482ab09a232bc72e82f51c252d5e0f48c58955b07a40778c5890172e240f4806900da07b464b8aad0fde11740c98067025211d45d48dc3101606945ab81e30fbd2ea6034806d155a11d48974b898fde11745c48ba901b6032423a8531032601b4034805d1e662ab435786a3162e2d1c26e8b669753036c06484750a6201b40358af91e652e263f7845d032603bc01b8b89173b3c043b44b898ba21fbc22e819301de0874405c06d08ba1fbc5c481cf08ea202c4218c23090e30a2405c06d14fa202a5c4c1c9038e035c064801f002602bc25f8b891f2607125c4c06d196a121c65c47ef80da019c22e8bb10fde2f22279c5d709e52dd60e78b7496ff032400982dd01592dd607480968fdf341c2c08b8900ce01b40348b75031604a406b801f034a34243f78b7f0aee17040e24b899a0e154403680670aa62f040348b750316042c5c4812903c52e2623a802300261144035806d00ce2e740348b75097e2f1c26882ab1752)))) (q (q (ReplayFast.packedGroup 6 0x22d4927c541219306fc2d749eb9492432450249d98db20d9c2ff86d6916b3c3c221844724c222d44f5924f24d249ac221926d09fa13e44ec526da4be28b2935c44713f149a62da84a724d2111c503524f8db219847f0924f13f2276c4d984f9238237d446551c18b1e4702927c5b50e8a129c50189a9249e44ac4bf49eb916a3c3c2218447083a49849358a2b088610742da926d13d612ec04681df03c606bc094926f9c3616924f5c4fd09f227aa936c447140949ae36c86611fc2281451589bd13da16d427c84bb0bbe023410b81e302a6235245acf0f0886111c930926b24da1be42c8858d1bea22d2819c5f50cf240cc708526d894e1be4458c5910b1a37d4458526b8dc21bcc45cc5910b1a37d445c52698ce61c1438586b524cf1adc1e7865f0b4a474e15991d2a4cb1bc4672526382a6078a865d0cb0b4947d629a86bf23e9498692b8f0f088e495292fc6730d2549768eb836ca4b704a477d52598cea1a4a817c361205d495e6d68a24a4ab3be4929c4a724a336b44fe524f8bf64812926c0dd040a37b2925cdad142549261648694a48f36b451652458d7a0db28dac3dd20521bc48da5243864a4712857c37105aa0234857524193a23834510523f879e445a91ec6750d2948ee33a9239864a1a5263bc03106ce31da8ddd02907ba46ea91bc2cf06e548d62da913aa46706bc8d0523180a202b28fad1f506dd2656125900d132948be2da8708a45b092c5c98372a457083c0e85229849633dc8035227948224c4912d1a5133d488e3768c76a3ef092c8fb5221849641ba90fc98f07a226ca90ec90f207e243290dc98f2433469449152178dde180c36b5215a172265a909c05101fa02b2908cc51078947461b091d1022e0f2a907c3cb078e0c44162520d8db6482e3318fe0a4131afc8fb5207888e3c3a8fcc5f10a7e47e2902c3611a99480e1a791f786e247dc3074fe98be2092c7f4860ea403016422951ff825242e28fec563083a41ba8fdc6ed0dad47e67f4860aa3ef10748fac1290ac547ce1b091f187c60f128f7c245214947b61a7836f0252401a8f5d0b9025215828f4c05b00ae158a8f3c1af1fd547961e883ec9f333e641624f018cca3c028f1c3e7078947861b083cca3bf193450f49c5885610a44e24f998bfe3e628eec5b50e89476e02d84548e8b19e43a251d9884a1604439519f8512467a8ebc34d078947562158554a3a706bc1e449918b0626428e8c361079645fc0e25185838a46141e451cf8a42179a8e6c13b239710ac8c551c987ca412a8e3cdad11ed47161f982d7039e0dca8e1c34907fd470610b85e0a37f1bbc1d150a98de242a28dec24b1dd146ee6288ce4a36b31448da4c59869231628dcd0b9133546de8778916a36b0eb467251b386260f128d8d0310e0d46be376846b0ae946b633c896ca3571bac37a51a9849642928d3c34f1d994696125900ca3471bb485451a186c20f741e3519f8dde33928cec24b195d466e10a90dca32f465c1b851998be243021f8c21507960f140d783cf1f820fc4046831d05d5465e35f8558a32b03fc0575193811a0bb28c8c24506d9463e2a781c30b55463609d918b9c3615628c4c3612075461e13282e8a30b07147b2518387a21c228c0c3d11c0145fe1b083e5078945f637086e7147d45ee38885e8a2f31c4c380517781be0f9a8bad17503893f762248fdca2eb045c2b051739b5a28ca8b8c4470abd45be02e8854a2db00b400d8168a2d70d3c1b851698a32038a8b3c549006145960948ffe9ceb04dc73a515f867e0bba8a5c6e907a21c1a8a3c41d21d945160db81dea25f06bc0ef512d8dda190a78ec70d1e39449e6d68904a243160c2c389dea22307ec886c11d038943fe1e78706a1eb2dac37a50f3a172267a865c1af078d428610a81d6a10f14dc2ac5083869a0f1a73cc33b1cf1279e339867913cd28d63398679146941fe018836920f7152c36b504d879e3802824cdad1441410651d85b5145540fe2da912aa06b04ec85c4ff9842a17727d7c5b51bf13a9607c8ea49f4f1c342f54fa58a6e42827cdc05705dd3e6611986189f230cec17749e593ca27aa7b4c65708a9110622084cc9e9f04ec2ab4f4d88963d0e13786189e831af41b74f3f920e04ec5114f238cea384278ec51b0bd53c061a18c589df709141b94ef99b5a28ea779c13b06dd3ba609d83729d5b16042c189e29d5716042c189ec9d1336b44b74e81885241ba73ec33b07f939e613282ee900301744004e6180ba212272ec21503a1393608b816a9c970cf41774de79bce174c2ec8ad69c83155c70dc6bf06dd379e56a85d71699373e2c08583129d365e2c1858511493646079910c9b1b03a47a64d8384063e426c0c2671e4535f60f68e7c9af703cc7a1407981e601e2405c0f510152e5e0748b9697771b9c5dd4d7781e644826b8c42721cd359607c90349abf018c83f4d5b81de3ba26abc2f31cf132560438c94989f00fc6274d5183e643fa6a6c6db21e5351601c907a9a8713848414d4181da3cfa3cac03d0f2934ee07b8e4a8fb703d43ed4d39806a3a0262bc4d118ad217e07e885e96eb00f45ba4d33840a3bca698c11d1f3534be1d98ff885c703fc1714d2981ce3ab2692c35b07890eae0a883aa8b4f07fc2d34d1380a609ca685c64d0cae11ca684c61f0e2d341e0df85ab0daa0f2a682c4ef0626) (ReplayFast.packedGroup 6 0x7740ef825980a205a2047c259011e06fc84f835b199209c46f0920f1ba200bc49a8eeb07ee284249ac08f06b606fc66483cb0622483c5048fd5126a4a441f34a11837e1b648334a09837e0f8487480cf1dba3f524fdc58f13a927ce06f852a93e306bc85549eb8aae04a41d4837c93bf0edc80f408f8caa023a4ebc35b1c1d25861da901e904b16144b0408f811e0d6c70788249393152436b49c1835e3e924d5c9ab1f49209694b8824935706bc4c6c3cf199125f6439893b883a1312412c825127625f45088a09094e27ca4bec93b131a25f451d89fb13be448476a498d93ae30e4512497d927625f42538c3913f924ee412808f131a24ec92089c1094e38344fb498d931a3aac4d586f9145526ae75586f913da4764502498d811e26ac1ad8271131a16044e486f913f127262c084250df24a1c36c886b22a2155429a90330dae1bb451449ab811e16d44d5858123b21be44d485dd042e44ac45e83ab12fd26ae25390bd138d24ee50689ab139227c42c68da912760eac4c049c1894e27024c6d0bd13b525f64ef84a71385258e339869692c3085c2ee495586b64a1c018927d01b20f9c692427182b609c41bf494980aa078249dc9c9117e13e48e049398ce6452a49bc3cb20320f1a41ac323063e0312252c30707890f6e19286730d290c9e2c185dc84b30964412808f0ca606fc49b91a11faa16cc6d68939037e24ec4a48955250625fc41a890d09fa19cc2ef870b0d3207ac19384a507b525564d08df9079e0f1c4a8c6d50b5d252652489eb22763aac3238a44927728845119283131524e651d8a3d2506265a49bc259011e3f540df9291126e43a406380cd07ce37b249bc1bf06c2483c49ac5470de2276238ac3610de20f2c62885a387623812047c655011d14ee38a8799085d14e61dc81ac827b085c1f9408f84b2023c4128947027a255c4a7895f1daa259209ec08f04b220944a48947027a24ec49b8ed51b5224d209ec08f104a25244a38da91271023e4a48259104a25444aa90bd0b46276c4c78a2b10d2248c4fc8581084a13e41a785550ab612ec2ed86bb0a7214ec09e808f09b616e41b68247059a1c6c32f867d1ca9168e7d285a323b2256625389ec8b4728144bf86e90b6a0d3c2d1865b0e0925564128951254a25542c391211386129c4eb49559b5225f44bb8ed5131925469258951139238345064951a3ba4a824a4c8251d6e251c12c895112aa0d844ac894912c9256629b8fa50aae254e0d7812903b925264a98949084a380c2aa927f12c525564aa894b1daa25824a8c82512a22564253895c9d6f09646d6882525463adc8d09265035e0ebc76192a51f4a27e44ed88cb084a452275bc82525460d84952929d18a23adc9078019005e0b0c2288f990cc2433429b81dd0252155c7558581094e271a75bc361035e0f047d289f91366276c27c91c1119605f475b529d86c20f2c1e281af079e3e944fc89db253a10942c090a90a6a1552952c9fd144a129c51d52a3941a4a86510929b894e27da932d02918a20f74932527f8a6a42a636c90a8a3bb1be42c689c11392129c4e851518bfe17f493950a388721862761d2a12525373e2c185870b1622da5bbc6e50dc6261a12cc65504b23b6c5bb4bb9835605a25bbd29704b22094225864916ee2ee420e843925360f3c0ee81291b5a421c94e4bb98cce1b647f090a30896427c30c927f1bc20a9415086d524da0ff41ef83e11d852dde3248dad23b9096612c844b8cce029c22584ca84b306fc36c8667252e3f844128bb904b22ddc20e843f0c9246d48a889470df225a44b2896f235a373c4a051519b5a47748a890cd0a6e155494f85811d560d3c86a89e8a19b28ac4ed8a2d0ce643328a8c997146e256c8a88a3aa3bb287c5098a0d23ba2882950c5850b1227825bbc6670c320a9415083fc84b31b6433392971fc2209412c841d087e19245bb4dcf8dd216d43824b7787ba0f3c0df8dcf1b5a4a7429b8555253e0f3c950858113de2ddc4f452a1879e28f451b8b778dd22dda94fc9970b0225ea94eca2b212228a26e7cdad1b9d096694b83df177206dc04486d90cce3f8430c865504b249fc93985491d871314265841b01423b0a5dcc1bb036e06fc04485ff0bfa08dc5dc9272a53311c4896509f8da617fc90749ada53226b2833cfd50a8e427c2e6929d0d9e1bc4833529d8dae44dc936529b878e0f2400e836724f9373e5109091143d256e51285371425251e4a3894f12d216044af494792b6373c2c6894692b7252c2c3895aa53316344d149839306161c4bb52979dd64a563298712a527233445d858111914a46068924ca147021c06380d521454a3e02e87e8803b022400e9276a51b49b41e2528b8042090c16180e2a4fb49f493952898112034406983e724ed4a1e0448027241d49fe06480db0a621312458c5ff04b21862412cfbd249e22c2411c825104649ca45ac08d097522c645a8f0f088e110c93d8df524fe1be4458858d250d22c64588956927736a449d49379b5224da93fd27f1142164c4a55287929a129c4a452858bea19c432f52838ce64a0637487049773173c5dc527f8df225a293ec0d9058949ee4b7927992ca129c4ab5277878e0f24045926ca4eb022404583c8a4e749b401892718376483a936c36706d200c2935c5ff048549a618382c4a4c30f146f586d6916b)) (q (ReplayFast.packedGroup 6 0x4a1c63186f1211a06bc2da8cf125421694628908f07821afc1d2806923ea0dbc77a81291d6e078a678c5b512de25144528217094e17744ab858f1eae253a631c2d50a7e231c45385b518c6282c125890f22562432631c94522562502505c37306da04a435e89afa2a2158a4d5c96f12824a0c2538971241a255a4c0c6bb2411231e16a88a7118e168c4b289231456092c4c091b5131d26062f8853f2405231e16a86db114e231c29f86f1211a06fc4b289231fd228aa463c8a7118e0b5429f86db079624dc84682b325221bb46788a291456255633c8ed4918f06fc96448c58b9a24da453c8c505aa42f445348c582be0df41d9815f06fe37840db837d24e2095c13383a912aa150c2b048ab84ae099c01848a785aa229c4b092d1115623146da8988915722ac45348bf8b22318a455d1ef1bb9229e2d182d50dc2229c50589af0b6a1c241e783d113120ea496748a78b460b5445383ab0df2164445f9267118e40cc32688c2914f1be42c888ab114e0f44370922f13010c8e1e792b885ab023c16a8a331436290419186d5069a0d844cd86e912b6289c29b8eaf24fd256e4cd8a411fca16cc3a29283147e1c563268a428647023c16a8a1b148228cc19189b70b46289c29b871512d649fc32d8fa5234e06bc8d0899a8e2b4b444d5899a8647286c520887d206628fc2d18a270b6a129c93f92a11f4a44ac4ff866f0ce631440d7899b14860f1c6f0920f0dde0f9433180190482190c2388f072516028426542d58646249c16a89690496429451d432385aa477c38a8323121224c42f8895b0daa0d8448690c9124614dc8d3495b8b46248c2da89c123420f1c966890c92a30ee47f14715a3be168c19189311036243c49185b5094e49fc48c866f0cf244ac7d2892d0dda24340d78361078e0f2c6f0920f07ca31441208de90c8611c494543238b46477c16a8323069a0d8491292c91f4a06bc29b85f10d8249fc374865d215e2502191d1df05aa168c191896f145642b48d28fa511aa267c0d787148647477c16a85a312b60c8c8ef82d50b4625440d78fa5235225924a8d1df05aa168c94383cb1bc2483c628895092b7129c657824b12c925462f883cb0566197c33783c7079e09048198de912a20f949458ed90b6a1c2436f86b9215e256c8d64ed9a53228a24adc4710c8525461e582b3259214dc2da81df2106023422c89408b4706fc76d4399837e25421c4c6f10b450c8e8d4895685ab1b7416a832307320e2451e920b25490e2651d8d81124d0c8e16a8a3b0be2249c1ad91df136a427c512895b254a40cc19189970b720914837841d0852278480c8a3d06af198c76c43558cc61332191c6e907a244ac8a586c1204a0fb41f785bd0cfa0d541ab832322360e247138187031e155a84fc35b037e37846e883a9213d0b568ef82d507324b44859890d1356248a859d1df05aa0e648598a2b133e26ae2da89ab1bf142ce8ef82d506b642cc7e289c11bc142ce8ef82d507323f1412286dd195e27e49058a2d1b0319cc95f48ff8a9218048fd439986b64ada16ad1df05aa0eac1cc88ff137a28ac94b88d491ff0d6c94390331b023e940d788fe9b031b744358a2907520dec1be8d8112fb152481d48ff9bc216e61d48dd087330d6c36e81bf199237846e883990a8e423216ad09f05aa487449142d5a3be427c1ad86dd05aa267c4c785f1094e4994933897f0cf226847d28663133a06bc6f0837f1e66192c0a88ec312f90b561ad82d5137a0f4495e42d5a13e071c94d8cc91a4a06bc15986e925960f4438490b31f4a16e42db824510d2452c16a82d120de32bc33e88fea5973e944d948ff81d6010447f529ba13e0f3c8f790b386b60dfc09481510dd242cc1f78709042e16d446550b3915e42cc4d9509f86b6427a8efc92123be4a6c4af91a5236a262a94dd1df14264b2c506929b13164b461ee83a7259f1bc4908529b8b6a1b7451092831446482c94d52cd879e37e2965c35b23be4ade0df8de11bb9477e50991df12be24848d48a20a3bf28841ad92b7141a499c511903323bd4ade1ad81bf19920f3c95b4e7b9cf6140a912d22512dd4b2690d8964a58f1ebc39952c58de61ad430652a788564a9a961c35b07964b061598ed4a57f429434a82c91da94af64de83ef042e277c46a4b7185e62dc2453c9df114d22ae4ef88aa930326046d4859113be22fa95dd1a912bd4ae61d49210a56f26c41f7821713be232249ecda912794ad62a98372a5670d3c958cb9306dd48461b0921119c949c60159270a55f029c0f150838dd237e436083cf21054ab62d98708a55719d468652a986d2483a792c0571e4940b6816865ea54f156c6578129048a0dfa951c21721b94a862da83c507960f3c0d78709253b1adc2d252978b6a209293fc5b5205a4992933c5b50be219cc38592670e0949f62c281371c8149962da870b1f4a197c8e9c3cf23a549362da9282a4833c3c8eec41d0c2145a609b8372a0330c9416b808d1b3e41bc32e841d20321a5a8a8c41d0c1d44863398ed4a19b1b7c38450af849642ba855cb6b0e114236846920ea13f06fc9438937249a16b2833c24b06da1af4306501989e2131a76ac5f10cbd3ade02a92729c1b067c0ee49798a1645a24a6c24b06d924564bc8915234a253261cc42910e5284609b90b8941310ac43949358af215ec27585ce87ef) (q (ReplayFast.packedGroup 6 0x3434498896f1492291412592aa9a1b343493c90af0496129c4914fdd85aa2622705c021209524ae7f18357011e24ac29f88c50abe10748599279243641bc25390ae925742cc36d8e0b250e49c47f8853f1bea3d5c0ae855f077645bc4f5841d244641bc342824b125635e2705c6d50abe382c7ee843722de4a2493650f99e1e12f42f650cd819a032c1f350cb925a092c4b648c7a50e231a859d2251261343667c865d1a1942be48c824b12ad420e2598d90a04b144c293906aa033489c4b74fe39f7a0d5a76cc021058930e60478a098e220f7487c490b87663f8a1abc6f906ad233e455837a86af023c1ab86c906b6233c3868f5d20323b64812890b140a2824515490b92163fcc61c48238856208a812c9571412259280cc08f124228844fb895f1fe6275421392209cdf04a47374ed98e1a06fc8748ecd8a4e17b2485c923233a27e2467c35706c20d6c1a688cf0732167c93d921b0a6e21cc2158a0512fe17c4766459f9442262c5118a0d0be23b342cf9282919f023c462836106b61b244678ed9243614dc439841d0852155c09481dd03c606bc2d285b320321bf42628515122e27bc6c0890aa0331c0426085ea9db325bc4f5c9711b022422467c92112be46944c548139e6617b21abc08f06ae231446789eb145614dc4094e8181c60f7c20149eb86ae233c04788c51d02023c46289eb1873282461c89c69d0327ac50490330c9e280a4f5c92313f232bc12592a712c9233e1ab808f13ee288446284a7141923162e08fd486af023c1ab85a3118a233c1ab85a3011e37cc4f5851512ce14dc8778e809d6f24cc12589709d0317c44a791a7236a25ea6f9d2bb1241233e1ab85a3011e233c462ca21145627ac28a88c4919f0d5c36e920b124a023c2d189670a6e1c4484e89eb0982233c0f149eb92ba023a4b3c95d0a2a27aa4aec7110bd92496492892086af023c2d1891f06ae28ac439841d085227b428a895c86af247c2d1808f12ce1c34331909d1be63a04439841d08520d5c48b4e818b46247c4b3808f0cc61c3484e8df310e646a420e842906ae253a6f9c92312ca092c6f98e8113b537ce7f9808e92cf247c4b38de3a1de245c819864f1259259e2d1891f12ce3604678d1a912e1285e48f85a3011e2594516824b20e2276c28a832512ca092c50b808d05ad285e04789898bda1bf42644967a4e24a1c04786dd12ce243c40c89330ce643bc96189170a2a265437883a906fa26241bd4995a29624324b3c08f12ce13c428a899513d614dc2aa842912c627ba4f5d0ef13b5265687789a692cf259c435853713d521ae37886dd24e24a1c43583a906fa0dec6f089899156076477a84c692cf023c49f85370aaa10744aec4c512b71bf42f6493fa43e263c51686e9203524f66c089be923f023c4908a21123e146c492cd811445247e047891f14461c342f6491f9242360451049159bc6340a120d287078e483c1e5839504824a2a485c55508522452467c1290aad231661c89ec917306dc94848a787a24192450d287011e06fc9078de90042038c2e18fd4904710a44e348139442475450247f58ce24afa16ac51d0a1a038a047c7f5011e45cc3fa808f05aa290440985830b22285c6fa88ce9027023c3fa82d50df22902408c5f50cbd0b566d6808f0fea0b5440888130daa0d844cd8823144e16d425389ff241a4a0c52148238fea023c4ad481390221fd404782d50b46289c2da84a713fe48349508a43056619cc81648118fea023c4db881106c2266c37483d1073248bc51348118fea023c4db82d50db621ec43e9271118a289c2da84a713fe40cc895853f147e40644cd47f78ac247fc4cd47f58fea229c1ad87f712ce24941b089948fef1fd4453836906ce1b5484187f7117215842af815302ba107441192211022204c44c80310b2610d44894823a106229c36a88b90ac205740a9855f0fee1fd41ad83671142208c2c98435129522e645c90831be6229a45cc8a706b61fd43fb836112791fde3fa88a706b625a436a9083124e0d3475b47f5914e0da41b386d519e2247c48585610abe054c0ae893f1172164421a87f50fee49b249fc889110e2354018858f086a27b2485c8a719e224fc4ae8361069a0db4125890a92bb24fc6788931123e229c36a8db4927f33c4453835b127e25ba48fccf1114e0d841ad82d5204a160c4ae8989234a247a49fc3611b5224fa678cdad19e137ce1a686d51be61582678d0b3215e33c416a88a706c20d3436a8eb7121a3b6449150b3914e0d6c857896519e20b5493d920d24ce25c2857c399114d3ade2f891f699e30b54453834d0daa33c41b78129228e158a678c8a705aa0e646fa835b19e22592453cdad1d6e229c493922d210531ce37686d70c031804639509f879e432a841cdad05a9409637c82d4a0333f748c492170061231636d8541037e423437888c49fd306fc1e34eb79b5a3ada76dc4370ac53ade4538969114e0b5451d815f06fe09142f889af8a7e26ba703c1af1c0d242e6d4890a98c71efc3b649ab875a46ea4c0c3ad0e1e470a453cdad114d231e81d921724e523160df88c51fa9229e45382d5118e318c8da86db0a7e16d44d58eb7035e3b6c12589810b493b6e498890d1db316d49418933241a129c48c4eb7878e42341e790cc935716d44d54db58496282a631c2d50a7e37d446386db114e) (ReplayFast.packedGroup 6 0x1bda8d6cb6500d2019c43291ad1a8e1ff42c28b68a35b01a4033801f002605a48cec3b9035545fe07781e904361da43958e4300e6000c0b951258de20ea489251738da61b2c1d151539daa091415982e8a2a319a46478618901700f44054d7789a635da6b2c2f91ac92dfe0c38b7ea26f02ac7cf4f4d8cd63d327f7c6671fdd32561028c94989f03ac627479581d21e52197c78f065d1dc607387709def062c77b50158e22405261ec0ef1879223e099888e9f7301847dc4e9d8c3e3a740b85133890a00ec039477b8ef61cb4038800504f141860c68d7708fe375c3ea800d0006418288dcff5011d43e691b83f286830d0419a80e2a1e3012c04250b380b21142676c4b319d942be15f83c88aaf14dc0998556a11b05f40d4507b81ba037c344504d810e132a80cc17f0af636042bc4fdd82fe0e8a7b2c98916cd049e36686cf024d0076044808b01a2034c7b2801c9f2f03ec0584f619f46038a4c1c75f0e5118f631e86d6923f260c48f4eff8236078276cc1e303be045c8294ec380b205a2740c031037649da67dc549083533e61b0893a93931bc44e44c31a2061aca5b0cc31170644cc5b04c198dda41ea60ac08901160f2a607c205078d167e2cf8d3d18320b3467d459f8b3e0b241678c148b3f303c1658cf8837b06f42cf4d418a8e43c2692cedd0b5927ce06589f298db01046a04c3f86b60df261ac1fb023a060a5b4cc6d187e30d45b44c6d971a2de40c98c6c971b061c0c48b8c8573197415c49839306163469248b98e1237e445c4e0b879e0e826f9d137072137a60ec81ac9bc70c643464d8189d611ca6bdc6e9071934c62a781bd0b5d06e60dc85aa9a4b25d44bb858312f5343637789890dad33c608581e91c4d31de20889f096cf1bc483d4a17829200c24fdc9130b0624424f8c35d06be00c24c4c3631311277e02a8efe935b245c49385811241269606f847293130d94018496f89ce14aa4b3c967116616444e549678b16160c45b496380c62d9a4b0c1991af5250e761929313f6284a49fc571034924f66d380310296158249dc6f11c0924960a88380923f4a7c4c548c7918e269c4d885811369231e4d685870b06269245cc6e71339228608c811b0dad21ae27d869a864713e4191459f8a9e16aa191c4250b02363a120c3df1ec102860508c390142090404787110bd222e42d985ed0a1a147484d904d0806100419186d50d921b3c38084c103be078c698857b06721f5a191c403078a0c1c76c87a68483023c1ab80a10e2217b428a8f9704820c8c510893112de382c4f6432386b625847404241811e028438885e9118a17b428d88b90b66143428e8f9704820c8c1a686c90b3e1c044b384c10a6e077c0d785a48647023c46289df1be606bc6fd89668483023c1ab80a10e2217b428d851509e23e5c1ad8961124a497c7ee40a1811e41c449f80a10db60d84943808f1fe214fc3788d4d02ba157c846913f118e10dc68640a18482396c6d682411492023c1ab893f04820284510832306c24a1c192888712de092c6cf82d7056602348bf8c768647250c12592b50c2109066d6893f06c209046f189208483247c1ab893f01420904435893d19e214dc1b0808f064a0c8c278896290d7285c4d9424186c2023c0df82411bd20f2c90783c70a1a00848e4432387da0f3c1e389f10bcd09060df83cb241e406416188a081430d84943808f0756090449888191266248444d86730b12245c28a89890bce028445c85c701c60f8c9608d248483090404783ab0646288452489bd11aa28ac2c4853713da1454857432387560c8c48f893b1fba19cc43584f10d2d21ae120808f06c2262443585e7014216cc45c85c71bf606bc4ef493b934e1624457424186c2023c0df90b3199237a46f0850d07ca09041bd4323811e145485983ab0de2247c6c089bf11ae28b429b893b06460fba859c361037e332480c83e3114142be279893b832a430c2ac86fd127524fe047893f20e31c344f5c51b0bd924fe6d6893e932b26542c3858b112926564888593112d24fe49f90b3132a42cc4f591a51b02268280cc08f2522179a7f9c6e907a21c247f1c5b30bd1382e125907093bf0f1c9078e0b079524fe7de893f123e277c8db893093bf277c4cf8a49114e26f24efc35b06ae3ef449f891f13be36047eec9ef0b12235a740ca2111aa16244f6493f9f7a0d6c04785150bce247c2d988b9126e24fc4cf912b137924fe0d788c5127d265648789330ce6265249fcdfb127d1a7e7e38d2486af023c1ab86db0d3e1c443808fdd0cda023c36d87110e02426c29f8ff30bda17a42af85130a4e1aac45c91531d013f761ab869f1f2f023c36d871121f21c027aec57b1eda15d2686c605036e07648478c77a3e23f7234fc6f90d3d24ae20e8f0e8d3f3f8c1ab86db011e24ac3868f5d0d3e1b541b383610ac2157c0a9815d083a09cc1dd8cff215e432463b8931049625ba63bc4a712ca4884491469f86ae1b6c047892b0e1a3d747f8853f02ba157c34f86f11dea3fcc229469f9fc60d5c36d892b011e1c3429f855f083a37d493892870e020eec7f985e90bda336c8b788b90d3e36e47df81831af22ed417890191912137471d906e92573f8c1ab86db011e24ac1b0928724e23fc429f88c50de235340ae855f211a44fc77a8c770c0a06dc0ec8f970d0a423c1e283e31fba))))) (q (q (q (ReplayFast.packedGroup 6 0xdc03b92ff8e4e1cbc3d187931b0e2c5c55f8e4507822cc297eca5714aa298c37b868b14d5371697d84b11b22296c5328a63257217642698dc51b0d364601b80770e4e1e8c6c38b410bb213446c852fb95a2294c01b907d80ee2b0e9788726956f04a40d284750dfe124424a856f098a071c36385a922222adc0e492f514a22b045618abd006e13548414ab78d8e16a436d8ad7159e2adc56985a120f94bd62ea85d916952dde25f8fb28e4b061423a8083025206b41d88725006e01dc396879b0e521cd439387a303c60694363864f054a0aac97a81cd03f644342d4856f16ee4bec0e792f79b0e2b425bbc4750db6154c5bb52f5806e11d497a85531b5a166297ad2f525f6039c97b52fb88ea29ec24892f99b0e29f297bc0971dae4bda97ac47515c6361c24892f4a5ef11d458a849b0922361c25a8b408e4b04a40f186d90dfe1b745298a4b0c9e0a9415581cf14aa0bbc52d8725059e1df446d52f594fa2b9476b8b16a5e74a2c0184fb181da361c25a8fb0a5e31e8c6c352ef892229825bbc59916ee1bd2899c0f322654bb639692eb8f3641ae6d6859a9c0b1b0c36389eb892a15d21c6c6570719277637d88678b9217a222cc6db0dba27544a7813b11e10e3696a8867071a277409486d90d921b7460a83c7078a0acc70285c90b8e170407182bf13d64ba42b7910d03c602345838dad13c6253c22c89169c0b1bec2f44867871a277443383b1259a1b0c36486c725aa3f9c70285c7062a41aa966c6fb040a17a2433c867071a1bec2f49237879e48da4f5c6d90df61b6c4f5844e960f2c1c59b8b2309020abc5304b0788f2121c59282af14c5219e1c689dd02521b6437d86db10ce45bc2f485ed1eb60814289851b1f7e412c22783150c9a4ba42b78b070aa61b6c4c585b325992c1e5838af7166e2cfc32e861f14890e360948657071a4ba60d282af034d0e3636d817d123e05bc36e89470dd225441c688c69d9b23f409d8a1293bb3b3432b89dc9d9b1bec76652e78dba1b6c4a386d9135a092c756ca1b1d5a28ca4eec6dd0db6251c094807d13ba247c4a888c7034a05bc6bd508d8b0e4b9a4eec3b1211927364ee8ead13994b9e2c68a0ea5cb013c77e52e38db21b6c77e52e18dba22942c4894ea5bf229412588d0a5bb1b6c36e895f119204c447b52db91ee04dc47052d98ade17a2869c17b034923d62c188f490cf04a436d86dd2132434c43352d78d92305296ac6c30d8e01a4036857aa5a7234c09b896ca5a3113c53052cf88e215da930c3c30b4e4982965c5f108b94b2618e860ca5870b041e54f2d80323cb295fc0f11d254af62428d549ecb3d940184c0f83fe303a637c1ef03ce07cc63752b981e24ae295dc35106dd4ae607a80f9171508862eb8220a56f017c07882f3018939261f582f71c9100860178027004200649464e9b9d363a4a95ac53f25571bc40be857a9f2f01247cb52a780a6403a952c53f1fcd4a667f880590abd3286339865e97fb13bc64445f3a53232845fe4423859e003c00387770e6a1c8462782510be6108c30552a1a07219c427a529f80a2403a94dc51b09894a660e78bfca52f0c0413e4d0989c23422949c0e700e94a460f580f70e9129be2da929d0e0907360e68ab7039e29ba0e6c1cd039229c2944c2ad08093a76270840908f23a725fecc0303922ff2943c23109c23a72650c1cd194144d601c807299130c6434447918ed61e42640d135033206346444b6f96de06640c68c8096df2dbc0c78baca4ff00ac0b1527b8052114a93cc03501292e765ce82248d9b07a40c686cca4e716740e24e9b9d360caa938c6690589499e17b8e2a98c307ac63052658ed6088a91bc5b31c0148b63b487c50b2d489e2068462a44b00d403952238196037c296521d802e4872910c75f0ecd1e0e11582c90f0548760168452a413061c5f05203845209e23d0c7a10e7936ee1018dba9e7303dc79c4ddb8096376a517c04b02d128565178a150b0628fa8ffcfbb08c247de0078e769eab11f47aa4ee38dfa0ba233bc6771dc5450e078914300e914162688504a3eb016c13951f193e200c40a2837c9bff057c6ff51df8da216ba44cc6d50d9e15e244bd1df1132160c44b51eb9242249c2c2889aa3bf16442c5891aa39316fc0d9875f0f99470e6d3855ea37709a47bd51b78a9615ea8a9cdad11f90e9e1d38dfe9ef70e9c7bd460d8be2454c30651ad878e1b241e4808b0e0219ac6f64ea380be3a8a8c0c6331ef145fe26f91149ee7022c18780e29b0f1364206845e9aff04340f381b2908b121c25b8f72907b17540f68d5a8e9700dc3a5482f881211e4410c5530859207627e85de864f03c403a40d9837e1b541e340d781ae0c9c5b280d90b06208440e883d0de23fc48ff882e9043036437886ed072216cc8c0877d106503661938845072216cc378912b106d035e1938821108a036c06c80d700da01ac37886ed22de20dc44083e707a235fc693861f1b0e195c34550bd81f20fca410c6df0de51bde27082291d391b36077821b1cca01ca193c3270d9a20ac37892b3106d1b3619386ed0de21b3437b877d23d620ca37bc77d104d0c9e5b28327105642f4410432796ca46b437b83910b660fa40348067003e004c8db81ab02d21fb4193858300ba31345da8c89027645fa8dbc3b9217a1fb2193c3270fd91bde5b291ad0dbe) (ReplayFast.packedGroup 6 0x1f636e85870b1601f444e407b8db61b7403d812f9b5a257a03dc07b00861b6c0978195032e2b2c1578a52839b092c811412f870e232203dc043025e01ec36d81cc80f701ec0218129032a065c0f1910b14a504be02186db025e07366d688c8825f1b6c32b864f026a04ac23a86d91b5a286c5118595143e218c3e1812f0e32439c2f78409177504be36c86db105e286a03dc043025e01ec1c6412f80861b6c36e81cd07fe04bc44f43878b1a22cc327838687ff010c0e6813b071b36b496e43878efa230a0e6c6db11262234327877d112104be03e888e821f0ce41ff407d8dba2294327877d114501ee36e858b026e04cc470404380860ee409481ad07721bec9444043825e043c03d804325c61b6c36c8455055e101c1c68659054e0a6c156861b15be2bcc5888b2504520bd426c82791c9e119a021c12f055e043c1c6812f00fa01ec0e686d90cb20a9c14d82ad15be010c30d80670d8a1b2437f8b2308f2120c5928b2715e62c44238846f1b6e14b4031822905ea277482682791c3a102c008810925e5073609781cd055e2c8a0e6c12f021e1b2436d855313aa0abc14d893b134504be0c28387071a043c0978725039a23b448880770e4e38cc3d183b10db21b6c32c8299054a0aac30d841b123a154c4ea89a3a14e25d248ec61b166e2bdc571862d123a480a488c48709122ce2476c10f070e1c940e6838d030a1b644768911090e1964319862d054a0aac30d8af7167e2b8c58a91131c42304a488c185070e0e34087812f00ee1cb43cd87271c6623b42728725039a1b6436d86ff0cb218cc31682a50556186c4e58af715e2154c4e989a30b2e0c942e8891093971b6c48e827904fa08a45718553214e275248ec30305ea2c7a476c10f070e1c940e6838d025e061436c8b0700ee1c9c3d18e330cb20a6415282ab0c36106c57c8ae5162e1166114843185ea09e220dccc308ca118c57b80c3001e09e20e6c38d025e106c36d86d9089e12fc258841d030a116424081cd08622b4453e872911d71cd45ba41cd8db61b6422784bf0252078c0d284b1030a1bec36384e50ade434c2f485a90a62443407281cd00e21ca439687350ed6025c538883d1505116636d86d9089e12fc09481e3034a12c40c286fb0dba1b1c03b84590e4e1ca43d18735123a15bc86985e90b52251c88688ed039a160c475491da5f22dd497b441b8db61b6422784b1030a106c48e84891b224bea48ec18508361b6c36c844f168212041558dc488371b6c36c844f0962061409486fb0dba4b8c02a81a50bda078c2b78947083623b42448ad314fe2d2c0f68b9691db272c09d88ec8e4b0e1c1c6810f025e0614392891c88631b6436d807700e2122424080e716822cdc2188a7c923b1b645918659123a2c94240907c923b186c971862d0c66015402d8b2d15e629e456f911301ce333a392c387021e1b6c2a9848715790e1e0878599070e2974530855314aa0e3436c86590c3604bc36d86ff05320aac52b8a5b00c60bd411482790eee1dfc39a87ad0e4a2afc2418a65187a292c17782cf189e109c48e4c3d89ca1bec07f853108161c6408592d9149d2afe36d8abd9b5a2752488c9110a6214a405182ee8e4b29845318b0719850e1e2cc8a55071a043c36c86590c361b6c22784b114ba0a641558a5714b60bd411482790eee1dfc39a87ad189e292c02a83871e0e298a2ccc2a514b90e1e36c86db070e11e423e8a6114ca10c625f844e870f1b6436d8cc308c629842038454825f1b6436d8033000a00dc01e8045008629845258a550cb2113c78382910542186c25f8a6314ae296c53284d905ea11f47648464821f04a404181ad054a043c01b804314a9043e0418185071a04a40d281ad25ae1c9414c82a505560e1c08784310b3211d497d812f0bb22d0483e8a64956f3aec03b412f810606141c68129034a06b496b872505320a941558387021e193c218859909461b6436d805508ea371422b84070df617b436e8dad142621c42cd8969146628dc3e1812f0e3220be12490228b3312442b792ef159e2b8c59e841b03da30f2218c6fb0bda04a40d286db083a154c251856f2496106e6f392f515a5043e23a80ff092a126c20d8045021d106e5308acf15ee2c5459b80ef05ea34246668b3f1dde2cba087c5530836298c5688b1715ca2be403b80ef05ea08a47be87270e521d2c719876f001a04440878279086217bc776441b8aa603fc204841b09624bf4216441b883601dc5298a5714aa296c1148e9d01ea29ac77784e914be14bc0f583eb0ba248b410d441b8e4e1cb43d1879b222a165c26785d10a5d0e1e0418129035a1c9415582a50532069496b8475030a2adc86d80ff0936106c5688acf15922b1c5298ac50aa6011407882f504523a747be807715b21cb4777879b159a16641c386f4883703fc0e392d700d211d436286c90d8e07247b084b10a16106c41781fb023a4a2c0188033157e01dc5308a63157a4bf66c3914f8f461e6255fc7270e521e8c3b78abd1b0e2cda55ec553081610b2417cabd14a22afc022882f229e01da7b0c0ff25ae1bfc65d80af058e0ba40198f6125fe01dc5284f6181fe01a40fd910d057e3d8286dc38d010604a40d687250c9e0a941558ab7038e0a6423a81850db21b6c37f84a300aa4bec0e48dc51f66436c22b80cd019e0b1c174840725fa)) (q (ReplayFast.packedGroup 6 0x4745ea82fb003e009405b81f303e22fb45f18f5b25160c545f78b5117b615bc5f38fa91a1118f6007846682f3350c5f784dd004a007c995817901c6039431e8bdb00c604745ea811f05f604244978be71bbe2fb40f98e311aa124be6a18bef0c7a2f6c30f892e9a8705e47f58be30242047c53686251bc524be012801f265605e407180e51fd62f8c31e8bdb023a2f5417d84d9125e079c5eb492f9c7e47fc1c1892e8ec739446c3417982f24a2c5a880f1262d05e62678feb17c60bec0bc8be1072e350a0bcc11d17aa0bec267863d17b6018c062876325ba2fbc72a8e51019e3fac5f18109002e35445f684eb09ce2f9c5f4861f081a3a9c2308b5108ea24bc0bc8084a5bb04242778d5117d93fae08f811d1fd532b600f80252656039499b80e309d22fa23b0c11f023a138c2708bed1bbe2f9a31ed2fd0c79190614b92dc8c7318e432086d68c7b048408f802b051a29b437686290dad0bee178863d17de00ac17d87610c5e0a323b0c2fb05262f7c17b92fa8c7b0bec17c93188c6f18dc31e42fb85e2007c012802b26562f6c18182f505f62fbc5ef8bdd0ec2038c16283451f391d865ed830317de13b45f3840d09de2fb400f82fb17ba0bd45ef830117c602f4084802d002e009493683c117aa35443b08cad17b208a438d803926014d0e05f81f91a860e5c5f1534183da2f5a2bec1ed0af94cfe26b83051ca94cf6270861f08c139a61868e68a67703bc0cc8072a6731dfc71987ad0e4e1184003807685730bfc15c5297870a1d5c94b427f9c3a09fa99bc0f3264d4cd67bc8be4a66711dc7a95325a64a2faa997c2af24114c069808b50a65b0e14649532ba64e4cbc5f1820103fa2f5c5e990452656375c3ea532ba65e2f8c1028bed26562f5c07784db25ae2f6c03181e50e5a3a4c5ec80c525ae2f6c17a932ca65f4c5c991932f17a62f5c077820317da07941f59333044617545f55333a65e2f4c5eb80ef04062fb496b8bdb0602018c0f290810ec94cc634987daa65f4c8c96b8bdb070a0c045eb80ef18b63df45ec932d85422f7a995c20120bd4ca60789326a5f74bec5f15327a5162d42992cbd717c206641578b50a6472fac0cc8bd6a6430a645ed429385262f8298fc0f31d454c76268931b881612b298cc29717bd4c5e5ef931585562f82750cbef0d22135c07c861b05e23a845e9806103ea3b1c5ed830f17ba422c3e3865d0d053b1e0fa8ec69d4b1a44752531389ba2fba987d30f04454bbe0828be909a613549778be69c43388403a531187ea34ca987c185031a060c5e9505d85e641725b3c31514da00ac091930f0dae2d9c376828ca61f00ac18a863725f60a322bec4d50af94c360cc8e948d4b2f841478bd885470a8c5ec427b88fe09ec30d86a50d154c2e0f582f70f9d4c2617e8e5484fb388413e530784ee388474a503d9dea40f2982c2f509a6019407c84ef17da2f5c0f68e551ca24bfe97f8d86a5134a2430f87ab1c3a444a981c0f300e94c061548be0a5ff11f45f552fd87362f8297dc39517c14be61e08bd4a5ef187c2708e510ef211840078170a5eb03e4181847f1a110a8e1518be0a5e72f4c977c56f17d93ace5e9905f1d654b8e6a18be0a5c30a3c5f052dd97be0be407c847f1a124b665ed92d785322f82497c201250e060c00b8beb08fa12045f4892f16a14a1e5f081a18342447e5a88fa989022faa6a1cbd703ce07b40f58bd517da2f8c61a8185034215bc5a88beb17ce12046a18e510e56447a6a1c3c117ba1e143c78d4317b60a3c1498bd917be08ac82e4d438ade0f045ee8be7186a06845a88beb0902061404480691a862fbc7ad8d3307d20fd45ef83310d1e3e726a1d2871a86001c7d4528d82e22f9a945c2af17c14a2630f840909c2119a750c56f0e062fb26e7c0f909ae1a442838ea1065918ae17089de8c4b18ac3124967892231524a1c943178a11fc6c7494388ee11ec5e548c19286259c6e785930b1a2302507c58b0b22283a451c665067e228a61bc5f3186d332e1f58ccaa45b159c2b6823c98cb336c5c1819118c930b60c88197033230b2539cae715c612e45394e6381de398a8f5ca5b07d6297a78bc9b111d204ec4a24897912e47aa282c0f31e2e1412901cae9222b010c544510d80a205aa878c4b30a0a19743db87b10959436e02c816a8a0b12cc28250d3896e237a692cd2505d941f607984890a123a7c0395005808629327dcc05525c53d8e0e08cc89ec3389c7dc800d08bd3d0e1e581fd07893bb62e78ccf01c53b2608190f09d7714fc8fd4e9d82be426273fc5b3254939e6049813b03ad37163338dc49c9f08340e84dc5888e41326c8c6691cf1349600a8027067e09ca667c0d501a202246924c8f848a0b9a61ec21507e5304e04580891ec52e5e0e5821c96971eb49484b39881a2afe26c846693a7022c044900493973dfc26449a3888e323c7f7491d923a0b04946491d8062070c93b48ed8cd211347a148c38bfe09747f748a384c20ba244fc353025a0dba44ec6d90db62c547838b1691231bec2f6488f919a13f445e482f9cfe34a2392c72512bd1f0e32186588e4b10ac4ab459581e603c458c441b95ce1abc56e4341857e0f1203ec7a30f8101ee1a08402808701ec021855300fa04dc6d686d907ff234487688d4871b03e4195407d8db21b7403e92e112d6193c1c3d0e712d9) (q (ReplayFast.packedGroup 6 0x1394091806d262e4b5c5ed82f526524cac31b8b7b0726377a31bd31725ae2f6c17a932925162d44091800717ce139439f861b05522faa1c9c123262e4b5c5ed82f525162d44994805f02424cac73b8e3f000a0e0c1c28e390c6e2f4a17dc1f503f24bca13fc121265606140c1839317c1048e2688be92626136c5f6931725ae2f6c17a932925162d4413f82fb17c6001c5f3806d02463d6a13fc00717ce15bc5f684d509c609fc5f442a38c3e09fa003d28b16a23ea40038be9262e4b5c5ed82f525162d449948d0904ff09fc5f7400788b64c5c96b8bdb05ea4a2c5a8932926564bd4151847f09a62fbc38b861b000e2f74045831301c601a45e9875903ea1a745f14007a5ae2f6c9458b51262e0bd4269932908fe1c5c30d92f517de116c15180071bc62f8a34eca6d03ee2fb434e8f488eb3017c3a14007a5ae2f6c11884d325162d4423f931705ea4ca402f874309a64a2c5a8847f262e4b5c5ed82f50eb209dc3bf8e330e4e0c9c0038f808eb307d45e9931725ae2f6c17a932907064b8a38ecbe1268607dc5e9464188fe4c0a31ec22900724c0c12887730e5d18ee01c8e208c6f06140c1447785f239521cdc4d303d2063c23e8f60872b0f041fe431789a611dc78842a397ce2f6c9828bef25ea4c9a149c29317d61224275806b00be4cac5368bdf0ade48b45e9905f0ec21c9c3958751062e0a8c5ea8089072a038a18bd337062a0c5c5f18bef03ea4cfa1cac63702424cac5ef8be102ea061482f839b030505d61478bd90e5e1e4c3938781072a2f8c0ba8bd3073618ea0bac7270f020e545f1828f17b21cbc3c9875103ea18ec1c181748c7736845ee8cb717ad0e56066828f17b20e541468da1044e41745ee46378d4a149601c80e500e9141617a932902424cac39587791d2a18f40c2905f0706060a233c41126521424348896717dd0c665f2803b0912350c28242fb97a607d475942a98902121c5f38dbd17c909fe5f09321262a2f7c5f08bd726521a8c33784f100c60bd415782a516a22f641148beb03323a4c393872f1c661e4c13c93310c362f8c7a4812517d906962088966824f1034233412583da4202061c1051cd102ee0618123265602ec1868ec0824704840138015005213645f3862d092a441a061c06d018502ee5eb8b5117be048c267932b01c602ec5ed81251f7e18bc345412597ae2d44091816f099e4cac2e784d917ce18fc3458beb034a401c29288c0818713645f340bb8246063405d80c10186048499587d318b60e0c5f18d3307d204948228bd5024e17447df930f1e921dac0bbc61b0ef5049e0608cb50b3a2dcc3ea4125899e4cac0718a6d077e13645f385670c76440a091c31706322f6c62d8be282431e0c5f384d9024e2f540908bd305f6042400f802526560aa45f6812502462fbc27780e302ee2fa4768810317ae2f7c5a8818d16a505de09282a917da32b43c18be702422f4c17d810917ae07a48308e27265e2d42091c78317ce048c5ed861f05522fb40928cad02422f4c17d8d511d2104960918bdb0f062f9c0908bd305f605dc0928bef0c3e3b1c5f1831117ba13d45df877e82ef03840918bdb05522fb43c18be702422f4c08480b7266e4ca45f48bdf125e0c34183817717de2f743ac861f04fd04960918bdb02422f4c17d810906322f8c0fa8eb082474a2c5a8812306122f7c994812117a60c545f181f505f63ae2091c2a917da049c5ea8125024604845e982fb021200ac5368cad0c822fbc31b828d07061c740fa8b6717c519067dd829b16a21e0c3208be69f770aa45f68cad02422f4c00f802526562fa42738bd701c607a40818b51031a04845e982fb0212389a656c01f004a4cac072933701c6139c5f442a9a5b22f5c7dd8bdf0f062f9c6568bef0c3e04845e982fb17c23fac07782a89fd707dc7484cad97ae3eec5ef830d195a04845e981f705f60424713818d24120aa61548b509f774c9c994812117a60bec0fb8eb98212417c7134e919f7647dc2334127824206bc0938783236d38c63178bee8f071e0c3188627005a005c00f8025005629b483f4ddf97c6412c5ee492f82422f4c00f802526563d7c0828be31d720e145ed4783805a1e0c239892f092a2fa2497c12117a624bc6a8c1e917ad350e34786911e922fba497c02d0f0604844978b5120be4cdc239847517a60424778492f805a35443c1c12117a60bec08484cf09d613945f68be903ee4cdc713928b20be2d423b0d3291d2918f6193800504ed0f361498bda861f13ac2d08bec85470a341c18e9082f30e1413b412182f204845f783130632047408f83cc824305e40908bdf060e0c245ee8bdb05461ddc187861b09e90c3e151877702f204845ef830917b60c1c5ee8231251a05e40908bdf06122f6c031892f05f60a8c3b08741266e2fa4070802d092a11ca151c17902422f7c1838bdd06122f6c11882fb224504860908bdb02f20c545f1830f17ba0a8c1f58bd685474ca43c186a482434ca4497817901c200b46a18bed09c604845a8863d17ce0a8c30d8d51893211ca151d329054518f6994861f05472e8c1514121925e018c17d8e551ca21d1c70e812117ce187c31e8170824324bc17d817901c2048408f802d14da1cfc23a8dd48e7f1cfc751861b00764cd26a1c76126524c9c497806305f639542b78be71f524bda497c179019a) (ReplayFast.packedGroup 6 0x2f061fc87009287063c6be43138626250c240847d08f22f0a189c3131782121c2418bc6978336242448bc086270c4c6c5487382ba052c30047d5882238da35dc7d510e515562aa86bb0c15377e6d8808e9aa31b6485f4d4382de15e267cc66f0a010a2e145824299cb19ac7e4468989de1a2265ac6d9202532b63328dc099031b6c7fa43138626365263bc6690676461a632c28d1b420f12626c13b03a1108e2118a470cf22922211c6730cea2912126c22900c60b3c01f877708461cd439087191dae227c1264bef8dda15ea311c5f50cf2188a0dcc5cd03712fb604982d697d715ec08a8f5c97d332fc63a818d17312f9e18e8404851b0c541464be583fa0f9a343c5ef2181105629f8ff10abe0164229802d082a10442ba857b0406067c0c186871a992f8e1ee83611fd92f865d7890c97bf13c42518bdd883a439a3d0c041085a1e8404b4bdb8b661c2a5eccdad22dd2f5e0c6818f16b12f56269906097a707a410e4bbf832a3ce25bdc1951e412dce0368c76824313740904b67803200ac0b24b6382b605243004b5186f2414a536c3b506f501f626f85d508be01f42cb4967892a3cd2497c4db0baa16fa3eac4b30bb51d2e086874a8ee711ec3b947d389b6415a3c1c64109a645323bdc1df00a207723b9cfad1b0d1d8602f82f51c711d66141893a8e8710ac2ac473f8236459a38ec5c70bce13942bb47179d96378c1e246a78cca3f22352c11703891a7602891948c7f01440574525851233e2282c4fd0d2513d63318ff484db056c13644ed8cca098c8af44778892158a233cf7b00ae0e9a232c2610b71118e33582ee84db09b480043cd88d615da1c9c02d0036058a18cc71108010c4e4a1848517910c3e332866b0a590bee6408c64857b19c434942a98cd21862151c70f21390a7620e9136852709b40b0837e851f00c46d38eda84ff1bf413dc4c5099609de07f80ac847b035c6f9423189aa07e43e741b581ea11da0d0c1cf1c9105de18686a70695048e07b8f768243102c82840bb91823132003d2d917c2001c17a82ab17bd001e091928b02ee001c083812117a64a2c26e84db017505de0d08123018204845e9800701ca4a2c5a8810509ba2fa45eb8bef09aa05dc0c68bed17b62f84988904f17c50686091838303422f6c060812117a6001c072928b16a2417c71241a1870603040908bd3000e03949458b5125c22f645eb818d1c463a4a0bbc17717ce4a2c5a884d509ae2fb45f7863f052505de0908bd32516134c27084df17d202ee5f780bb17d905d6115905c82474c940908bd3000e2f5c0f480e525162d4402f8b6282434a2c5a88bd7024206645f54121834205d47198007024604145f480e5019e03349458b5114da04841c186f102ee2f6c19e8e1917ba0d840da830317de37ac36b827b0ad62f9a0dac17717b605d47198121070638645ee800702461bc40d08bd701ca4a2c5a8805f1efa2f6414e87cf19ca079c97c41a1800e4bbc0914177a5fa048609183cd265604840c1800702462f5c0828be901ca03349458b5102ee2f9c2b78beb035a2fb40f683b9053a0f9c03c8bd917c60f4c1e88f7c82ef05d43d180070246041497f8be882eb1c9c003812317ae04145f480e525162d445f584892619048e5f58bdf02462f6c17a928b16a2001c07281a109122fa40ba8bd705521dac0cc817683434a2c5a88bdf02462f6c282876902eb05d45f3856f17da2fac5ef928b16a2001c0728bd7033207b42ea822317c20fa41f58be3072e43320bacbdf02462f6c17a81750e4e1e8c71981a1036a0a8c13c800f08c506d69458107000d0686945911e82eb4a2c5a8800701ca04849958175030606149438e9482eb4a2c5a88bdf02462f6c00380e50192031c0908a6d0de205d45f6856917d6120429280751d2a2f6401d827f046a40f45f2417585ea137c9a0800701ca4a2c5a8805f1d220a8c5f4847f0e85048e090932b02464bf40c14123800e0334536817d02462f9c2b58573047a18cc1464123830a001c072928b16a2048c3938e930d49048e0c28bdf000e03949458b510f462f840d0828f17b23a4c0ba861b08ca13847184007a62e4ca40038be7024606d411884eb0e3a2fb2118c39317d2001c5f3806d25162d4498b92d717b64ca4995823117c6412c5ee82770c3613d4719872717d64c8c795427784622f8c0da839317d2001c5f3928b16a24c5c13b8bd303ee2fb45f58f79063109de1c98be90246001c5f392d717b64c5c994928b16a215bc5f58bed0912174c28287b90a06119c8344231836a001c17d8be6836b0e4c5f48123262e4b5c5ed82f525162d4499481b517ca00ec2428ea2836b048c0038be7262e4b5c5ed82f525162d44994805f082239541188bdd01160e4c5f4800717ce01b498b932b0d3a06d4239904b01c62f8c1898ea0836b1de49458b5100be4c5c994812325ae2f6c17a800717ce1d043af84eb17da42043c5839317d213b45f7869106620fa4070823117ba4cac15e8be307ce0e0c1e0827717aa002c18781b4857b001c5f384eb17da13b43818bee84630e4c5f48123000e2f9c98b92d717b60bd49458b512652017c1188b7b2116395430d87870e5618dc5f284110d3a441415e8bee8d3b4a2c5a8931725ae2f6c23a85048c6f00ec24293028727001c5f383930c6e4d045f646378ade42121c9c00717ce)))) (q (q (ReplayFast.packedGroup 6 0x24c1fd90c30fd5062e009801f01b6058c7f88013003e036c0b1806900ce1ffc0c581a8901f004c00f80db02c601741c8833b10321f840d4858b1fe2203a400c303206d1bde204842c847b102437b41a980d2019c5b440db87220ee482e406b872201b4034905f1bb9017640f805d047a0e44388917b246e100a02ed16f103e01740d4839101b6032442486570c9e19541d682a51116220441b906922ae4184297917b0b6644ea02ec81f072201a4033801f00260174402882b00d6058c3fe8b61075a42ec41b406b87220ee4424916e80bb0e44035806700ba091441382b110020eb441986f4904f0174122881f1062351c0358067104e0ac2418c01f002621ea02ec81f003e004c02e883110f7058c7f848319a8e209c82e405d903e004c00f816b035213c41c8806d00d601a4033883110020ee4152805d0cae1ffc5af8c43188231146238c2f01e20bd40c88d090d261fe2418c013003e05ac03480671d762d843ff87e30a021fb240fc391076620a40d480db019220c440f86571eae14ba40fc39101b6032429890c7103d20c61c881a901b6032443d8831121614c243dcb6509e221ec5c885da90f72d941c8806900ce16442c1919d0fd9212e27e925890671b94371864f106506a66d681a900da019c42584a310f6193c5ee8880909719540d4484980d6019c15886550c9e091443d9023110120c632a864f10f622041c883b300d6019c1588245204506a60d4895d0721209e1c8801f002642da40fc70f1f911fa63318fc8835345bc0d4805d104e2d9445f87e8835345bc4008391105245bc40081a916ca207c4188849224a160c6d44831a2de20040d4881f00da01a403383131e06417c1bd481f900201a4033801f00262ee2400c39100ba39841dc83ad07664a3c418881f1cea42ec4258801118a08f20d4c06900ce06a4036806b00d2019c5b087e905623c0c18948298e221012413cc4b1fe10a8e0af90511fa5089633182a2843f20a489d8826816f089405b821e831730b45ad818a9867057c2b14bdf8e1a3542443ce330e4e0c9a42ac4d308bd21463348fc8908309847e9439180ba221c42a88510722210242ac8870c9e0e4444048418c9e21521c8c887108201b4034839122b216cc67c484180d601a41c885b31c020f3c4208c331065221e3be908b0cae222c842888710f5062e0348067185a2db40c58b5c910f221c03680670ce22f7c349508b8efa45ba842c77d0caa45ba83fcb91227541a6806882aa0c302ac2314c4b82b2035a3f9d15d0efa1fca280c3910b6601b4034915906d6154403381ab00da01ac00f801302d2312c6248cf90fe6187c280505f8daa3a2a7f4c35b1fd141760348067035536a66d4883099f301b40358cf92259252602c8948a0af15046d5416d82b205b4828c6d50ac1413e14887c2a08b1b644ec907e9ecb3244778cedf0ee9394e37d84049b2b289c2da8a32865f135c1974d599b2a1a446ac4cf3885612ea659c9c91ec932a603284e11ca531be4ad82ea8a9f153c2a6803083ef05bc0f48c6f03ee32a21dac3b507f9328e0f48f3898cf135c348850898c332cc86d86188a4f149c35949839afe260c7dd4c5d83223bc251cc19119e507c60f881ef03d207d465141f19472079c0f88c669473318462e4a358da216a23abca35147105e60fa83850eae05e2682c08b1a0938e6078805f05f2138471c503781ce3422809c0cb01be14c2763cec71b99244e2c3858312253fae2a385789d4b135c7524fbfa4da24da7ddc03701de064c0384fad85e6395267fc1050a610c5e6bc8cff1ae635bc18b8d1e9d6b38fc75a8d869f531b542a1854511563f4a421c4c9108613127c0d1710da23fba7bec3cf1be13de627f82bc8aaf16142ab4f738a7e157c95a8f732549323e0468c8e9eef05f41d883a09c8f313c72388d89ee710446c04f618a7e3fc495a8e770822157a795c4911e1d3c4600a927a9e0f17ec1544dbf81da36fa77bc5c70bd12d6e0c78b5a9db700940b14ecb805a006c0b54ebb8026007c0338eba9d8f36048ac4eb39d661da2760c05b0c2e3c1a75dc16b03513ae612a826300611e4607a832b0f22088a759ce431e1136fe25a84d111bd257e29f8dbf0abd04ce75992db026604c44af4eb39192224c09d88a49d6307d494b4ea7884a13e42c0855b0bc2073c25d4ea1946e1d1451d4e9186020bf468740d781ae44fa745c6cf0af539de0a38157006137b693a8dec972f079c5cb46238dce188a704c3b91c1105e61808178873703dc1cd4e6983d23a2a731c6db1d7539260f48e628143181c05043578c0e0d5a71fc4d922b538de259931c9c631c3c3534e2589a64cca711c66b213905de08281769bb706746ed4e218cc64a6a70cc0e7244937f601a92929aff07246bf4df380d63dca00ec029003937ae29f929896ef03fc5bb432f81ea0cba6f1c10b1ded22e670088b89b9f03ac81b4079833201e25c6c18b1719007600a801c9b170d8c90b4d898a7e37d42d481c49ad3015c6fe4b9781d22e5a60fc2cb24f11f4603081f50e8d0c5e3e88317183d1f4611481711c661c9c01f8641176a09341568d4a862f08a40b8877f0f5a187c18b8d6900aa1de43c787bf060613842068ea70fa22ed46a580fb01f235946e78e770416336a3e8c61f22261dfc3d687d11afb0ab45da4bc781d644725e1c1fd2095) (ReplayFast.packedGroup 6 0x7b4497474b832e1d2a684c0f52615048e0f6812293f703c474d4303860634224d6c4d31ea908860f682209227244c4d6488ba4ea222a48dc4fb1b45244e4fd89130b1a246a8acc6651901392e33580a31c9541167a191e29b2740044e9816106b641126aacd8f1aaa1a446c951579dea115e02c8456886b10d42af513f88de190a89ec3590dde0ea414483a30dba05fc4be881ea263099c02c8380a24b274c0a251099d02207c1c04549805a11bc2a4447786ba3a0423b88329a8f351c6e84545876e20cc884444587661b542a28543019110d622284351d021fc42b051238e263f22883c71122f617b42e485c70a461444120833918810a161429106a23f1fc47e8511d9fe23c3c94c814b086a20644c4803105820f2c0ec82e699cf339c047510990b600ac064502b85c240aa06dc3b701b630fa83cc26720f1441e1608242a20b151c2e091aea18f0cec67643418682038a85fc4351e1d42de17a9142a11706ec01849998dca1b8c4cc49838b42260a276c0a509d942160e0907f0b5a1b54607507f838216ba4c9c17b181e15da4c3c9930b06261a834c1c32551007e828826704ae007a7d0c5b31f4115262a48f5ca0bb1b541af8f5ca0a30dec1c0815b1065007e00f883306f9412e10282010aed2f961ad8dd11f8e2f946f04fc786b637447e383c496cf0d745b35045a1c22e2a81ec5b31fad40de21d835d1d012e2e36d8b8a9a7f25e47f84beb9fe23afc2378bea8d3f03741f0869e828b0edc36e835b1ba230fc12b8267028a18046d44d3d91420592665cd3f199634f2812c54f0b5116e613485b8a0330eb480ac33b10513fae1b090329fd319a46e04fdf82363b0a7edc0cd01c214ba7e9c6f120313efe226887a9d8f17f47634fb58a3e143c0714fa99efe131a20cc4191b0126061ee89808373151c0dc4f8d8db6150436b4f61a53200c27afc04b0ac53d6e16082e89e070f8c1f280e29d0305847404eff9dda15842af843712f13bb62a187f112f211242b24ed192f2158275fcdeb08a63c3a75dc20501c514961d885249d7314442f64e9d90563f740b14e81829a00c273bc14b006139d61ee83ad233d398623592b49c1f146c87e4ddd876630fc1ad8ddd04ae099c67386dd0e7e36a446788bf029a05146b44da98e7e47ea6d3c549119d35a61ad8ddd0766351e1338de1187e343608b81649a0f1074682c4fd21c933e61dc8bd899db0ee44144ce786b60ecc80e4cd187722012659c20d21b9035e0df835b1fd2035c102893698e717047f54c4b8b6642aa4f8ce9d13e1311e91789e0988b02940184c43867631063888402987719cc4f64c2f8ce60fea5eec5f113d92f6684d8804955b00e45564bc586c207fc1e34bc387723f0a5c5c53f119d2e1e0668f8c867b0ccc19e80e2851f0a94173426d84da06440c78b8709662e2a136c26d031a2f142598bca84db33b467341e1815607840dd909904da400412d828e9773057c61f4b6f96de33425c8c1fd03b92d9e5b3837e90eb0d1c43a4013802644225b2c0131a09153e009854e96c7004c6594b61802641125afc0131ec1285e0098d6893e3004c7d4498980263ae24bcc0131ced24f60098fbe90e7004c439491d80262f0a39fc0130e7d18060098600919f004c63948bf80262d8a455c0132079030e00980c2851f004c147407b802601ea445c013123922060098d0c90f7004c7ed487780263bb243ac0131d7d219600991c290b7004c8f8484980263a02120c013048120de009893c9067004c4f842d580260b52418c013204920ae0098988904f004c4bc481f802622aa40cc01324d9205600992768f4f004c3d3480f8026412a402c01320290d1600983448fff004c7da47fd80263d6a3fcc0131ebd1fce0098ed084bf004c12f40e38026038a288c0130a2100c600980308fe3004c6d347ed86b60edc80e47eba2ca42e23efc9ef138e087c3ef89e08fc736c405047e1864a30f23efc4fd1b1d13d636e84f48a030cec83044138cd602ac17643fba5921a5206cc0d921910e461db8dd0843f275441189e283170da41ad816281b7051406440d784da0172064c013119d01b618e806b87720ff2034c2b305a5019e16080ab00ce104c7cf406780263a0401883c11dfd01760098d071fca0b042a74023886e157a00fc01302b6285a009c05d0542004c06480db003e008c03581688047019c0648bd90046004c034865508ad01a603492d500ce0e440c5805d03c6130c61d406980d2019c20e839100ba0cec06d91310fc21f8c03691550fe101b632a8bd880d30e4402e83b307f5019e02e82ab00ce0174150806a80cf004c06d80c9003e05a45ec805d07220d2418e806d00d2019c2518b6109e21a6c3fc40c99e1e2f641c885010766062c06b917b0b66017419d8013019210f405881e30aba0d2422183ad22ba087c3ef87eb0efa36d440a47eb90ee41fc43a47df80ba0e4419d915720d220da280cbd90722140424d895d01ad140602e818b02be0fee15083808317017415080db0722062c1d9806d00d2007c00983811bba0594367913c8353383c32c418b901e004c00f80db02c6032402e8391067602b40c587fd100a20ac09880070126216c8b78f5710ca44c41d68a11106d062e0c580db0fe6062c06d928f00ba0e4419d87e30fbe203c009801f02c6032405687ed0ffe3f7c003850116ca)) (q (ReplayFast.packedGroup 6 0x99c4e9804d021e15140b291c9022e24dc60781550bcd151602686dd0a8a19b638688128a8b30fc4e98dd104ae099c3f88e81004609a45f586588a0b3e4c12f448b9b5a269c1e8897a82ab1b7444c8dcd0aee032460c8f7e809b0554026835b1a8d01360878dad06b6374461f8de117ca04a411281af019a013417d8893119a39744574445854e0bea1dac93d134a412a1d9cdad0fbd0e9e81b8b8284bf071449b4225986a3c341e3410f8766089412f83b306b6043c1ee8fec870319cc520410f84be0ecc0a88ddd0cae0e443f6907913a6339c06d8dd10d3e043c0b682450702108c1be8445146614144ff437d94924294521410f88660df413f83df021d0e061d9825f02da339c3f683911bba1b84379835b1ba237840d78c3f025209141da83cf070211141d343818dc20e040e888b90e0e17543ab43b584be1fb41ad89d301b600bc1e292690769111685286111402408c2158a1c874f3c8c50a438191ea454a1bec4330889097e12f83b30449097e1d9838106fa3f141d389d304ce097a236c2a70945119e373901a87033f14130808f0701111613f882713ce131a1c0cfc504c20e046b44405940e290c523868714450e8e2158a2287033f144e98257076605440a690bf22110d766d6842284bf41740a8c3b302a105561308dd082a305441538dd082a30ecc0aa8bd9121605448dd815102aa0ecc6ff83ab06b2119c7bd86dd04be1bc47a580c701aa14c4014824511820d7418986f105223c6c1d1435d90ae4b14427425f82a2119c1ac815507660e9c0a4825e82a3275c1d9835d02a21c3c202415182aa0ecc0a8837d02b605244e9825e86ef131c336425f8dba19646d3801e82a305540a8835f0d9e1b544e981550766097c00f435d85420d241d9815506f6274c49290510702052436786d504bf097c7ae415587660554112c22510510a362e385e684bf11bc32c422585423f120d4cf0f08223afa0aac90b02aa06a42dc865882ab19340d4815523763dec122913d010e031c06a8531098e10746d6861110f906a60d4822502a906a612f828d13a606a41d9846f06ba0e041be835f103d0d760d4825f07661b7418b805706ee095c3139194862f18cc158425f835205541d991c313a6097c1c0837d1cb22e84263425f82aa097c0d489d31bba0ce419d9213062e09a41338efd098e404c3eb431787660dec18b8ba11f5106a648589d31bba05540d486d50d9e0d7c7ae90790a8a2eac18bc3b32016196212fc1550766274c222415582aa242c2dc86590b723dec122913d1b5a2224852887c82ab2eb419c83471bba097c5e482a113a60ecc1c0837b0daa1b3c1ae831702aa216c23680e302f6467218bcf59003636042398d6f0af1097e5e48ddd175a0ce44e9831d12160ecc1508659052e0dec12f86cf0aea16cc18b89e509164a0448f448b8df2358434d89ee862f0ecc1bd86cf0aea1a24294848b062d2f266ee890b0766274c6978658975b242c6ee828d851a2eae1348658851b0ecc1bd82b106ba0a341fe4ba1a2622dca5cdcb9b17411e0e01d878296b32d645e58bc9096a3ad25d3cbad174e121c2448d52974f2eac2418ba6975b34b45d651f78bda17a408286ab09ce14b28f8c9ed24be27ba8f1c6ed02ca1cfc69e81150c4e15fa8d7c5670bcd23de2088dd8911b22342c4859311ed270e25989c2a32b30646d38030932b265482ac9210b12226a6b7c0df1e15326601684549817069c8854b79993241545bc4bf9a35e24c25ebcbf917ae302a0a8c1510a711f7e29487de9ac327bc4e384fd13c13576889827905ea3582404c48b101134ae6ae8b9893cf396420249e593ce2792419c8332329305e68f819118e92ed66d688ba973f305c74a4b9b97362e7c2438d2a973712242418b9a864736745038a23064628f2404cd6f10122ed26aecd1b08fe347269ac05908a934b695e8d5c97432e8469684851a6940de81b8cd89c5703a471542cd99ea30441668d0ea39300b400d8164a017199c21c900aa387139467f51af924243bc4944fef81de088a026c04d010a05841c04445888a157c2b08437029a11dc064448b89162ecc23e8bb0891712042454d2f888a34bc7f7855ea33f08a41268430a32b3a041be518789f2281a81bc48519a93fbe30b903706f51556214855498e71bc40be8c72918721ec4158d4c8a67268c6e284470cce132c0298013118602b407f8532910340ec3008880932337144d18fef028e055c43d4985932226128b7c1bf23bd459e4d18447118609bc00951658116021c1764d258cca022c0438d2505d50e461348390a2bf10748014eed8cce3714223917111623bb27adc02f067e26243328f5aa2bb199c21c84c49a6317ec73143f79a6206fc1fb515193463fbc4fac15d029621ea4e8ca1d13ea35c44e8505d8d9e4174234883297d71bb429f8bea9867368415849f193e230ca73bc66904ca0aa48a888b10bfa057473b484581ce211223bc6d508ed036e1ad80da9d8f17ec7634bc587ca2f126eec9d31bb907860af81e080bb433c02e45278e1a149a633c0f918cd307e0738c1e935b03dc4d6422181ee08825eac0ef17a93f7e2ae8fdea2b7146c1aa50f18b92179a7aac3c124c13a9626890f08ee300d43b8476181e21d8274dc2f91d492e760778b9c908b010442241f383e647223c1c47f0f051dce01d8772925f) (q (ReplayFast.packedGroup 6 0x195c32982ab054a0abc24586dd06b6056c20285411b5a0d6c11290170af615dc20e86df0b66105c6d690ed09461c2220bc99b225626da202c4191fad056e6d6900106b608942028b671182483c6868051086a105c0ad88948917043c02683b702920a94800835b044a1114015802f04be037c6078d0b0aed111690783b30d491056457815511d10ece06e82c51e850e46326814882b724541d98415117505260a4810f1b5a056c4df89a10846452a1c0c9ed06eb271c25389da86bf0b041ba415b821e36b40a4842302b60d6c1af83cf09460f441e2899d06ff0acc408435f821e0524791881282b7043c6d689bd029226ec2fa89730dd219cc1ad8707079e0f141598ca0829319240a4810f1b5a108c0ad837505660d7c5248ed514850d7e087814902b60dd4159835b1b5a108c1af837f070236b45d78ed5133d0e0676a8a4486ff290449c899a86eb0984800835b021e41141e580cd06663b8417381d90c7d0d7e6d689bd206626ea0adcdad0846056c52389bf174a26820adc15b1b5a108c6d6835f06ea48e45f04375937a1fd4487435f9376291c4ce88a712590c4e2348576844b30d449b8201078d056e6d683811336452c4db41498c9e196402682af044a0e4402683b7054a0a640a4837f1f7a113c1af86d30d9e1b5484c92af16e6190c83d81830af5052636e837502be056c0a48d350052369a112c22504c240040268391044a09840ad83750dba274c45f82851b510896112804d054a4002126c1051f0a12941a54225872201341ba810f1b5a27c412683b705560c4c27891f1044a36b4222848b06ae2dbc5218505936e0c94494431386ea1b746d685050626179c4f7897b13da16cc9414505a35e374a251c9bd07a2267a245d0550b12288c6d189b087030e045214391809a0a941c8900087672f5c65e82cf16dd0e46087804d076e093415582a505320dd41d983908867235433988d68767058487089d317150e465b383750dba274c6d683b3072210cc91189371f261a92219c6f3080a04a45cd8ba706260bd4313862d0c6234f436b80510a6a122c446843311a223243a188bc8917363c6818c251aaa373a1c8cdad076610141c88445091636c433585e305de01448f1448b876608949078d0d00a2122c219888c891732f45eb8b6f059e2fe2222c8d511a21054876443597f2105c20a8914886716244c58cb31361105e65e8bd716de0b3c48688db1966243a20ac8d1085223221d9cbb5091623c487d89a687230c4c31386311a7a0144263424d849a1962191c68711250936026810f0e260edc36e82ab054a0a641918db10e261b7430d8d931bbe40045b3835b0e26377c20288c11b5a483c6868051076609341e0859f17f2245a126c3c51842349c6a78d01058a093411483911ab90ece1e783c5058a03340708531098d0c8e02683b70a521054460844f07661be419186f31b1d105602686ed082910168e48d3484ff0584432404d84fe01341bbc6dd0cd901366e8804d021e0ddc1ad8c3f203e08946d6844508690e460708c8923650df676485ec86ef013436e89d306b6374461f801f04ce05246d3427f86b6013480e808e84a703848bb424fa1ce43b452240db849e001412940b5819a033c345404d86b61b744e9804d01b602d47c18417005a1fb40878be501ba097c2b685a8828b27348468eac816b274c02680db005a0d6c08780b51f26264c12f40b5816a374412289d3009a036c016802f187e0e441ad881f0dba1cfc4678145010610cc251865706f905164e9804d103e30fc06d80b502520e446f787ed021e051436586df19f6107413f819d0aee16cc1bb891f2306231a1bbcdad0ab6216a13fc10f009a207c3f689d301b60e4405a8145187e00bc39f802d06b6264c12f85a90ae206aa0a2c9d3187e00bc39f835b0dba3bd42ba827f17ca033438080ad0cc6371c1bb40b5809a02d40a289d301b600b41ad810f121614121becdad084613c4349837c828b02d40a2835b0dba274c02680db1f0600b41c8810f0c62196479990f10a0905160268145072237bc2278dd1048a1b7432682a71e660c4c6d6882713c50516026839113a6051432c40b5816a195c4e9804d01b60d6c05a9125072237bc61f8dd1048a1b7415384051f0615cc0d54405825210142278f33062510163088405123e2734853902313d118464e789d5235625d2202c6f913c6208c2ad40b5809a1fb408780b51fb62f9205ac10f009a1fb44e980db072223d432c8dd1054e24942ce847505420d6c6f7881f016a30fc0948245080e061436e846908da107477a86df080a184442784228c23213c4c289a50c221c1c4e2c3d1136d2696486897f132e341447249858c22290a427d0a7130e408c4c244058df22d642028b9f0e4e1e8c4278d5909c2117a427c4050ab6213c3494925805a0d6c12f890b88d2264a47ad1250099216e4d8912b1315213e5098a2309fa27da1d9c44f07651d5e3398a228de71bcc3ab8a1a904f429430889c513a1207e1339076902736b421189bb229626723efc4690ae91d5e212842913fd1bce213842913ed1a7e6ce8d6082ab083c10689b4809b37441338261009a043c0aa80dd17c910d646988a9115e2ebc46b404d809a374412b826713a61fc421a4687919a08544574545933a44ac4dd415586b630fc6868936809b0d6c61f82251ba2) (ReplayFast.packedGroup 6 0x12b433889992186023a346c1851d2a1cb43b583b9038e0fa410d8e4903ce317c0c28e950e5a1dac0e383e91c9207c43948735077201bc0d18a13068e02240ec88750ffa13ac3468bfb17ee0c0c14b8bf28d1b00d404b84b5190d07c60c28e950e5a1dac3948735077201bc0d18a13038e0d1c19c83e9063221dc27584ef13de07c40ec868d1c9207ac5fa905b19191a3634681f518d6416c5f8468d80de0a5c34649f1981a00d482c8cee93df06140e383e907720ce45098347063221dc27784eb13e20a5c4f74a1380de0ee4500c203035527c64f889f581de03cc66c49f19d2a1cb4395876b0436334c18087ef12fa31a24f7c9ef01de03cc66249ef80be3a54396872b0ed6086c6608cc5267e331a4f3c0ef01e631aa4f2cdad1341275e08685a103e5274e6d6813293a3280c89d8a06939f1b8c4844849889621224e6c205101d2126333887b214621224d2cda50de926666d689ee848309040df90f6932740c416849878dd20e2a137c26f04ba00c24c2c9e90cf227b24bec06509b239524bcc2f5177925d608a8ef5142d189e60986268acf159c6ea49498466007c13949358d920f2a48dc24b123524963888eea9237007c4a0491585664482485c5c122f523f62b4857104690b9695382e51b8523d626884b31d1923b60cb8f6a918719246c048bf807601cc89980ef1989229e5b48c2d114e2e340ca8b6c914f30b45ad8b5c9147005c64c489587263a72447c11505f51a2e274868a911b2ab455347d7a5be226a321c7d70c85216e015801704e5137e68d84df1a41213e04287d91ebd2106160926a85170b041454833911e235a418c0a906a920be2af843b12f11fc636888ed0fe1209e95a846912f1208e4c482e68d971bc4365481f85664a12409d05722e920064f4892d148e246c501406b8e221c1438385b3079e17ac03584f1212d1fb62538a288f2319e438247839f6a132236fc6db0dbe3dca3accfbf08290d567da83548def241409d8a208dcb287c09d89028dc7248409d88da853b0a7487646df8a7e362c5af46cb86ca3f72355c41d070d158e0ae89490ac51aa60118837089205742b2469f89fe4962029c05304ed1a365c28c051982337c4008ce08d0f198c7da868722063162343c6631f6a210a336c69f147a461c4f74027804e00c21c3c38721ce24b21c3d155070d190614491be8c6311a42bd436386c61d62313c3611101184635584c88c07453c37b4029802a00a422a904c8bc7037406f868c8b7319ac4c480870991167e36a8b6288833a7c74a40a7814e11022bfc1bb0795050e0dd814303b915f61528f9088db11b45a145359d0a308c0ee45198dda15fc36882992259142e29a856082931bd437286f90292193c48f43419dbe274c1ad81510a1614641208f63068115ce1dc808306760ba43278c328ab71ebc78245458262393a2a1c3cf245d149e0418523820614b2013c0271eb50a1630182848517180c14540238a86008a288c53f223913d600f8f18894b03dc2be44a388163a92142c3670509122e84d910680cf022c033446d88f62cea232c3c103bd10d633a90d0820f2d2c22f407f8a4601fc0834419819606dc84981de882f0d847bb44158da227d42b144058a7e10ec7e9844d0876230a145c36305150f8e8ca80310daa11bc2bf43b78a7e1bc40be893487673fc46f5853f07263f4c0b143a982fa3b1a1d1c54f0b5d0dee08082ee852720bc7b5427f85ee0fac3c8426d9dea0552134c02700521812133ccbb0bd9098646584a71179096e6d591110af1095e51384a71481055611a8f86829b014c815414982aa1be2064c29306f6096c41940af9466240410a89b6803f02bc4e9801f06b21b741d48289237e25f40bf80c8803f007c6d680af08ca0ea42dc86f1029a09fc0509211084645f487f404d85aa132200fc14d029230fc6e8826904ae0d6c80e89d3003e2ee436e804d0de2455c7c1808f0766098413f83e30cb21444236414d82921b744e9835b1ba230fc80e825704d2099c1d1854f009a1bc45b18de10c0a3e0c1368149009a1bc41ad8dd113a6095c0a68c3e8747052461f835b203a374412b8444843f1bcc10f43918746281a1bbca1b0b0a28ca1afc0310e7e04542bc42878072190213fc6f124220f8c1ac8dd104ae0ecc047870d106217b2136d2ab1a19058624f855e829b05340b086dd00623bd413f426186b23f1c1438ea8844b266437a415b88121e0a0aac6f50dc61b944c34149875202ba087c6571181035e0aa8415042e23f2057c1490ca6052432b804d0722056c0878dad13a602bc06b826102920cfc83086dd16aa0d6c33282ef2002076412f8937076e210445182b3044a2304227910b13e609b44aa89e921de287a136c8d513da28141368b7884bf29044ff84a7144d02be0ad826120020524332833f05de01441c8825f09ea02bc881852684bf056c13090010292199419f82ef00a204a40878dad07220d6c1bb90e106be02bc065893704be06bc7eb85b3076a1d142a243b5937a241472e8a3a86bf056c1af82612002274c1bb8e81086e052436e8f331dbd0dde0ad826120020524332833f05de01441c8835b13a601341db810f239234341e386570769056e0a4815b06ee023a0adc04d076e0524152815b0e1a101464086a90bd91016800835b16ce3e4c222415b809a043c1db81490722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ac903809084d7004c03589bb147e09ac2898a47060e26741e886e920362912183ca3f002609ac2898a4508464b047c9805d23a23fc2135c06b137601744818a37042a004c048866b09620b1c43f8df121ba0f3c1e983d5133a0fcc88b8361035e29141f88e5d1f8217c4159803d01d6197c33d88de812301ac00982c713760174481887f14060c1c51b821504d619942768a3f1be243741e783d307aa267488b8361035e0fc45228fc10566024476a8dbf0e06177a276c26b00d626ec02e8903060e28dc10a8a030ca227a427c91c121ba177c4698e7f133909ae5238a03060e28dc27e806b13760174481821521ba177c4ce85b30b6a481451a8a28802724b402e89030026287c00f896d237a28fc03589bb0ca6291c2119238802701ac4dd892d00260c94523875f003e25b4865836d06e61af4033c129135d004e00f896d125a01ac4dd805d1206004c51f90cb2389004e0338a03003e25b44418667088e22c4276824504d633dc00944ed80ce280c00f896d125a01ac4dd805d120626444d188d302520fe610681e1a1f2075a033c01f125a01ac4dd805d120612c45f690cb147e1954329880080bb017403589bb00ce291c496832509da28fc00f896d2196435c1f682b3079e497202ec4ed147e01748a38a4480bb007c4b68067148e017451b83f9140614bc27e8a450976023425381e11452287c7fe812923150fe600f896d0e2e0fe450f471780d60174033871319c914be27689e7147d13b602e8067011e19a436c806b22f1019e52280671406129c2d18a2883c3129c9278a2880cf01740478653147e14bc50f81e112da0cfc27690df20c2019c1228a0a8a5f0174047868907f301ac02e8a3713761aac93e87eb079e234c20b899c80bb1a2402e83cf00d626ec1e8899d06c20f1415983c7035e0fe4514836b0a5e169438184170e2e1a34522471782521fca297c6bf0a6e0dbc5c98a1e87f30f3c03589bb18a60f444ce405d80d626ec1fc8a29037e14bc5239065125a44a43bd812918960172297c3f91452144c5ef892d147e092c67b912887f30fe42978a0287f301ac4dd83f9148e419449686ab87da0c747ff925b20c10fe6289870d07f1178e13284128a2701ac4dd87ed079e1aac1e8899d06c2440c2f183c50e2e2d942898fa68fdb1aac3378bdb0d463e9a355c33f0cca1c34359851b060f280c5228f930fd901ae03583070e1e1a9c50f801f12da254432b865311a627a451f858908524522338c2bf05d50c1e00f896d060e240c338899d2176234c1dc88350d560ff241ac33b00d50cd648a83c4860f1aac0358307066a0afc86f8a03079206fc514852f894e2912183c6ab148e01ac34288350196037c0db8307146e3e2c501852f09fa1aac0db83c90ce236841838a37078e1b544ce84231a6e36141c28c9b04063f946cd85b5145120d63558a4700d619c44ce888301b2291451484a7140643f416a924d146d1aae338899d0dd20f3c4f7406b93e21aac035920d140501ae355875f00d628dc41a84f913e920d641a842713eb27a432b86aa906b24b441a90e5120524ae098820f03ad1aae41a806b146e27c452386ab140613f449689031406024c49584ba8d5727c44fa8a3f003e1aac78749f5a40e27c634488350dca19c485c899c80d7007c4b688351206220c035813119a2234a035c01f12da19c44ce834f00d628fc865837093df108c383406b803e25b43888835120619c44ce8d51148e108c37490bb00d6234a41ac8350d11279e7878c96906b20d450f86712566267241ac08f0ce2267467c8a1111a51ffe1d690208fe74b4c7f88a1e8f572f9c5f6475f8ca628fa346cf410cbd19c637886708d13007c4b646719356133e1ee83ad1cf90fe677580a1147d0c1e62087110ef6077c07e8c43079202c418391ac856b03bc793429591ca04ec4c54247803e3a22062c73909b603a43ca80c50436091c15a883505a10a062738eba84770a0411d9044836306dc88b414f803249fa007c4e10c3e4ce40b8800f000a2adc23040b7855a06c405b83b9069211d440484e7029e0c6467f40b787720d1c19c8349016e1fcc273814f0632371c297808314021ffa0a7d09b0ff102de05b814f07720ab45c140b7829e0ee405b82ad176206c684d81b0816f053c1dc833906921a2405b81f1855a2edc30f8297173102de1a4833907721a240a78185038e0fa491387a90f561dac70e80b703e217646be41f1976635d414a829f1a3a444c67e41b1877213ac5008874829f06141dc89f51d2a1cb43b583e9038e06c405b821b03ce1ca439a87270f46053c6c383b90ade35b403781c720b617646148de9197106c60c283b9142627d474a87290e6a071c0d8905b03e20fe42778875010e300a1fcc3b919b907c60e381850772284c4fa8e950e521cd40d8905b03e2335c60184eb010e21d20f8c3b906060a5c65f41b1877233620a7ca1300de0ee40e381a3029e03bc07380f313ce302404381d910ea329c27584ef19d233bc20681f10f4a1d7c0d841f1a67a0a5c662414f877201bc0d18a13030a071c1a38e950e521cd40f8868d029e02240ec88750ffa27c427583f920b633621fccc0706060a5c600414f83be1a340f88a13068e021c43a87fd099e13ac19d83b900de068c0a7834701620fe40c28e950e4e1ebc3d1834919ae3374258840d244e) (ReplayFast.packedGroup 6 0x1fc68c80991a3a2e64083815b1a35041e2b78c1680ff026468e807f09ae134c2898d22816b2e6427c8e9680ff347c03f8107173202d40cc8cbe820f020436786d5018e013c083857b08222062083ccbf01f6304404086cf0daa13e404c8d1d073a047c2b78f5d1a36067462481cf007a3ec205ac07f010213e404c8d1d173232fc2ec810718ea0e7408f856f1b06346c02c8d770ed61e6c2cb85510c4a079c05a46259e72071c2adc01f02d5041e65f84f9020e375c119c72d1d2d041e0408f09016b0efc655407f997e345c1198b990202013c1fe8d1f04662e640808d1107d60bdc0f580b51822020427c80991a3a032c06385d900fe06140ca818f189231d42b78f0b1a3620ac0328407020d01fe715883f107201fc3f2423383d602d4608808109f2026468e80e500be00d468f85d903324cec393872d0f9e1dac7488b97078632aa05ac0991a3a03ec07e8b991a2232fc1f581eb00f2347a040c4f9013234740728d1f0ab62e643af8c1101fa344465f85d90332134411980812676345c39683eb03d64992040c75f182202d468c80551a3e156c5cc8cbf0332026468e85d901fa344404084f901ca2bcc119933b20fa1cc434786910f7e348c2818f49096242243124233816a346465f855b1732020404c8d1d018e2bcc00180370072312467a82331a362f5463a85710ad225d2119ccbf0ab62e6468f808109f203942b78c7503d2317205acd1f0ab62e643af8c11197e066404c8d1d0bb203f4688808109f208cc45f872d0e621dac3df80b501823fbc1f483eb1a2e3274866475f997e156c5cc80351a3e13e404c8d1d0bb24cec39887bf096a13e404c8d1d01ca1b9626885028acf176447a455b9a3e13e404c8d1d01ca032c07d8c11197e17642b38d1909721b940e381cf0396312465586a50b3a13442ad8c568dcb03ec60880991a3a159c68c84b90dca346c68f8cbf0bb2020427c80e518da1ce439e876b0f7e140c0608f39031e1c5e2b78c748acf1b9468d8081019e2bcc20884930acd1b9607d8c110132347425a80991a3a134c65f8d1f09f226b43dc87b71ca21ec439a8f290d1303ec6088cbf16ea312407280cb012e38fc0e381cb0b3a10e63528caa846703ec5cc8d1b09f2039401d80730e4e026468e87a31c49020604c8d1d1a4202042e98d1e810334840408d1b0466304404c8d1d09aa13e421c87630f7110e627c80991a3a03942b54287806a13e439584388467020468d80fb1732026468e8d2109f20a1c1198d18850f135401d90828467103465f81ed01fa344403280991a3a135427c80e50466343c3f38fac8467015407d80991a3a08cc143863585ba185c4a4428797320a1c67a4233881a026468e84d509f24532040cd210102026468e84d509f21a243dc87b70e561ec439a82331a2203f40808c11197e2e6401a8439a676347a119c4f90132347457982f705f20bcc68b8d231a1e1b9460884b5189e33d411987171a32016c6fe8b990c6a10e465f471798ae16843284635819e031c2088493006211cc6ec863511411b9607d8b991a46026468e81a50c6e3462344c4f9013234740728503096a12cc6088d1901fa344417c86888103026468e8d2109aa020460880fb01fa344405a8b99197e026468e805f02461ed205ac4f901323474072850918ce1a3c05a8d228103020465f4689834a348a040cd2103da026468e84d509f2039404087cf0f6a15ae25a8502810313e404c805f173202042f3884c89f3026468e80cf15e611d468f8489090611f45cc8d191a36040407d8411034a34446088cbf1a461a442ec82f909f2348437281ed1baa1a242b5806118e913e604c8d1d1a3e12245cc81011a2211f468d84831a32069469182f909ae32fc2ec80fb18221a44072856f18ea01840f484f88dcb026468e8d1f090634642448b99009e11f468d8411018e2062344c0991a3a135407284f9896a30aa276c1cf1c5a2dfa04cc0ff020630445cc84ed1ed602646918103173213e42978d1e8ca30f0465545e39292343a297c48709023464289c1a51a3513e65618d1b0132348c35180b58c5a02d2276c103173232fc12dc1991a3d026668f810301fe304465f825b1a322e6401a84872676066404c8cab0396211204cc7290e6a1c9c12d8d19020a34440818b9900be03fc6088035197e039426e8d091a2e12dc04c82cb0782343a12dc1051a220be40818b9900be03fc6088035197e0394579825b1a36138468f848126761c9c394872f0f4634243e787350f26345c0f681e703d234846558c7509da33d476b82cf175113b608e8103018e13b46c186f1073a23f445544ed823a031c2b8856908be101c50b443996ea312212dc48f019e10446ec81051a220be40818b9901fe304401a8cbf1a3e066412d856f18ea13740f480e51d1d096e0818b99197e347c0cc81051a220be402f80ff182203940658d210baa138c0f68f2717a2071c0e5859d04b632aa1f8ccbf17322fa40c98f0b189109ae8a08e3e81230624149406b9e7e25c202ec5e31ffe3e2c08b808900ba09bc21c913680bb3ffc7c581170112112c43d82a908720b04018401380d626ec02e89030122287c0098a37042a007c4b686e504d50c1e7be911680271a240098513012201743728903143e3bcc5228423069a1ae48d8868c84d737c485c8c4d079e26740d791168123)) (q (ReplayFast.packedGroup 6 0x116e70c80e71ee110f617880e2877b116c68c83bd087a11d424a84a11a3e346c5cc803b1b0e1eb4398933b197d01de5cc809900ed116e1de849b08790ef668e8d1f077a10f40808cbf093e01fc22d8c7488bf1e8c3a8845f001a05ca24fcd1d197e03dc21e847501322e6424f85131822386439887bf09a215aa289c0f70132000431f84f9896213447a2449f9732347465f843d08ea071c263849f1821131e07b80991c3212e6394873520b5127e0e38b991a3e34740ec8cab03ce258203fc1150096067403f445b810607a468f8d1d0202026400f8167145e071c08b8f391d6632aa21ec1290202347c00f894711820dbc85c834d1276247a1cec5d50f924cea1cdc01f21b508ce02c8efd0112045c43d841108a2199c11981d90c92272a119c0591dfa10442288667003e3182080c0990202347468f839d0736346c1198c7507e210f422d81ab116d116e0808d1d077a347a21ec1011a3a347c1ce839b1a3608cc63a83f100c232fc07b85d903d2116c68c843d0046270a22dc1011a3a347c1ce839b1a3608cc63a83f1197e17640f480f700c2104421ec2ad18aa34446918c6709ae0be439143f180c2000424184891a322e642ae82a7055a06944278cf51a22348c0a98cbf01f2135c17c86910bb207a45e38c111f6612c46154233873a347c0808d1d000208cc24184891a322e642ae819d109d08ce68f81011a3a0e741cd8d1b0ade34842e98099116e06745cc8d1f02023474244839b1a36154404c856f1a42174c2cb879b046632fa1cdcd1f020234741f8853f1a3e040468e847d08b60e740008c750af61bc421e8b990096021465f81590bb20e6c4a5897707ae0d3c4c3443d97aa32fa1f8c3bd1a3e040468e847d073a154404c88b70b2e06743cd8d7717310e7623a8d1f020234742a88099000214fc7958d1b073a3f4478787d907e10e760808f2b1a363d5c23a8d1f1a3a154404c80010c7e30441ce8d19093e0fc65cc8d770f36165c1dec5d9197d0e7671280410972180a1accef1098d0406787849b02022bcc0ad41018002040468d84e51e1e10f48b08dbc850f0b3c14941019e1e347c04c84bf182204040ca8221833a36e2080c4d9097e304465f80651a3e12c42a8800118ea088412d84810201096e65f8c7503d203a404c81ab054e0ab467a8d11007e313c16787370e66237c7218d0905e63c2468b86511a1d0886206809900fa361c75a8d210f52167427385cf1bae07fc0fccf09195506565cc81838902103426c914d1c31026604c8cbe82c3059c0b1811b0abd056e799852882031f645cc40e59732031e2448d1e81330264289409b89721e8204cc25b173206140008099023a1f6468f81950136312204cc0991892065468f409984b62e640c280010096045400f8085145e02642b481608133061412d8b990002012c042801f022a28bc04c80c71fbe438c2ba8f0d0d9e0f1a063c115030a096c5cc809b803e3c3c517409989263c3a040c01f02cd01fe00f81688003031c06580810d9e32fc0008c1101f62e6404d81c700fe06140c983f118920d64028889480ff000460880fb173203f4688807f1a4232fc04c8d1d09f2039408f81011a1d047e02f81ed09aa3eb43958e968203000460880fb1732017c07e8d1100fe348465f81ed013234742eb84d5010203941de8d17016b0fac933409b8002304407e8d1101f62e6403f8d21197e07b404c8d1d09aa13e4072809b0ed21dac39592b71a1e02d445f913500e6346467a80330c6902d60408001182203ec065818506c20fc204dc001182202d407e8d1101f601fc6908cbf03da026468e85d7010203940658221043a0fac0c28d17073a0fc2000c07f1a4232fc04c8d1d0bae135427c80e5023e140c3db87b50f761cd43b581010442025c000803f006a048c67a8b99053e344418f809a8203056c6248cbf0202032c0e381cb0871056e04c8d1d00fe348465f85d709aa13e4072803d039e047c73d8096823f026425a8d1c820301fc04086d50b3a16ac04c8d1d00fe348426a808101960efc68b83c306c207e46878101182203ec07e8b991a2232fc95b85d707d61dac7f7818507e1040604083bf1a2e0f0c687807f1a4207e404c8d1d09aa039408f8d11020232fc5cc805f050e4c2208fc081023e071c1e183bf1a2e3a4403f8d2103f2026468e80e503062e6465f85d702b60fac0e7822318920614025818a8307026468e807f1a42135427c8035263d047e65f80991a3a01fc69084d50102039406585d703da060c68b811f18ea16fc3cb876d043a063c68f418380fe348404c8d1d02b608841f58d1102022e6441e8d1e82b701fc69080991a3a13e43b687bf1a761c0c3478f9d1a45047e08f81ed073a060c2df81850f2e1db410e40b58132347403f8d21197e175c07d80e518ea2fa45e987690e5602d2083c11318e901fe04c8d1d00fe3464083815b173244cc39887bf1a3e159c65f415b820e01fc68c808109f2026468e80e5020203ec0ad8d11182232fc68d84b90ade347c63a85d900c207a42768e9b1892348c02586250e6e1ce472187c50ed63c242cb8bd3195615440e3835b1c99189604086cf013234745798c6d1f1e071c0e582c7059632ac7aa8d0e820f041c65f815b1a3615bc289cd1f031e31d20adc07f1a3203ec60880410132347425c8e250f4a1ec439a8688820f) (q (ReplayFast.packedGroup 6 0x10463a80811a32347c00183bd0ba20264396879b1e1e32145cc848720d501060408d190132012c08b8cab008201bc5cc803b1e7601da037c04b00de00040408003018230441ac863e80df012c08d8119005a044c68d8af309ca125c6ea40418236046401681131a36020468c8d1f15e611d424180408097020468c8d1f000601bc243804a80df05bc040800302e632ac037804b80962e62037ccbf0102346468f8003077a174404c800100de054c0d5872d0ed62e5c608808700a248c431f816502c6008c23b80c8832b007c0b1417382e6348468f80811a32000c04c8cbf00962e6401d8dad0739012e0258f0f0ab505ce0b780810006169c2af81730356012c2ad417382ce059402b8dd082a700ec99d411389b2347c0408d1908f20ef42e880991ea64bac3d440819a3e000c04c81531a36020468e8b771822065408981531a36136400180811a3a2ddc60883bd0ba202641108c75197e03a411981cb1f2615dc2e484388227054c68d84d90006020468e8b771822019402c8d1f077a174404c8af309022e641108db9054e0ab463a801f197e33d468881e9007e0b3c13f8d8d1a2e072c6558e4d03fa1a9412d8fd70b8612c479985268103054c68d808103de1ee2040c1531a36347c23e83bd0ba202640408b99022630449768e188103054c68d817303e6347c0018081197e26b42588083216507ce001801f1d9507be68f847d0ec505ce2a88d1b1a3e11f41de85d10132165c97887c082a7016468f8003077a174404c800102a605cc5cc8493010a0e6c0ce855118ea07bc68e85e707e2165c3e090f10b821d4435281f883df05cc5cc849300b20004042819d02a6000c1cd83bd15e607cc4af84bd1b8505ce0b98c1102a6104402c800301322bcc0f78d1d1b7a1bb41cd855d03e612c48b88293058e13d41668dd3011608fc01841f3891e36f4272805900021f54322852c83df05cc60884b50132347c2448e190e621efc07383bd0ba21b920b9cd1f000602645bb8d1d02e62e6407984890882044a0b9c00316ee104402c8153010e00c4000863f24620ef424985b90bce0a146c041538822016400183bd0ba20264000802b004a042408a811718ea32ac0f780c1182218fc5bb8d1d020e05cc3ad87bf02262e640428eff0bce230c22a411380062ddc68e80010c7e347c1de85d101e612240634107813211d42498b9901e613e2060c11518ea045c65581ef02120ef42e8809902e6390c3b480c0808334742728dd48007347c1de8003182202640208d19020e347465f81d91956079c2e881c701ee08743b687bf090613442598502820f010468c8003182232fc0ec8cab03ce0ef40e385d10132041c5cc803b01de08743b4872b00e6121c68f4107800630440ec8cab00a2071c1de800115e6041c2728497010a067463a811301622d5429641138226174457984c11b8634842d084db03e5041e0018c1100a20ef40008af31a36041c28a84c1010a370c0ce8576820f010468c84091a3e11e40328003182232fc0ec8cab03ce01440e383bd0132000457980b116aa054c17182e120e6370c67a8d0f1a42011c115917f00fa1e942a8871900fe041a0a9c5d10132000468880f5043a1da4728917f1a42139c250852c8083000c6088cbf03b232ac0f38051038e0ef40008af3008212fc4ef80e516aa054c5cc82ad093a088468f8d110a5a31d407a84e70226250c69041539a36174404c80ef043a1da43b5872b02a633d489a84811a3d054e4ef84bf15e618ac16e82e51a22343c26f92b68083000c6088cbf03b232ac0f381c7077a174404c8d1d01ee08743b4872b0082054c5cc8d2b1d2d054e68e80411a36134c0018c11197e076465581e7077a174404c81c701ee08743b487c51a3e11f41198c7500fe15442cb40418006304402883bd000210440208b990926179c0428d8102a6192477e40418006304465f81d91956079c1de85d10132071c68e80f7043a1da439580411d2d031e25886e48083031c68e4003838e000c5cc8cbf0082347406384c68083117c6558cbf00062e640208d1900b20ef468f808901ce071c2e880990002127c0728d1b09023864394872d0e6a1dac10e883d03d6348468b84e7123a1fe46878c1f1a21039624784e501c9127e01a80e715e612c425e80971b861ce4690876b1079117e046912e81cb14b46de86450fa903860728d1c800732fc0018d1d077a010468c849f0002347c04681c70ba202640ef80e11a3611f4269823318ea06743ec423383d22f4c22f876481c30164249823302a60212001c3bd0082346424f81c70ba2026424e82211b7231d40a98cbf17a61da472180031a3608cc0fc4003808234641108c75038e02641de85d1093e127465f8bd30ece1cd43b48e430eca07a40308db902a600045ec81730006363404b82c70962113c5ef852d09b2038427487cf0696144e69182f91a210106020849f81d232fa020cd1f083a127c63a80410ace144c5cc456799560ef42e88099090e3864396876b01832e5c65f4041893e31d40e380c11a3611e420484b70081144e787807e8083010404c845b0f422e642a8807e818332fc0448041038e0ef42e88099000212dc04b87330e721ebc3b5821d018207b40f58d211a2e13ac48e87fd21b24c6a24fc041038e127c39c84b7012d127e0e383bd0ba202643b58bd3197d) (ReplayFast.packedGroup 6 0x176465582db1a3a07243a589df1a31012604a8d1703ce01c402482f701c101c669080651a36018438b40499a42002469184ef012a345c0f58003189200043a087470f9e1cd43c9876500163044043804900e2071c0e480ad19560b1c0ff80e3061a3914688407183d61f3c3b2809901820382005c1eb0006312404c81cf001a1e54060821b058e34441f481768013025468b81eb1a3e34840018c49013219bc18280091a32002c608803d01d2073c006807101ca2e646dc81a70ade346c032840d19523edc0f8876501823442072c05f028101c60018c490016304407480951a2e0c140f58d1f1a4201c45cc805f0902395468d8de30e2d01c623a800b1822000c62481cf01d2002468c80951a2e0c1433781eb1a420264000804f010a069c2b78d1b00ca1d0479387350ba20a9c03887948017002468c8d1f1a420004579800b08ea03945cc81f91a3a139c4ef84bf0465039602a80010912120468e8d1b097e0392005c0951a2e0c140f58d1f000631240058b9900be00dc07781419c264cea005c0091a32025468b83051a3e3484001800115e6002c68d80650282347427389df097e1274119c30f1b8614aa0a0c1eb0132000407b85d925223c9c3df80c7838e031c7d9400b892615bc6054009812a345c18281eb1a3e000c6248099083a154c0a68b9900160184004806518ea346c1108c1103e605042598d1d0aca125c42341418816000c6248045013210b43cc879f0f5e1d3c25581410b3a071c0e491111955088625b8ca48017347c04a8d1703d60c140a68b990006312400584791a3607cc60880e9096e23ac3a041f388ea3484001910b0ade4ba2005cd1f012a345c0f58305029a2e6400581e781ea0382005c1eb060a05345cc840b000631242a98045013239543a08fb70e9a1e7472b8765085a12c425b8c11009232447cb81c7058e03047908d11001641cc15c8d0e829b017c24380ef1c26054a04acd1f1a42000c6248001040a0534273880f1a1e025468c80450aa6102c0f98b99035a017c24380ef02a61ca4395876f085a12dc60880870ffa348c7b381e703d232ac63a811d1e063db20f9c0031892347c04a8d190aa6348404c800103e6348c64a87fd1822022425b8ca5021a32aa0f9c0031892025468c80451a420814000814d09ce203c68782ff03e61fe404480871956076c61b8c110fba12dc71e41f39a1e197468c8003189200045798d1109420a9c67a822b2072355c3c48c110f660484258852b036614b204acd21029a02545cc849d040a0004273880f1a1e0a9c1568cf51a2207cc7368d2283e703d411580031892000432e8e5f1aae1a3c7728c10812b34841028001029a139c4078d0f1a3e000c624809901de0254240852f1a36348c2b782ff19e231d204ac0ef0006312401b8d21040a00040a684e7101e343c68f933b0e521cd40f98c11039e025460f82cd054234420f9c7270f02081400084e7101e343c04389df0ffa0a0416390d905e20aea0a6cd1f1a42000c62480990002347400680f70bb2304404387fd1a4607cc5cc80370082122499d907d1a321c9c398869100aa1e043df8d11018e02c4839814d058e343c67a822b057107ce156800d1822348468e80f71a3e17640fc81f31a3601940248001010e1ff46918d110ec60cba0f9c001010e1ff4691820509d607cc071880f05e20c2c6878d1118ce1a443de84a30f8e3464341841109263d420fccd1f000611d423e910b02e6346a0f9c001192a081440790d883df1f6c684878a801b000c62481cf001906ce5aa8f9681cf2e64070c2ad1a2102fe0018c49006e026427290631a3501c602d847519ea0b3c688800d0006312401e80990d5e0ab42948b990962039c7a3405b99ea0b3c688808d1a460034001849b0d5e26640f1867311dd00360d98d11017e2e64006807100b6026430b80e11a720b1c16585e283670a8403840bf854e01c60388cf5000631240d9810d1956022468e80ed007a026400082ad1a220b3c76b8d1f197e1cec2ec8d8d03421e4c05f81ed1a2e0cb469087fd03e501c65cc800318923474076803d013212e403841b39a3e003468e80ed0006312401e8099096a025c39b873d0e9a1efc0a081b3173207bc23e85811a36372c15681a51a2207ce3488d2283df003404c8003189200f468e8d1f096a06cc5cc804f0aa202347d88d1b0822124c79e41b38912116a006cd1d1a32003404dc4831a3d003668e8d190132000c6248d1f18da1cdc3a680ed0aa63c84006809a82e715bc0d3416588fa347a09fce4316fd046e63a80c583d2000c624810b00c2073c074803d013200045bf84ed0ea6390c6eb85d10e6a387c3b48b75028204fc25884b70aa23464027849d08a225bc2038d21018a1c7a089cb7f18e903260018fbb1891030607a8ebc816b000404587fd1a42000c624809909d232fc48e80f503da32ac0e485a1043a48846bf40818f5e019468887cf05f20bcc6918d0f081a02043ae800101161ff46908003189202d47d983c1182232ac2d09100816b000404587fd1a42000c62481c7078232ac08685a103650206000808b0ffa348425887d30ca101de04c80b480df12c425a845100aa3042025c0031892026410181ff18ea32fc65581c917a501068998e9f11e9000e040804b1e1e010463a80811a32347c0018c851732121c0a98cbe8097)))) (q (q (ReplayFast.packedGroup 6 0x153403b80a9004d01de8428663099218443388fb480e706fc89082b300e30e641e5406f8b963f5202dc219217a1782024c6d91fd1011615f83df079101060d7923e801b014408b81d902c5002e6d688a4801302ac0ef83b906760e5486f4003805e006c1394001997e0264000800903da002c68e800d01ee175c60880411a3201242588fb3038e08743b48071001207b40058d1d0bae026407b800d1822010468c8001009212c47d981c7043a1da4721805501620114043800318921044037845303ba044c08e8819106e09bc42040498016002468e85d70b6601242f3804f9b5a21c2024c009001634742eb80f709b607b40018c490132012472a87411e4e395c0e381c9195601c400580411a32347407b800909b607b40018c4901321044027880318e9013e000800b001a30440208d1900aa02b41638087023a4444018888b0782089c15b8d0e8093002c0068c11008234640048d1d0bae03dc26d81ed0132012463a805b00e2069469182f905fe3444687804f10be1a3c0e3850718c60872038c00b1a3a346c0b2840d1ca2002c42a8d1c80b7002c0068c110082346402a8087001234742eb80f703da16cc0018c49013200043b487b9043a088c6e581c703920c840568cab1a220b6c1709111204a44642d440498016003460880411a32002468e85d701ee07b404c80491a22016c7218769043a088c0e3885f1d220fb202dc00316fe3122027c2f10016003460880411a3201540008af3060a0bfc68b8d0f20e60b6c2618bc1069501260018c490012002c68e85d701ee136c0248507027e1ee2024c0031892042c004800b1a3a175c07b81ed01320c8411187691c862d5a020c00b001a30440048d1d0bae136c0f68099096601045cc809b083a03dc28187bb0ed608740e38f64808b00240058d1d0bae03dc26d8003189211d40248d19008a102c25985030f721e744108d1e8093016c68d84750016003460880091a3a175c0f68003189200042498d1f17320124083804e80b711d4005800d1822002468e85d701ee07b404c8001081a016c68c8d1f10aa1ea4728876b0f72031c79c405b881a00240058d1d0bae03dc26d84b30a061ee47288854809f071c7d9404b89ca012c13a8f3480971304187900e8017013c0058d190012136c0f6800318922bcc68f8553029a2e640398565157a11e468d804b1e6636da025cd1f001634640018c490aa6002402d8cab00e6136c0f6804f029a2e6402580710b3a44442b28abd08f2346c27281c70baa02640008af317b23ccc156852d1a2244dc07a8f2710c220ec192880c80e7002c68c800909b607b4027814d1732000c62485530816026423a849700fa346a038c00b1a32002468f80031892154c2ea809900e61f0403884750b2d01c668f80730f82000c62480090016346426d81ed009e05345cc85530baa102c04c800115e624bc2cb87cd08f21ec468d84ab09ca12c425b807080e700243e5892e80e33cd429681b31821016e08681c90b422dec6758d7e809f02e4005804f1732016c5cc8d190006312404c8d1f035a154c24385651165016e0018c49001634640228009013211d4039872d0f36347c2ea9046809f013c63a80e100020bdc17982f91a2e343c691808b1ddd013e05e82f10016346420580031892011400481ed0132042c5bf8f37009e2e640628c1100e2016c6884071844e0a7c67a822b1a1e0b6c162405b80120bdc17982f91a2e343c69180b50baa347a027cdd70e5a0322005c0031892013c63a8b7f1bae1cb40058fbb1731002e0278c75000631245bf8e430ed2002c04c807101722f4c2e8805b08ea00040628c11097e277c294852b067e13a428940718012013c63a80031892042c26d81ed0132389c5a980ef01cd013e005804f173201c4655808903f6347c077805f0012136c0f680990002175405f843d056901c65cc80031892260c004404f8016002426d80031892347c2ea804f13ae32aa027cdb9009e016c23a80090b6602240fd811d00e2346c2088dbd1b122f32038c0091a3e175400584db03da02640008065055a344407a80771e4e345c17c8eef1a45016e68f800b001207b40018c49013217540248b9900b6079c10e405b8ece1cd402d8af3097e000c624800903da002c2ea80491732277c16387651b72136c04c82ad1e66344429380f504fe139468b80811a35016e0018c49001207b400585d500922e646dc81a7182201c40ed808903f60a9c0018c490f2a002c67a805b1016030c6884071893a36b44784049806e4cec7328d5a8017000c62481c7039e2ddc6084009800631246908d1f0012136426e8d1b1a4601240058b99006e4cec39387510ade044a005cd210012136468d84d11a3a000c24b800b1a3215bc025c0031892347c2a9809918ea069c085910b04423042024cd1f0006000423a852f173231542b7801b034e0212005c1731b71002668f8d210012348c005852f1732012468e800d03f23042024c0091a46347c005852f1732079c04a8d1703d634840018001009234646dc81a7040615bc5b28d1b1a1e3a4403287470f260a9c1568cf5196e3442024c0091a46347c005852f1732348423c8d1b03e630442b7811a8017002469180951a2e07ac68f8d21000631240008049173200dc077933b01ca1ca439682f71d221cd43b58d1116ca002c02581ff1822) (ReplayFast.packedGroup 6 0x1b6c1e188ff18ca04043508dad03e21a3c115823f191633741c28232847f36b400981f1130a187c11f8cd7054e3ccc20883a6847f018c0f8868f03d608cc63e8385054e3ccc26e8254846725cc4548217132d08ae0318c83183635246698d6303d203a417a84dd1c29089694a8850832b36b401541558c9e05520bfce8705dd05566d681551e1e107412741559e1e110c00f80170a7e08943fb896a812b00c440c92c2802f1b6c29f86f106c2025400b815504da353411a826923d221920aac01704c6005c0bf828902a905fe1b0801b17163fc484d819482ab0a94365401b86c2006c7b992b50a7e1b6c31c838880374ad40be8017012a0d84378853f0db63b3c2348154802f02541b086f10a7e1b6c00d817d1e1e005c7678ff10456069c4134017802e006c04a8f2d1e222d7a00bc01b02fa14fc7ab866b1e1e15842248016803702541b086f10a7e1b6c0bf801b045709a436b401b8a7e006c787823300363c3c378853f045612442bd422b803608fc7f8817f025206047ab8f0f1f7a02549278511067a171c20e822b03e508fe7f8853f0abe4a6411f417f8c9e006e7f8817f012a006c335853f06c21b6c81d8ebe82ff025400d86650cb1006e12080190036025402892050c0a0bbc0bf8629055645ca12ad2b91c2a0bd417c8c7a848305fc7878017a2ca0d84378853f0af643ac2088d810a7e1b6c6a6888110e6005a0bfd165012a0d84378853f0db605fc78780591dea114c018908f082608fe00f823e827f423c17640958cd23c3c1b0853f1a9a02543099165027d08fe00b81628467124487140d7a2160dec04240258a7e052c2af8017802e05fc37880248057035c1914017802e152c0bf83650de2007c0b386db236e374c1d94025892246da00bc3b102fe1b2c01680170056009437891b706be13ac8c0422ba1ea1be4005859101750886547870080f701ec7ea85cb04810156227845500aa118a10dc46505cd05860b0921c8433007c0b242038056052c08c844483f72e3c51c8c7083f304dc8c54071837e01c20f9c01321ce097a0b0c02b004a3bfc4514057888e14cc7c0805702c107c600f83ba82c305842b241e78b6a1c2a0dcc58f0b12492a062c3d123ca0fbc19480c482a7121c0a941b39b8a459a0d3c3b106c505ce1d78be282e3095414241659b5a25c20a0c6ed07c504fe2218404823b08a46ae411b80723a3a089ca0f06ed043623a8994821704dc8e54107859e428207ec131245501ee0dc8fd50b9601ea073c61d0715031e06380e181c202f2072cc152116483a070c3610c9236b44f690330025033601c888712f103264d38325122d031e6d6897a818b0d3c8a5912b201a379427180c183da2e8a05fc3ad1f8502f66d689e2817736b44b440b9866e19c205ac24b248502c644d8909026e2482040c081121902b66478fc08153098446a40a3803e253a04ec6791d11026e14a894080a717f430c402787c2100a001c003004e1c340478053199e198c04d809d0d5a210a04ec0cd019602741aa409b80061c340298027011e198c13d4099858647ca029c02700061c346678099086e014c224881917160264223801f1fae16cc013841d0135026600186630132000c3868ccf004e194c00f841d0c9a195c22a802f204a16cc04dcdad070e004c3a28a408133015435684c880a700ac834400fa0662902001c0270cc6003c0298002812b1b648d14053837e1c043648de08007009c329800f0cc6427400186571f92198c02991db0989014e331851723b6014c265400f8ca6003a03bc7010d920f12007c663004e003c04a864d0cae01dc9068fe1210a00a436483c507be1a1a03bcdad00ed02560df8935223501de32680270cc601dc264809510861c0436390c8812b03f461840819236266a03ec0231ec101de013851b011e195c32687e91f42004c7508745120a28844de8eab1ff1003e33187010116198c2ce84b10d8e41fc2d4800f0992132c287851f1f6a37cc3d38b6505e21a3c3268dbd00ee2b7458f8af1162e08a4135817080ef01dc53a8af915b638fc9638c4e80ef01dc03e8e4714f901f6114807d0eee1e340b888d9150901f63d88e3e80ef2bb457284e11701003e36385af0782070c2d490c920fe1b6c36e80270eea443403b850f0a3e09dc5bb8df30f4e2d9400d80331a16003c56c8acf158a2b449448ac6801f1a3c685807d01022c5458f8a5b15e22c5c23d8193001d02060408b3114c62d1c57c81eb032613743b0408181ea0254040877314a902565308b3f165e2bdc0c984e103d61d82040c0f501021dcc535408180ca4a2427081ef15e901f654e8a9315122a549448a8a80ef1b1c86480270cc6210c26280cd013a1b6c162802f1ed1009e3318027210a01dc6a88e231a4a0cfc03e82ef05d2028c15f8b651f6a1aca03ec66300ee1c046a88e231a4a4214013807d057e0b743c1407d867e1b2469285b30cc60bac1e280a3079e1ff4359850f1e06193445c4077a10a1bec3868ccf00ee02a403e81c301023e8c1a28ee1012a09bc799915c812b007c04086fb0e1a333c03b80a3210a009c7d18877068a3b8405580a900fa070c4c4870d0df6198c3508f330cae0a4415382a5098a0c6c21b83bf1c9a41b449f89d3017502063868ccf0df601dc84280a3057e3e8c071407d8b5e1b54961854e804f463c86785a90d8e)) (q (ReplayFast.packedGroup 6 0xc04092417f839e3eec396876b107a309c1638c511a2905de0bf81ed039e309c01e8e8303b20b1c7dd81cf0e5a1dac41e831f07d2352c1f68177060a35e20ecc0e91f761c9c02f812482ff07b40e780e91f761cb43b5821d0baa35ca013c0dd07c206dc01381dd03be46b483a83c88153241c33989048057062c05488d7005620cc92f88d481530764015c0a9005622bc90688d5003e002c46b843302fe23448d4869321da226c278826a82ff062c0bf805d011d05fe054801f00ad02a646a817f04aa007c00580a90266062c46488cd06e61f5c32a8649176a230400990b11ef2232c00188d682ff007c00580a902663bec0bf4261883a421a0bfc2550cd600ac45788d504c2234419d82e905663b54219867902fd098612a84b1003e02a4099889303162324466800b0ff6181c8c583731de6102c02386bf045a0d4c7a785810a75095600f800b0152224c099818b1192233446a88bd1d4e22ec12a88d10c8e0dbc009834d2065095645e801f001602a444991cd119102a6054818b011d02a600f825500ba0fdc054425584aa02ac7cf841d07fd09562d180a88317062c054802b121622ba0c5c18b005622bc12a850104c202844684261805624944574255805622bc00f800b04aa098426790b91151098601588af124a095400f800b0fae0dca0c5c18b04c204a41348fff003e00ac4578711031609a46d982610252235413188d1048a47f4099426b883a3b7a134c26311a22354122906f083a22f46578f0f1191062e122801f00160dcc00f826311a200ac4578129031604a40f180a1254e2572131c01f0016098c122802b115e40348da88a884c71b640158fe9115d0986122801f06e6002a12dc42b046b491430741d98ca6234445e864d0026195c6b88bb482ff1934009402b803e002c46a823511a207641f4817f053a00aa0cec4b1019d00ae11a88d103b2007c00583e9112600ac45e91cd019e2322015c19d11ae41c40154255803e04a40c5cff1026500ae00f800b046a224c0ce83e9119a05fc015818b09620fcc17b82551726093e127837284ab0fa400f800b046a224c0c5802b07e60bdc0bf84b1119a067446481331dd2093e72390a0846b067411a41d9833a235c46a86531136007c00591a911a1067600f800b03b223440ce824f113602d40508892833b07640ce424f91aa19ac0ec8c2f11a1090635c834d0d7a08fe6509031203508d632988d6846719ac617422ba07a1c120f9c2b30cbd076646a8939115206a61b090330329067600f800b07d205fa0cac6490025062e457802b07dd060e7ec90fc82ff22f446888d502fe4664464417f91a223541b585f1019e1f5c033837282bf255c47080931211056e0fd818f03322df209fd1bd017904060db8f8a81a72a5c54686911539022e6d6821e80fb1b6c4608b28802b005476d40238116179c00b8023240e3c3c0aa8f930ca610ec6f58ff1010a1a7491186a500fa19246de408b8046005c9038f0f02aa3e4c329843b1bd63fc404285c90d4a230c069807d82fe2052011d159002e02140678f931fe201f404585c90d4a37ac01180d3810e24f2045c0cf1e1e12fc2f3407d819e19ac36d84c91b86033c33584c9010a3e4c787815512be338c03e808b01a2034c8c2407d819e19ac0aa853f0db601f432c86ed046a04fa067c0cf1e1d03ee90a80ba819f03ec00b8ff103e2067c06781550a7e056c5f786590cca0cfc73940fb9fe2033c0428155002e14fc07d8f0f243a056c0808dad22b205fc7c9815f070105fe12990cd209614b4407904318dd057e094815f244607146648937069a0dbc4a08e8902ca24e44a2415f9012179c2e481c5199224dc6ed8e8a820305547f880850a7e0654080815f1b5a02bc0ae8d710025057e0ad8bef033a2024326852882bb23cc4d4821513f904066d689e111e208544d340fb819e300c7f8815501f6336425a810102ba335c23e8cda82bb33640ad8cd50906336a0adc411240103ee0aa80fb0352335a07dc15501f6056c0678c031fe202140aa80171e1e37ac8ac8cdb243a488c0e2815d1706060c0c2818b126d0576764819d02061c74296415ba2c614a2080cdad138d03ee36d8f9302b5035e2bb88f70af1033e0428c9102aa005c7f8863f0d3a032c06780d71e163c3c90082fb082220245da40d79fe2033c042869d025232440aa801702b23c3c9008411101236b44bd90b9129d033e787801703e202140cf863f0252055429f841d240210445f78577019e17046d681f2819f15dc2d9853f17de033c06580851dba06bc6d680130e8a0ed2042c53f0ac2021429f814b01ae158c0aa8017020214fc2af8df5029610ec2088bff1eb9021629f855f02aa37d406b8563010a057c0a580170ca638c48ac8d2503e236b407d8095004610447ae88090d9e27cc49b40fb976a269c4f092a312f5021604280fb03bd040684d809481af035c0448ff102ba052c30080171cc602240ae86ed1bea152440c40d7820202240aa80d71cee196206bc10102aa19647f8817f0202052c0ae8df5002e30d404481550cd2481c21d826f01ae36b417d801311ae22f421a8bb482ff37d400b81f11fe2076419d828f1bea005c0f88ff103b20cec1e084030dfa15f2080c33f1fe219940ec82ef02fe0bac71880171f9205541638df503e21c341e0815d0296022401881d9186a) (q (ReplayFast.packedGroup 6 0xe457140c382461c9a03bcdad0055002e14b82ad00160ce40c3864f004e01dc06a80df08e2030c15580c480ef002c3648077182a21d203bc1870c9e009c15680e10016034403b81850772201480980c9164d01de06881870c9e0ab4005834706721bec0d885d105420aac56f8a5d00ee100456581c71eea223203bc6fb0db61bfc36e81670305002e0c3864d0d92002c126807681930a8430d8a5d00022b7c079847f1d262c94393862d1c66444c5964077830e193c01382ad05562c9c0648a5c801701dc0c381050302081410081fd05420aac32782ad03461b7403e8aa715be29745658abb0ba2063401c80ef155a002c71a81c92171068e01386d90db62774809817b03462e24593846f14ba121469a8b2283030ccc1f340778556061c082818116420b1c36486fb0dfe36b41e3807705b20b6c53c82c3058a09bc156829714ba2b7c30d86d90db60004180822904f2193c3bb82730e6a12c4694426f857609ba162c6d913890b0e36d83d113610aee327818684df1b6436d86dd004e10a4591844f114609bc86d81d884df1b2460a83330df606dc19e824985aa171c2f541819b5a1b6437d86ff1342266c03b8915133d04160828181030e1b2412441058d861b24082830b061239c2082c0e1030e1b24144864f0712041444881b0820b1b6436d86ff020a030c06a80290a59030e36286c30186190a124c2ab0c8106c6155807c830f36b407082ab0d0a108c59640e1855a03820c1c9d3044104fe36d811180fe0762070c2ab14ba1abc32b8b27004e03262448b28818f016477e40c594ba02f6593847f1649028e2c285b5030501ee37385ef08ba452c85c83d11af60fbc8f281110d0219fc0c38b52804f36b401380a280e72ebc0624027804e0e0403d88f1027e02f40d8899900e627b2013c1b1133201ec4788027134e215c070860700ba245c0649065079e092409490b9018d09260f181dd011a06ec7e782d705660914010884881c306c4013899900f623c405e80e1122e032412583731cde0b5a070c0bd0362266403d88f1004e269c35587eb079e25ec1b0833513d901ee0d88999187627b40d88027134e04fc05e80e100f625ec1b0899910a63b5415983c5079e09bc385870707de0ca426d86b9040e2dc4124836c827f01ec30380c681c3009c4d381b1133202d4063807b804e269c0d88999127227b2013c151129e009c478807b122e0aec4ea813f0c0e04ec85c80e112f50aee0d8807b122e05444a7802711e2215c15d80bd01c225ec85c90bb201a04a40158245132233444e3866d21ca457c1c042bb82a2253c03d9067122d01ee15d89e10e220b0c4ea8ce5070201ec7eb42c3804e05444a788f1027642e4267897a857727b401388f102a2253c0d889990ce604cc4bd90b9250640d409485b513aa401c4ed4133a052005c0b982b302661a32013c027058602f44f6808f053a009c04782bb13d90b0e4f68027011e0174013808f05770dd403d8fd48573192463b881f0025009e0d88999141225ec01383cf0dd2406c4f6402798821c4401388571dee21d20d8c2bb1302007c4a78653017a0b0c48b824b036223c48de837313aa04a41b686bd135d06c60d8870d1fc606c438682b913b60b144ea87e912b2271a162c653017a007c4a782c3122e092c15c89db1bf6254c1b942c38362194c05e801f129e0ae44ed915913aa14dc1618b551c1e271c10f91d50086462a161c8f1036245644ea89ed0572276c0d8801f129e129c8c689c7083a38820d8c2bb134e0ae44ed885313c206c447882150b6a27b41838df10bbe06bc1ea8a6f07e6129c74d41b18572276c4f082bb003e253c1b081b1122e194c2da80bd04960db435f86b90b4a479c91741b18cca0ae415d801f134e253c42b83810d5602ac1e780b903621e0a15dc0a3058625ec37482b913b60d3c15d8e6b13a90b0e3298bdd01790aee161870f0d4e0aea161c97b134e0f4437482b913b6311c15d865312f61ba405e82b913b645644ea8537259627b215dc97b0ca602f448b801f234a253a15cc0a305720aec462808e8577194c47882b9122e02f48de922913a90ae605185a313da194c15c80bd0006271c47891cd019e275215cc0bd0006271c718919913a901ee2d985c10b96173403d899905760ae447842bb837e011487b8876857305444a7913b002639d44bd90b9206a04a480389d480f705444a7885700061c3c3298e31138e01ec05e89d5239a23c215ac0eb059e0caa14fd035133d0a3e14c8b2884ef161c13b428b855e0ab41fe4055a3b60152142cef5099502de05b8fca820f041c1b940c1a29644ac27183d1069e0fb41f7900d1bca03d4060427f9b5a26c2029c43b00a509ee3f8825d84ba0a2a13bc58d2495080e1b086db0a7e3fc46f580171f26080c46742758d8a1b643e141d983b22ca2139c529089e19b410f8d6684df0fb44d3426d837e31dc6c882c1014a0e8a135c3b9005509a63f8882f0ac1098e5128c3d136509563278012843b069c5af41d980862a3a0e7c6fb08063c4a0bfc62d0cb105de5a883791e4904960c981ed039e03a47dd8727184e00f4741805f02ee0c7c092417783da073c0748fbb0e5a1dac10e85d702ee00f40e781ed1d060fb415581ed039e03a47dd872d0ed620f401e8e830e5605fc26d83cf00be4c24665417f9f7603a4393805f02fe) (ReplayFast.packedGroup 6 0x61436d86dd0016096408a8ac9031a2a9206fc00b0db21b6c36e8637162a037c7c48dfd00ea3a5456e8a77006e06145468b1102ee45b40b380ab08ad037e00584891635019602c80290016299457d8b1915ce165431d845880b300a402c8299164d016614c8291001606c402c86d90cb211d45888adf00ca1a1459640c58db21b740bf89b6817b1b6452186db0dfe1b748fa8d13164613341c84059836200a4319805880cb00e436e869102ca0be436c86db22860c9c1258731148628643df86e11ff6319a02cc64f053202f4013403f95da2b847a48aea805300a423a803f01be0164574849b092a2cec0c08065051e2bf2032cb430d861b1c11e8065169d016602c802901be041408e849b018a061c23a81530e4e1e8c719812108ea002c0798b1715e22c5420480ea81e711d422c80f319862bda0c3c0df00520164082811d0936031423a829902a61c9c3d18b2519862c8a0a9c00b26760c9c564412188ea2b946618ae2823b125401441058052125401f81050d861b1c2bd861b1b5a010c01f8423153a3a1459641058c361b0c36380659e9215d202cc029092a016436186c709ce15d202cc029092a126c06f803f08ea193c78f8a6b03620412014c03f01be002c36c86fb004e196430d805914b6299c52a802914c211e453184e50c5a18cc5358a5708b2054c8cf877714961ec404380ff0a5a12c40908a5906220a042f4402994aa299c0058a5b0db21b6c37f844f097e12c401482ef14960534627850d0a3a1cdc966877901c6116418a8a5680b31b6406f86590c36009c032811d15d2121c57180ef00b2445208ec6d901be002c32c861b00ca18cc316803f023a061c0778fb900b2010c0038a8c830f009c01f86d901be196430d80650c5a18cc08e848703462bdc22c8e330e4e061a08ec4e500be002c58d8b4f15fa03c417c811d233e1ddc3bc8a810f6203fc7dc852d167612c409084dd161639540f2880e80cb009c00586d90db606640d0806483630a6452e40f380162c5c22c8af8807f03cc327803e830311d430d800b14ce2c6c5a1849b007203c459d807508121c9c3d18e3308c213845a7862f15fa03ae114910e807f0604079861b01be002c36c86db004e066401f8a6700cb2c6c5a1847b1676113c25f8a811652467c14c8afc807f009c06f800b0db21b6c0d08a5b14be298c17b806508f2298422784bf0962292c26c803f01d60b3c46f81eb14a50686013800b0db21b6c37f848709022cdc58b844f097e12c41778a7d059e0a4c0c2810c83332954572848115d1060606f86d90db61254013818114aa2ba42438ae3082234d488a418181e61b6424a80270c6618b4272861b0db606040cc852d089e03fc0d081a38016296c2438b148333009c079861b00161b6436d819914b62c7c578848722262c5471984bf082234d43938a7711da2a320ccc4b101e6009c30d86d90db606642378043000e34d40d0c1a1090e295c8cf8a4a800f2a2c8cf800683432bdc8cf8a7a8333002c06f8317004e3ee40cc8af7090e295a0ccc61b045210c43bb8e330f621c9c0c38a6114be29ac20584dd095a36b436d87570aa6162452684331d62067c52741878db6121c95f8b3f0b2616240c1c7571441060600580f30c5a18cc30d8a6716362cd45a78afd01e20bdc88987791c3a13746af87d1169a15bc5584153801614c42948e4b01fe053458d8afd233e2a020a6c0270db609dc97340f381e61b0c36c86c713d61962082ca6114c6295411e8a5681e7037c07980c509e21b6432c8475092a04140c0814d0a2a054c07880750e5a1cbc3b58793030603c400586fb080606640c38acf0ee62b420cccb2f0ee62cc20c3c19901e21b6436d86dd03d60fac7228f95044609fc0e38583015e05fe125894482a7002c36c86590962125423a80df018a29845298a5f14c603d48f582f703d6019420484d912fa07bc3a08e171ca21e743d89227085e1fd4256414d81be031436c865908ea125408281810016054c0a6817f14c2294c52f8a6314aa47ac032840914ba0a6452b8229030e1e3c3bc871b19264cb40848383149e067c7b6418785ee391415a82c7253e292a0bfc6d90cb2125423a84f101e201d4397879302fe060e5728ae1158a07ac3ed81991c721a4a0bfc6d90cb211d407880750e4e38cc00586fb080605fc5668acb05322b1c066932d07062a7c0cf8f1282ff1b6432c847501e201d439787930e5a1dac24a817f16622c8414c8af5019a0bd41c18f13033e2aa426c8e3a82ff066407886d90db60bdc0f583eb1f2a088c13f82b5038e17442c1817f015e057430490c08303299c59a8b4315aa03c417b81eb09b23a8a0a9c04315d2299c59a8ad505ee0fac0d08ccd032627ec0a98a8082ff2cbc53d8f951c8a054e0e382c7197505365498a9515222a1c5268a9905ee07ac26c814c820b002c37d840301be2c5452d8b1b15922c4c56e81530e4e38cc588829915e2324c9968383154a3c4c021819f151903160628a61008e2952079c6d90936196206fc2a501bd03be36c86db091e3bf206fc0df1646297436d849b1d82009c59284811651038617a827d064d037e06f8a5d052200040708495004e121c59440e180162c440788b2d0db21b14361904f164a11d418140df81aa2c9452e800b162203c43b940d58db212540bf40c9964612fc53c40c58076))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac0058595030a3a5439387a30bde439c712862080f31a44562800b0dfe0b1c174863d056617bc32f8e370c1500de448803700eb1b6c0a440378db61b7400980371e2e2ebc04d40378252002c2ca81851d2a1cb43cd8727038e0774666803707822cd42ec859a806f1a4401b8b0115ea2bbc7a4811f15fd00de348878100be0bd4091803702ea00fa01bcb05161e3d24586403581be002c02c80eb025200a42ca800d030a3a543938e330eba1e0401983b9000a025c57d8ad315ce36b401a81c703ba333459983c116124a84349403580161b6c37f86dd1e2e0c941f589cf16660ba41e08ee7158100360198005005203ac06f8027012e016436d86dd001a00dc152864f006a2bec5698ae703260334015838303e2274c0a483e9038e17445ce40358016165401b80750e4e017c37d86db0dba1a4401a8ac7158a2b6417a80cd0706073c4e985351e9204742f58189029200aa01ac19300ed003601982a500660014005802901d6165406f8027012e016436d86dd0c9e01e4563803515b62a2c03a81670e4e1ca40e387510e6a3b5c53a8259001a045455c8aa31d8a0634853802a80f30384005859500be1b6c36e82f500f2059c0698a8715123e2406687270706048c0e78f49153501e617a80e10d22002c2ca80270d861b2437d86db0dfe1b740908ac515da2a240618403039e2b841d281eb07d6045403c825902d23b0c0538a73020a380c4d440c3958a017c29a8f4915422bac0618e988243071c17a805f00161b747c480cd0ee21c9c39683830ed607c40e783e90a6a04747248ad914e23d2456b9081150e00340fb411d953e2ad40918f491565038600586db0dba2bec5698a9715ce059c01c80cd038e0e0c0f881cf07d214d43668aae817b193c013403380661cbc3c987270052016404b80df01d6001400582b1004e193c0708b270d222cb400082f50b2a017c36c86c30d921b6c36e80bd15960cac09182c71656216c7a4905316420e7c6c18c5b154d00ce0148059012e037c075800500160ac4013864f01c2165437d86db0dfe1b7403a8e95006600dc110888f02d103860058595030a3a54729872f0f260914005859501c21b7400082f50656041408e877d1289047636c89a520ce26da082cdad0025038602f80bd86420c9439787930e4e2c9c5658691024639145968b2b1e922c82002c00b005203ac2ca805f01be009c04b80590db21b740b280e10562193c593800115960bd42528105030a001405e90b6820b002c7298b271596048436d89bf04fe22b44dc858b1c05038636e8165001600a4075859501be025c02c810505ea03841f483ad066227943c7872b1f1201d401b916a81c3025c014805901be03ac08280e11e260e0c066811d024e04840a9cdad137d049e1528ac482430bd402f84a507d6380437d802b042e17b451e411d854a2b9a070c0970052016406f80eb020a0bd40058595030a0ec474a87270e5e1e4c19689e5023a2b4c3ed81211c020382090c6dd02ca38cc2d985e7201a1b740b286d90db6092c22c8a19148628c43758ffa823b025c014805901be03ac08282f5001616540c28e950e5e1e4c198872700be0474090823107dd04861d889e50016165417a81851d2a1cbc3c9912b06610386005859505ea061474a872f0f260cb416386dd0db2038208ec00b005203ac2ca809700b2037c08282f5030a3a54397879300be12943ed800b005203ac2ca809700b2037c08282f5030a3a543978793065a0b1c36e86d91c020382002c2f51d2a1cbc3c98331000a44ac98341058016165457d8ac7020a047401a81851d2a2bf439885d909a23dba08ec0750e4e1cbc39887510f261efc3ed8d3b15ea2bfc08e83b11a662c0417c84d718ce35941058ea2823b3c4c1c183971cd22a8a082cac7004e002c37d83e90772100c01a80750e5e1cc43c987bf1aca34ec5808aff0c9e3d2201ac6d90db61b740198037007600d401c8a8b15ee29d456d816902ce00340bb8f8b1da503865218eb70dba059436c8a43020a04748d280e0823b00dc43741058db2408c52140bd858e36b452180bd044e469498340eb81d600a453286fb0bda299c52985d901e736b451e40eb81be009c04b802914ca193c348868514d5037e04b805900521b6423a80df14ca295c0758a6101e6295432c82290c3610c48cf877f14961eb47dc8a6309a6049a079c0df0b3103ae01480df14ca120c53340df8052037c0758911169103ae01480df08ea03ac1528b2681d71b6401486590c3603ac5a0805915f6025c57384590efe1eb459c40eb8db21b6c227802900b22bec04b86ff08223ee48ed89cb14fe2b9c30d919e81bf11d404b80590db21b6c242847f01be2bdc57c844f1f723b040d284b114ea2b6c58082f90d22391a06fc47f090a037c1528b230db63b0459240df812e122423a86d90cb22ba430d847f0912121423a84590eee1cd459d86d90db6113c2588c4f16863ee454040978052002c58c8a5b0b2a037c396876b012e03ac07981c7162201dc005819f16362a946518ac881e703ac014800b1632296c02c8af10b2a025c36d86dd02ce002c58c85951622067c58d8aa515921fbc0f483ed00f103ae0058a8d00862c6a04bc0df0e521cd40058097151a065c58d4097830a002c36c86db0dba45b40b381c701d629dc01a8c6d012e2c54258845681d7) (ReplayFast.packedGroup 6 0xd600f8dad12c900ce6178a2a801710ac3074007882a17f42ff844d01c9001614e80a08003001436d800700fe001401b8000800f001415781d8800300d40138039000e001400586d90db62cb458882f900862c9c0008b2508f22c8c01d82a7089e1a3c56f84b11c8e0322000c00500862c9c081803f004e00cc2728b23054e002c5888adf000a0a6c0008229030a1b6436186db0dfe1b1c09f8aa70af205e45908205101e0ba45818dad059224a421489208087009c01c847d09062c940198b22807f00e400286fb0db623041be81d88077001c00286c3053609d201cc005055e2ca201bc6c30d8e12642bd4007800e00d615780048067001436c86db25c9001e01a802700662c9c00386d90cb218b4592847d165100d60028499000a1b0c36d86c7022215ea019c005094213a40028103000e002c58886d90a5a0a9c06a865915be2c9414d861b0002467c22c80c90efe10243d68abe800f1a8c5938b290066001c5924033800a069424c8b230053120c013400788fa0032002c0070cae0012003c029000e15bc01b4007800e00cc013803509021224002803b0a362d0201bc033004e00d424386d90db6001c00280370a36113c5558acf03d2068c3518b3f05f2064407884dd12c6046c57b829115c500de00586fb0dfe00e2003c033004e00d42408029000a002c36186fb0dfe1b1c01b857b000e00e635981a51221001e36180330db61b1c0148027006a120401b857b00861b640a286dd128e23040038967035603fc43780551225001e0198027006a1b0c36d86c70052120401b857b09ce010c243800b00722a4c54684bf1e2a3b048c0861b000e480a01cc033004e00d40148481006e121c00286a30d861b6c363857b00861b640a286dd128e009c0dc800b10de244c028889d01de2aac59f8b2305f2015402c8ace806f010c36d88c10ade2a540cf8b24806b00cc01b8039149e00d40218a4d033e297201cc00b14b6001401b80330d4629ac17c8061005200fc2e889dd0b82294c07a818f03d213745a98e291e4e042401c8a50807f00cc0218a4d0016296c0028037004e05bc01f8a610d4629ac17c8a5d0db21b6c36e81b9128e051413b86f314a6419c489805100aa0166055816b09ba04245a9405580161bfc739405180161bfc0288f9a807f00cc36c86c30db61b1c021857b018e293201bc033004e001400586fb0dfe1acc532847d0906298c0d28a608067299c014800b0db21b6c019803f16362cec2278fb9082215bc2588a811a6a476c5588a99006e2ba201fc00b163600a40198027090a2d2400286a3169e13742b78ab105f22ca41528ae91c762b5201cc1c7038900ce01386d90db600e4019403b804e1b6436d8033889e00ca01ccb43004e11fc01480050d861b1c5a4851b0af6000c6dd40298d861b1c014857480672c1c23640298df617a402f8005005200cc02c80550d4600fc0328b4f167600ec01c84e500ea136c01686c30d8e15e414c8afd00f2399c3818b3480f306143b081ed15a9019601386c30db61b1c24388c1008601942bc40758c9a11ca032c19f1525015601c8059006600a400586d90db6113c25f84111a6a476c02a9203029a2a0454c812515a9017e02c8027006600a4278800500161b6436d8b1b0902068c58b844f08223b0420d851b00aa053201ccb4d00162c7402c8027006600a400286d90db6121c2408b3d168a113c25f8ec10962146c541803915d5016636386c30aea1254014403f8052381401380330db21bec36d8b290bd2121c240807d16462c9406381ac807306e41434037859e0242019c6c30d8e15e4014803314ce00d60058a5b000a1b6c37f86dd0086293408a825920a6292c1778a55059e225c0868521004d00ce52e819f200a299a014c0330052299a019c02916920014006800b000a1bec37f86b300521b0c363848500662cea014c6c30d8e350c00580350052165407c8a5a806b001453286fb00161bfc35986c30d8e195c0138911006706942ba40298df617940148a69006a1eec3b586db0ba6492c36e80bb149e2974019819f14a629340f6813b177d00d62e984d5000a1a3c36c86db0a12141c23a8489090612c49684033800a1b6c0874029800a1224006c657004d001606f80eb001600a42ca800d030a3a54397879300660ee41d88005004e025c02c8891006a193c01c8037007e1a4436d86dd00be0cac17a82f716022bd40a480fb1e92379a02fcdad018900fe02c80df006600341d883b90052224401a8039006e002c03a80eb0b2a061474a872f0f26025c57d806505ea033419586eb0dea031201cc0df004e002c02c80750c9e00d4006802901d616540c28e950e521c84393800500be025c192803f00722bec06690b91a8900e604b80050052037c006889100660ec4075800b0b2a061474a803500be1c9c6d683210dba00e407d84f704161f3a01cc0df004e002c02c80750c9e00a40068097000a03ac2ca81851d2a1ca4390803500be1c9c01f803900f236b40098ac7014e033203cc32501b60944116836e807f0c845628ae707d61a44091803e80eb0a9401940378dba01d44a2916b12e500d601982a50052037c013800d112203ac0058595030a3a5439387af00660ee41d88005012e016436c864f006a01d40098037158e2b1406680790a0a029e01480df001a001404b86eb0d22)) (q (ReplayFast.packedGroup 6 0x19e049804d12020fa40768d95015e44ac4cd8017143604ec03340ed8126004402689010222043a026c3e9024203b40268f8b024d03b60908133148624a483281210266290c4948a411272266c1b086f10ce621e41e783d507a648441e283b1056600ac19286970d1a0b4c168865f01da134409a812b081e08bc7174123a31a195c10f410da1f24282007c5a3021a28cc04989b7120225ac007802b01bf04c485c899b246648aa007c5a3120225ac04989b7001e286c09d81732371003e2a0896b200e4a64094814710fa42e41b7899b069a037c007410d8126242c4db40938b4624040498123041a234400f896b021a42e4639899a801f003c0094123820e168c480810d2172266c033c06707dd04362d1810c812705141e8899b06c20f3c519801f12d6024c50d927d1eee2342049ca33028a0f444cd801f12d6168c1f4890110fa005c49481231486000c4ff80931256087446841458b4628cc6f8890082131c3c084413f936e406461c89b682430514090813f07dd04865198121028a24a438490650e2a45f209fc14d1466085c46883ab12d604840a28149027e3e2a0a4ca4113fe42ac09484a7029105364cd86e9028a28cc9178145002244ac2a385b3027e16aa0a4d129002105160a28085011d05161e783d113360d841e381af18a6004451981211bf6286a09fca33035e04fc0a0c1bf002104fe2da929d245d0136093866b015626dc0db887d003e25ac3f586ab13360f3c81382bf009904ce462907104bd049e4ff88c504ad0496253801082471f844db41218ba216cc7ea8d94823f290c4ff84fd0ba2168c6ca85da823b286c2ab80a3120103266ca80c9004e0474374917d1cc2266a08ec7050cae290c33a8254819311d408e899b0dd214fc6ca887d04be3c3c77f929902c20d9c06480130f22290208ec3b7178a4a9208dc537148237ec0d791a113361ba47d78705079e196c66491a712d504461f4907114862904039899b1fd6004c0118a1b027601d429288d0821f167412f410d920204a409d9007143504263328058820f007c4b5410398260d8413d90a881ff3e9413f40f19ad61684658405f80be3b62000c0010509012e000804a81df000431340eb800232b2072c0010281038600091f681bf000444040db800223fa06ac0011e5d034e0008b54819b00045b140c98002233a063c0012235031600089c8818700046a040bf80023fd2056c0012415029e0009188812f00046c540918002370202fc0011e610166000870080a3000436b404380021b442cf403f87720c6201bc71100a900ce3398e8880370f3c20b40119b5a00dc00d89f90066289c0088043085600fa021c033144e43b4515403f810a283201bc01f12ca006c4fc8033144e248c125836d06e61af4094860f083a10ac2b28a0c806b109c00640338ca628b400d803f13f1006e0088033145a194c513801b1456028487e86b123de4182019c0010066289c3338a2b0ce6004402e8923011e370491c89b280670044028829d1455006e00080110fc63bac51340119b5a017c01a8011131e28b403980368023017c6d68a2d10d223ec01a8037006627e444f801b141a04ec8c68ef31dd2473495d8425008e108435e86b9144e009c00886470f0e28ac2118ca10966406c17e8697056d006e6d68a2b1b5a006c513803700be28b443680590ce6010c91c892280ff13ec013404384d20974021401b9b5a00dc47d803500be28b402c80b50036248a019cdad10da016401981a71dfd00ce02f8dad145a23ec01a803700fe289c05a89230cd600ca03fcdad11f600d45068ee9048a463420e80590cce19541d4861880bf36b400f89650ca636b402c8a2710da23ec02f81a716be283409d918b00f710a4006405f9b5a00dc4c7805f0c36030202fc0370ca636b4513898f00f6004a01bc03700bd01e6435802680b301e46d6818b00b101f6214802680f336b400f8965006e26cc47d81312176263c03ad0fb0082393a033c04103a1019607a8e1480c301ec0604059806e016402fcdad1365016692b80590ca636b400f896511f600dc02c868f144e098c6f882f700be283409d91cd049d017e00f8dad11f600dc5138a2b1be2098c17b831d0be2259402f89230496019c083405f803e23ec01b8df1079e25942f8821510d20b1c02f82b30cbe487c1ea8703060e177c0d78e5d1f8204e46df405f878a0f241a681af015a0db202cc03700be01646d6898f1366466c512405f80b2238c00f88dd006e239c03988f880b301646d688fa80b300dc6d689b31b5a289401a8dad248e00dc1b082151be20f3c1ea83d3078e0f140d782b310d228ac339865f03a2098c35a85f70bf204e409683290cee38ba02ac0011b6100e638880be806f36b401c80371456007c4b28981145a19cc09940399246007c4b280370072289c0d48a2a80873fac00940398496408c73a8012806f007c6d68965131e010c5139219006e009c0aa8038806f00dc6d68043144e0154515867321a208cc4fc40559b5a010c5138051803e25948338922807336b400f803912c9010e32a8027000236b43248013008627e433380511b822892028c69f006d010e6d68037007f19540138435032900ee32a8026806f00dc923403991f6263c81a8a0c806f36b401b8035144e486c1a18665145619343068679002500de6d686531459) (q (ReplayFast.packedGroup 6 0x6c66d68272813736b404d415d9b5a057207dcdad01f502066d68080816336b405841ad9b5a0a52035cdad00d506a66d689d0834f36b475b41a59b5a1b8a0d1cdad0ded06866d68f3e833f36b439241999b5a19b20cbcdad072106566d68f16832736b482041919b5a21720c5cdad105906266d68806830f36b440b41839b5a26d20c0cdad13ed05fe6d6897e82f336b448c41779b5a255a0b7cdad140905b66d689a882d736b450341699b5a21620b3cdad11e505866d6890682ab36b446d414d9b5a25120a4cdad128105166d68a48827f36b44cf41379b5a222209acdad110904ce6d68972826336b44c5412d9b5a2482095cdad1265049e6d68926824336b4487411d9b5a206a088cdad132d03266d6890c814736b447440719b5a242201ccdad11c100ae6d688e4803336b451140139b5a218a004cdad0026004408880c9003628ec0048a050032009c8ec811c803336b400980110222032400d8a3b003e3a2400c8071005500666d680c90026044400d9041002222240a18019007206bc6fd8a2124c6029488f40399b5a00e41e780c9001222241e381dd03be1dec1e486d50d9e206483a83fd1c1a18c201ccdad0192044400d8013208237e401c40199b5a004c00881110192006c51d8889003200bc04a81af1f4a0472004cdad022203240098011003628ec004802b014604760428a20819336b400f8e89120a044401c90bb005603248638a3a819336b400f8e89120a00e40098111217600ac06481af0dd2004444485b5245e1c141e7866f078e0d9c08e86f70392177c2788eff1e02281440e8a488193007c7448039069e03241b7411d803e3a2485c8038819336b4482801f1d120444098802b218e36b400f8e89120a004c0888131025a04e401c8011058e221451d904101921ba40e9922f0bbe0f641eb8dbe819336b41a786e90022221451d90410412084c917870507ae40342d2853d09ba38bc7138229071d00e66d6801f1d1204444cf91a107ba06bc0b9802b0192241407e8039147503266d6899f02e600ac00f8e8900260044088801b147601c604290ad144101be84f8df88027091c6d6811100de004c0158905026242e403840139b5a04840378905023a00340098a210192281409391cd1d11049e1ad8a6c819336b40098a210242047400681110cd600dc51d80c9099e15ca009cdad022222247188a49024e281401b8f571476009c34f801302e23bfa093cdad02da3a240888e31030a04740068889099e33444cf8a3b069e049c0aa8dad149213f408e800d0b3a044416383e9004e109c34f869b21a212bc17c89fb0919049e1b8812923ba400a090cdad0242091408e9241001904860378245048e047e6d68a211dd22412038c4cf133d01be6d68111111206fc02290f700e202948a2806f01c501c66d68111111201c486482c10a9d04766d68111111209b408e8dad120a044400f833b099e36441328c770c923a244cf8c911b4242ec13582b0823b36b4088811f1d12048408e90f2824336b402e812903661bda08fc341087e054208ec4cf0221044e6d68a3b0022410435d4111803e36b40888a3b022624148da899f1d1204740158a1121722e4c510411d9b5a267c37487111bea3f2c01f808321fd046e6d680a11dd60032089cdad022228ec8da899f1d1236b444490bb19a200aa088d1b5048e36b42e8808f120a04445108dad053d04466d6899f069e17440478905126214fc088811314923fc40948371049600349038a051a0e157a089cdad0e1e194c906800d140a092c3d541119b5a0d3c2e8808f120a0ee485a802a821f42bc07140c9804e3aac2aa40a99b5a267c33989a0810736b400f834900660cec083818301920034125808322d200aa041cdad003e0d24019833b020e0324006824b0106060c1dc8bd91dd202a2083cdad126619cc49840839b5a0d242118649010503266d683490c92108a041cdad003e0cec1a480330306108c0068107025204dc01583b9010615540648026810736b409b802b0252154c0d6808322aa244a083cdad001a0cec720864f004e244c214824b232d00ce019816481d706f400840df86c20142064c0830a7102be2d68010812745bc06140678b52004202fcc7f0021012e4cf84a712fd006e0248085202a431c19d8c410a6a1c4400f8037091603ac02f821b013e029400d852d12b9006e2e38ff7009613a428c8658801f10a405e400d801a007c007400d803626dc033802b003e25ac00689010126037c51940938022006c4db8093006e043a049c0670056007c4b5800d120204c400d89b7217246d44cd400d803e25ac033802b0036003409f899b14220d3c9588a1a801b023c519806700560044042811d1436044c4ff811f23b20032033c01b136e21f46688011003626dc51980c91b2a046c50d404d9d5e1c1200dc10700ce024c50d804d1202006c838812280cf01344808093143604ec033892907d228cc057810c8127019c4948093009a24041f48111146602bc086813101922342088c01b0e1a04447f9899a822301344808067125203b44688e7f00ce024c00d804d120224a407688d107620d84088870d04ce3ddc1e783e52156204c2f9401b809a2404033892901da2344521807320ca006c4cd4111809a2404033892901da234443e90711dfe290c03981a7133503b6106813103c1) (ReplayFast.packedGroup 6 0x2f3a06fc6f101bd044e014917b029900a6001807100520594832800300e200a40b283250346057c16982b3079e0f4481381488053000c0148653001a068c0af8177239e044c25d84f11f4d068e00180710052068c0b28325212a179a0d1cf1d005300e405d80291cba04a403385b51f4a1694285812e80cf03640334029835e02bc0018071007202ec10a802909e60592014c039042a40246e486530cae1934006802921ce0412013c589004d067e27f8026833b160401340118b5e00420c9c5b1002105e60e0801082df170c008415d8b8a00420a2c5cb002104fe2e68010826f1704008413583860042072c54d002103662a38010809308e402440bd803643a205cc6650171027630080e480930a0c11d40038092000c0b240498092003434780d9001200cc04e81050dce439c09a822b033d027604e80bc826b19ac1fd409d8d1e00cc024800d0012434404e41258c9e041206cc0090092004400684a7013b08cc0bb4075a5060522024c65302ca19240248009020a05dc092884b1f2602ea024c653006601d4024814d013a452c0a4409d80120d8404e80a1a066041204ec361031617ec12e90a91e9a010a03ac65302ca002403a81b3029901d632983e90e263baa001c0090212194c0a6800d01b200e405082b31daa027408280030022129c0bb907100ae02ec10a90090c96251a001c0d90ca60034004800300ea015c8cc812e8143042400680390be2053433280f707920f140d7834d06c2052437483d122561b042d9813500223f5c00180bf014202ec12291931f8104d691785370176456409740d981ee03640088109029a199405f80bb026a40fc0a4413581ee03640088665017e015c09780bb1382445a020c0411cb9033e85c817e814f42e40bb407580ea047a04bd011004d01d60b3807502fe47b481a818080eb0d8403a800d00123fac0828547215101d60b3807520520acc0048097021244840b54097801217c40bc824b06e63ba4307812922be060203ac167012e05740538181189a06bc88b83cf00e9029e30385411b6a033c0bc409782da025c0828feb0011025e0b381910c0e0d84053809703024634882808a812f1bbc2a08f8d012e477c76881af0a8a01da08fc01f02ed029e2a680a680f701ec8734113884e009a086d0b90191042e0bb824b02f103de1e7864d01eb0414076d0910011030e1f6816c816b0da42bf40a1801a01d465780788127194c0064079a49609fc6f891c680eb05741f7816c80af194c01dc00923f20032010c06102fd002602b80090ca60512004c02100ae19a401d80090d1e008c8914057801201d401d805702de008402a80230e2501d602b816f0012008401d802300ea005c09f4057804200ec004819c804300243aa8e5b0126051402b91270042003405a824680431954010816f1cb600243aa8093028a0c9403c40579cb600243aa8093028a0c941f68e5b00121d540498145064a00ec1e783d1027e0d841e282b300ae003486b82d11d120914151405780121d541e8813f06c20f3c1e381bb007604dc3ac9204804300ec0048755026e015c89386a901ea0f3c1e8813f0142046c0108099001a1bf42238f9880af007c0e3803b0126051472d80090eaa3a2405a800d1dda015a049ce5b003e06f4744407580121d548958003032500ee8248093224e00ec085813e8077007c00480930eaa449c01d80111d12068c061807518e601da061d0490012024c89387551de60d340d1803b00223be472e80c3035e477a049c0090eaa024c09f83d101da03d60df824681db0b1c0048755026a007c7448093027e0f4437480ed1df20fb41f787090e0e01cc06080f5041616dc3408e1481db024c09f8009003e3a243aa80d300e60512049c03b00220d84049403ba09200ec77c80ed00ee49f412340eda09200ec07b8e5b011e41242ce803b032600243aa8dfb035e3be489380ed1be2263474440f781ee16740c98ef90a6e00243aa810d224e1694020c0411be1043607b859d03260eac7448dfb035e48fc004875503263be435583ef215605bc094811303b617642a988b481ef3be40048755207e04fa076c0090eaa00ec77c91270346039e10a810c8077091c01d80ed001a039c37380e881db396c1259245023d039e0048755209214dc01d8e5b01ce04fc0df8361079e174409a8653028a13cc07b912701da3ddc03b40f787a60f541e781c7078e06bc6fd8daf0e0603da08fce5b2092092c437811f0c1e154c1ab41bf80121d5472d9065028a06f632990670019039e1e886e901cd00ee824853700121d5401d813f07a21ba400f8e8901cf1174060834f01ce1c1a085d035048d03a63248104807700248248755003e3a2416385d101d2034c0a2803b0d563c8c0b781050c921494006810b00ed00ee0e380090eaa3a241b082c7026a0f3c1ea83d3078e06bc6fd85bb0e0603dc1f983290e921ecc0de840b1c6e3eac2568cf3084a00ec00641bd83f206d620b807681ef0fac34c929101ee1ecc7938e3703f103a682480090eaa0d8409a9127023e068c779918d0d72011c0da83cf07aa0f4c1e381af1f9a31346d780e921a506d677986b92576227c8c685371e9e0fb41f790ab0e0e03d417c8207041a16ec0da8e2f0f8a107c83541b99b5a3b32025cdad009500366d6800c824736b409141b39b5a0ae20afcdad02bd)))) (q (q (ReplayFast.packedGroup 6 0x23c048800900460174253816d02ee01640b5402d8002010c0028007240a0014016824500a6000402180070c3211348a88049011e024420c893c80930004002802d048a014c02180070c3211340dd808f0122002401888190ca61924082835d00920dfc12140078da6001a016c01f000200b4002865300ba3fc40948373029a05948328d9f079e40bc05240ab92a201da052c14907a2053204ec0cb036e43a201ac0350469001604e80050019027e91d8104813b008c080811f00ba000400683570202092c1b982350252154c7f8818080bb000400d805d01920d84004801f00e2047481981050a4a080c03b80b1025a0256720864f004d0176000801f00e201740908095001a194c039812a812b000400f807100ba0184090408b8dfa000408d405d8166006a02cc361064a41941e783c50566435c0068649020a4a14004404b800204b400f812f0096006400d809104fe0c9402c800d04964034098836113260004832812c80b303a4000812d00960064373867500b2024491c827e80970004096801f025e008c05f8653249600342da804b1c0e253202cd24b004616d489c404b8002008c096894d069a1ae42a183c6808b067491a812480870074016c091011d008e00d8021826e02ba00dc08f0003002401680210036008c1e08141036e034c000904321be129c0224001805a008c1df802100360f040dd801d0de2010c33580ab082600044c44043805a05042538021003600b401183bf07820f3c0dd80d3003a030c02a831d01b605c462288228047008400d802300860f1415982bf00ba003401080d3003600b40a08009036e00742538ed5031a0b5487e4043805a0504010801b01a60d6c1b08003008614dc13f801900e604c2022c18d02da452c0bf404380ba0d6c001802d07860d841a68141001a00242f8836d094e0914209802fa34e05fa016c02101a601740068045005a0f2415980090be23e2c017402d9f160084016877b0036081400e804b0daa0f2c49b82c10085012e010877b00ba003400485f101a6011402580b5056600ba025c02101a6017400d802d040a2ff41e7801d001a0254025893707ce1b3c3698315227e0156082835d1c21012e004836101de0f2c1ae92c0805b3e2c010801b01a6077c04f804b04a600b429685e68097008402e804501a600341b083cb00120acc2f8802f8cbe129c0c6402d80421dec016804b0036007449b893d0d9e1f7a016c0450042006c00e805d001a0f941008b911f161dec0168819012a0f2c0a1814b00120acc0f8845701e2255404583cd020900b6010877b00360074069805d005e00b404e83130cb1012e010801b003a1b541e582c100962e443bd873e80971b54010801b003a24dc1e582c10da2077c05280cc808b077c010801b003a029404f804b02de01140ae810e808b008400d801d014a012c04f8044809703ac0c980e501290116010816f139a012a010c0210282011407b81a3078d01160108141008a1c4c02c80210282012c16f81de809705040d940218172015402e800d0012012c08480f71992445c00184a7004205b2025c0090172012c253816a817301547c5404b80aa3e2c02a800924a60024339805d001a4b042da83c907960f3c1b087090dd2012a02ac13f24aa015409f833b017203cc02e800d21be24540044055827e02e4389805524a904fe0808085035e0174006813f000b0014004413f8b6a04fa05cc1af0172040492885b5010a04fe6fd81808203129c0044045808a43dc06c813f0325038e00f800280bb0174329810101c6071411280090c9204141ae85f5094e07cc0df41c58c92038c329810100120174082835d094e07120dfc6e7037d07162fa86e70cbe0acc01181bf8302384429b83cf23ae1b02071c653020200740a080af196a1c4c0ae816f03be027c07182bf03670f2c0d1c6d5002104fe09f814510ed0626324835c820303a4329861b06ba00242fa81f318ed02be0a080ae81730154387801d015602e433581010f0503860c18061022102ce67c8015802a45ea054c7110ffe007c0018109007e00de85c836f13ca1af41a686b9047e002200ac01f006e0054001408781522dac382403781660eb404380370ca6003401f886f021900de01b801f02ee00242538136810f007c00a80b3075a052437485b30179005600a85b3007e1c4485583cf080500de05680b3075a021c00f8149007e00dc1b989250101021e00f85b3010e00cc94040bd80661c12059c829002b007c01f8711063a0d2419d834706720054155917b01c201c40b280bd0072057c16982b303aa06bc1e480b3031608141408eb9034502f600f818b068e02f40ff81be81c30cec070803f217200fc1b986491cea0202043c03f217100563888867002a426c0e2401583660fd400f81c50112021c0c48015186d071619c8711049221d20d9c33924ea06cc16a8ff6836749d40df40e18366024433387110caa03820e1d13b13c906ce19d8349063a007c08281b3001a073491e812a836748f40b2403f803e2e4c0d989d319da00fc1e790c7236a026c37480830e0d070609b917a836745ec09481dd03fe06cc84d83ad105206fe2e3887483671c4405b812903ba006c0f18c3500ee06cc7cb88a680ff059403f817683671c4400d811a834705dc0af807f18390636339816a82b7056c0fd8c9f031a) (ReplayFast.packedGroup 6 0x86004836b0ca6007600e8020804b194c1b58009004a0d8408180a0804b007400480070043006413f8939026100760008003003a04ec01b401d80660582005c0a9000b002c00280b3011d001600580050046198402e808f00420024333895b09e2129c0b5818d0d2e05b2005c007004a007401380290016198c048802d0ca600c4006402d8ca6003400380c9005646f4098400b804e194c006801d004a0dac003800b005a00c404d8131010210ac1b886bd0c1d00c61a7806106d604840ca90c4805b0dac0bf810b2019002e0138029003a00941b5803f013e194c003800b02aa04b481a80c880170034003824b005a1af41a7800b026100b6006824b007e0dc2014c027003a00940038029005a00c4329800d008a012c096824b0069012e215825b049606940938657012d01161b58039014d00c601380ad005100b60158131022200b4056817e805b032473c820f015500a6003802506d60074014809b0056044409980e7019100a60138025000e0d3c01481a5129a024a014d0b90049009e014801d13ca001c01281a121710076014802506d6001c00e81a5037a01aa00ec6f113560d840148025000e00740aa8121004e00c4093802d1efa3fb2018c007004a00a437889ab003a04b40aa812b0ca641c40914027825a04ac1d880771c82195c013402d80ee08340968187024e225c0cd805b1bee04f45ca882503ea0f4c26a8e14803b00a4012801d02c2054c01683f900ed00b61b0817d076214941d08105079e03b200ec653003900a60188029005a0d84347802506d60024022886f001a06241b992490d19011600389d3032a05f41d88e0b20c900c68da802d804a00c401680c900e60482016c025006200cc022802d000e04c48de800c805b00b4099404586d6001c0398195217100ce0158073014500c60198031001100a63478107005100ce01980088073060409d816680670094003803f03720dac04d92830b6a012a018c24106de0092014c009004a001c09681a5005204140868155030e3bcc8c5837310220d441a98047056640a420581210e361e1415b817505fa0fb2014c007004a0694096802901920d841448389012a01da014c007004a069485c4025803e00943268007025e0414329807b0019009601881650052001c0978039008a02ec107807702e60524374803322760414327819d004a176a019c20f00ee05942eb80330e0e1a641e7806c808b001c0b28029038201142d98112808b04bc0228dfa806305940148039006200fc08981d10b6601160d791a100ea0022018c029006202ec022804b8b66019a022c007025e17746cb80bd02e61ba40a440318176001c0b2812f008a4022014c007029a00a42d9812f007201c4895814906c200c40b287e1064a419427980bb079e04dc6fd81af039601a48f04031800e00a42d9812f007200c402582150176194c09b800d20e237ec29b817703921d0a025c3ef079e3dda018c007005216cc097803900ee274c106882503ae02ec046815f22b6098409b40258176067c0b24017806e000a003cf0f083a012c7f88f0f0c2e194c9038025069a005c02c8129000e22642d9836f003e0524895814c804b01640948053004a34c4082803112be2e1c273868b026e148c004835d02b601dc0ac805f094e05da018c02500a200c202fc0070b6642e40e140519e1e01640948053000e14fc146801f01ae01fc2d990b9010d00c600b8059000e00c403b81f1010900c6012801700be43c40a380070bce04dc9398936804b005c003805f00a614a40cc8d31020a04a400f86e706ba1a1407d8d99004a33bc85c85d50385005e04480770772022403b8f0f0876055c0298059013200c444c905f09d6005c40c403180b2022403b81ab00b2014c04480771d8e3c3c21d814702ae00c411b8051259e0a6c01d824280a314fc2d9814509d62fbc00484a7035100c602980991e1e10ec29f80d7002e00c40298ec70a7e01442b6828b05363824825880f048502664ae871d0a4606aa044c185002a014c02c808900a6054402f8185029e0e4c29f929902c6046408b8815079603541ef9270811314a40cc8085990e35cc0c78cd880bf008c30a8f0e80b3001c9038059010a37d404e8f0a80b3001c02c8157240e0454004805f0bfe21ec044809880bf001c02c8f0f087605ec0ab81150a7e017c0448b610ae2362202fc009000e01640ac9207025214fc04c89d90ae2017c253809f819e05da04ccf0f087614fc69f8191094e004202cc115186a3c347858cc901ba058c22683c70da60aa46f640498c9200ee1598048804b053405292ad00510076437800c802f02240688edc800f001c00b91b4800f37ac7f8802500b200ec00f8163002e14fc06f801d000d01667f88053007605f4763853f0de201441a68129003e1b7c1b7818a80a7195401d404b801243b4006404980920412021c1f900ed00b6324809e80470014011802d0096010c0048001011e024429b8053026603a4819834d21a9014e0298043001201741ed89e5229619e4060821880a7194c002404386c2010c1e383cf000a192407a404380860d840628052809300241ae8810808706ec1b080010086001443d827108960122029c1bb036e06bc016804b00460004021800500a63bac3298c390e2637ec2d9844b0062026416a85e680a7007c024c001018e)) (q (ReplayFast.packedGroup 5 0x2c008400d82d600640048017001a32bc00e801f034d007600f801d0032005c0068197002205940fc80a900ee193c1dc81b0803b05ac0048019002e00346578245032e0044082835d00aa204400f833b079e0acc0b28ee31786010a00bc011000a012463b40138116008a008c0130009003e267801c800701ac8b540018026002c007800100261b540018ee308060efc00840038daa000a007c33b0025000e1e180108003007c0018001002604240049033020a001c0358e75002d000e00980030212002400086730042009400685f10ce6004c0008ed5056608fc81483c50dd20f3c00381ad001e04c2012cf070c8e1a4c20e819f0332454c223918d24950086004801302120fa41638021001a19a400486730d2a0c7401d82e8804304142fa867308ce188c85282bd0d2a2eec03182f5071a03e4269878f1c2e1de41ec8c928027007c01280d9004200340048001003a00940698003000e03dc93a801301c2454c9258361222e3fac8e6918d078a04d40bc810524a2107415f883101dd004e000800d000603dc00980a3238e018493e81b50055004e000800d000603dc013802d00c23fe410a8b950b6600a4009402d84fe06547204027801200040698003004e09fc0ca88c70b0a01dc0168745020a11ac95590b9026500b62d985d5005331340d78192804f00240018061042a009c2d98193035e313407e81311fce01da013c21501ee1d142ef81050026193c0ce4013842a000c16380130262445c02083f307de06bc09c82f707aa36fc0e94025804a015c00e4025805a007407b802506c20f141598001004200340048027035e41c476a867d09620b1c0178031238e004c925802900f23f0410a83d5007a31e46e44031805a007407b802506c20f141598021001a002401381af20e23b5433e84a90d1e0b1c6fd8fa50b7a1c0c02783ed00ca0fba017c0ff030500b600e80f7004a0d841e282b3004e06bc010800d0012000416384a702da3b5433d867d003e000c02b816902ce00e40c0908703a207541b98047040e084446f4025803e0092014d1c704fe39749254025804e06bc010800d001200740008003000e0094014907101c216d493740298be2386c253802e804f001c00e80010042003407b8cc9222e000c1e3834d06de009604d80610329007600380250012007c00e400f9c221c1c08286b7001e1562012c009004a3fac0824025804a002400f8021001a17c40018361000208fc35c836f0a4a274a012c021001a00040b08153004a007c001800703420064020918b01e6107403e81970cd614542624025804200340a989e500c20862010c0e3004a00840048feb01d1) (q (ReplayFast.packedGroup 2 0x454c81a81108003003c0028003001209048c88000801f16d400480030ce6079c53791d320590036008801b0e22005467680b70bd60c7404184f10d32000e008800302120012001c019001603cc002800f13ca1ba400185b50a6e01bc1a6804d0011000e002800f13ca00340098001048a007c00181648017) (ReplayFast.packedGroup 0 0x7000a038c0088005099e002c00680012496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35399 : (runProg 6 (evenMask 217) (s35399,get4 s35399 0) p35399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h37 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u101 := (R u37 Z1871 37)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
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
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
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
  have good : Claims4 f s35399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4074,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R Z5743 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6933 u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u84 Z186 84),(R Z4702 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z944 84),(R Z6086 u108 108),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1827,(R Z7244 u108 108),Z1827,Z1827⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z366 71),(R Z5045 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z6446,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,(R Z7535 u108 108),Z2048,Z2048⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u107 Z538 107),Z5465,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1340 u94 94),Z6776,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2253,Z7779,Z2253,Z2253⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4274,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z782,(R (R Z5784 u117 117) u124 124),Z782,Z782⟩,⟨Z1717,(R Z7005 u108 108),Z1717,Z1717⟩,(R (R Z2634 u52 52) u179 179)⟩,⟨⟨Z288,Z4792,Z288,Z288⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6178,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1863 116),(R (R Z7297 u28 28) u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2909 116)⟩,⟨⟨(R u65 Z428 65),(R Z5275 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,(R Z6534 u28 28),Z1191,Z1191⟩,⟨Z2073,(R Z7594 u28 28),Z2073,Z2073⟩,Z3325⟩,⟨⟨Z580,(R Z5506 u124 124),Z580,Z580⟩,⟨Z1390,(R Z6814 u108 108),Z1390,Z1390⟩,(R u37 Z2310 37),Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4450,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R Z5858 u117 117) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1751,Z7082,Z1751,Z1751⟩,Z2659⟩,⟨⟨(R u7 Z315 7),Z4861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1054 93),Z6274,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1966,(R Z7414 u80 80),Z1966,Z1966⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z462,(R Z5325 u124 124),Z462,Z462⟩,⟨Z1222,Z6634,Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z7660,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384⟩,⟨⟨(R u93 Z641 93),Z5653,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1487 93),Z6856,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u107 Z2428 107),Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4577,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z5998,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1788,Z7179,Z1788,Z1788⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z332 71),(R Z4950 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z6366,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z7460 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z486,Z5390,Z486,Z486⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6738 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7729 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3445⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5691 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u93 Z1582 93),(R Z6891 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4190,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z762,Z5761,Z762,Z762⟩,⟨(R u1 Z1663 1),(R Z6941 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2570⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4716 u117 117) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),Z6114,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1836,(R (R Z7253 u28 28) u108 108),Z1836,Z1836⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z387,(R Z5206 u124 124),Z387,Z387⟩,⟨(R u71 Z1161 71),Z6474,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,(R Z7557 u108 108),Z2055,Z2055⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z548,(R Z5469 u117 117),Z548,Z548⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z6786 u80 80),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2257,Z7798,Z2257,Z2257⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4302,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z5830 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z7018 u108 108),Z1726,Z1726⟩,(R u116 Z2643 116)⟩,⟨⟨Z292,(R Z4811 u124 124),Z292,Z292⟩,⟨(R u84 Z1013 84),Z6198,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u37 Z1885 37),(R Z7304 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u116 Z2916 116)⟩,⟨⟨Z440,(R Z5301 u124 124),Z440,Z440⟩,⟨Z1202,(R (R Z6554 u28 28) u108 108),Z1202,Z1202⟩,⟨Z2077,Z7605,Z2077,Z2077⟩,Z3352⟩,⟨⟨(R Z596 u108 108),(R Z5606 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1422 84),Z6832,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2342 u101 101) u110 110) u125 125),Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4474,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,(R (R Z5869 u117 117) u124 124),Z873,Z873⟩,⟨Z1756,(R Z7097 u28 28),Z1756,Z1756⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨(R u71 Z319 71),(R Z4866 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z6306 u80 80),Z1077,Z1077⟩,⟨(R (R Z1974 u101 101) u110 110),(R Z7427 u80 80),(R (R Z1974 u101 101) u110 110),(R (R Z1974 u101 101) u110 110)⟩,(R u121 Z2953 121)⟩,⟨⟨Z472,Z5355,Z472,Z472⟩,⟨(R u84 Z1226 84),(R Z6674 u108 108),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7688 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3390⟩,⟨⟨Z653,Z5664,Z653,Z653⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6865 u108 108),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u107 Z2434 107),Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4641 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),Z6018,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z1793 107),(R Z7195 u80 80),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z336 7),(R Z4989 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),(R Z6386 u108 108),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2013 71),(R Z7469 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z490,(R Z5401 u124 124),Z490,Z490⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6744 u108 108),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2228 107),(R (R Z7744 u28 28) u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3471⟩,⟨⟨(R u7 Z710 7),(R Z5700 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z6896,Z1606,Z1606⟩,(R (R (R Z2503 u80 80) u108 108) u110 110),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4226,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z772,(R Z5770 u117 117),Z772,Z772⟩,⟨(R u65 Z1689 65),(R Z6961 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z265,Z4746,Z265,Z265⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6134,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1847 116),(R Z7268 u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2888⟩,⟨⟨(R u1 Z396 1),Z5248,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),(R Z6494 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,(R Z7578 u28 28),Z2061,Z2061⟩,(R u126 Z3306 126)⟩,⟨⟨Z555,Z5488,Z555,Z555⟩,⟨(R (R Z1366 u28 28) u155 155),Z6794,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2261,(R Z7812 u108 108),Z2261,Z2261⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z5840,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1736,(R Z7043 u28 28),Z1736,Z1736⟩,(R u116 Z2647 116)⟩,⟨⟨Z296,Z4838,Z296,Z296⟩,⟨(R u84 Z1017 84),(R Z6218 u108 108),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,(R Z7354 u28 28),Z1924,Z1924⟩,Z2924⟩,⟨⟨Z452,(R (R Z5308 u117 117) u124 124),Z452,Z452⟩,⟨(R Z1207 u20 20),Z6574,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2081,(R Z7614 u108 108),Z2081,Z2081⟩,Z3359⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R Z5615 u124 124),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u84 Z1428 84),(R Z6841 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2347 u101 101) u125 125),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),Z5966,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1760,(R Z7148 u108 108),Z1760,Z1760⟩,(R u116 Z2704 116)⟩,⟨⟨(R u71 Z324 71),(R Z4892 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6322 u80 80),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u37 (R u7 Z1981 7) 37),(R (R Z7440 u80 80) u108 108),(R u37 (R u7 Z1981 7) 37),(R u37 (R u7 Z1981 7) 37)⟩,(R u121 Z2961 121)⟩,⟨⟨Z478,Z5363,Z478,Z478⟩,⟨(R u57 Z1244 57),Z6713,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,Z7705,Z2136,Z2136⟩,Z3422⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5668 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1560 63),Z6882,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2454,Z3757⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4665 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z910,(R Z6042 u80 80),Z910,Z910⟩,⟨(R u107 Z1808 107),(R Z7201 u80 80),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2826⟩,⟨⟨(R u7 Z340 7),(R Z5000 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z6406,Z1129,Z1129⟩,⟨Z2030,(R (R Z7483 u80 80) u108 108),Z2030,Z2030⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z514,(R Z5415 u124 124),Z514,Z514⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6754 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2234 107),(R Z7751 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3491⟩,⟨⟨(R u7 Z719 7),Z5709,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6902 u80 80),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u57 Z2512 57),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z778,Z5776,Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z6988 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2611⟩,⟨⟨(R Z270 u5 5),Z4777,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z6154 u108 108),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1854 116),(R Z7283 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z421 65),(R Z5266 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z6514,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,(R Z7589 u28 28),Z2069,Z2069⟩,Z3319⟩,⟨⟨Z564,Z5494,Z564,Z564⟩,⟨Z1374,(R Z6808 u28 28),Z1374,Z1374⟩,⟨(R Z2266 u43 43),(R Z7845 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4421,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z5847 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z7061,Z1744,Z1744⟩,Z2655⟩,⟨⟨(R u7 Z305 7),(R Z4845 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1046 u5 5),Z6242,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1937,(R Z7379 u108 108),Z1937,Z1937⟩,(R u57 Z2941 57)⟩,⟨⟨Z457,Z5317,Z457,Z457⟩,⟨(R u84 Z1213 84),Z6610,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2091 57),(R Z7627 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3376⟩,⟨⟨Z629,Z5644,Z629,Z629⟩,⟨(R u84 Z1437 84),Z6849,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u63 Z2411 63),Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4545 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),Z5982,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1764,(R Z7163 u108 108),Z1764,Z1764⟩,(R (R u116 Z2713 116) u124 124)⟩,⟨⟨(R u71 Z328 71),Z4932,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R Z6346 u80 80),Z1103,Z1103⟩,⟨(R u37 (R u7 Z1990 7) 37),(R (R Z7448 u28 28) u80 80),(R u37 (R u7 Z1990 7) 37),(R u37 (R u7 Z1990 7) 37)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z482,Z5374,Z482,Z482⟩,⟨(R u121 Z1265 121),(R Z6727 u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7714 u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3428⟩,⟨⟨Z683,Z5684,Z683,Z683⟩,⟨(R u63 Z1572 63),Z6887,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2472,Z3866⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4685 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R Z6062 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1820,(R Z7223 u108 108),Z1820,Z1820⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z344 7),Z5033,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z6422,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R Z7508 u108 108),Z2041,Z2041⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z522,(R Z5450 u117 117),Z522,Z522⟩,⟨Z1328,(R Z6760 u108 108),Z1328,Z1328⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z7765 u28 28) u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3501⟩,⟨⟨(R u7 Z725 7),(R Z5730 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,(R Z6913 u108 108),Z1641,Z1641⟩,(R u57 Z2525 57),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z5745 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z6936 u28 28) u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u84 Z187 84),(R Z4704 u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),Z6090,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1829,(R Z7248 u28 28),Z1829,Z1829⟩,Z2848⟩,⟨⟨(R u71 Z367 71),(R Z5049 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R Z6454 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z7542 u108 108),Z2052,Z2052⟩,(R u63 Z3231 63)⟩,⟨⟨Z540,Z5466,Z540,Z540⟩,⟨Z1341,(R (R Z6783 u28 28) u80 80),Z1341,Z1341⟩,⟨Z2254,(R Z7787 u108 108),Z2254,Z2254⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4286,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z783,(R Z5786 u124 124),Z783,Z783⟩,⟨Z1718,Z7009,Z1718,Z1718⟩,(R (R Z2635 u52 52) u179 179)⟩,⟨⟨Z289,Z4794,Z289,Z289⟩,⟨(R u84 Z1010 84),Z6182,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1866 u108 108),(R Z7298 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u65 Z430 65),(R Z5290 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,(R Z6538 u28 28),Z1196,Z1196⟩,⟨Z2074,(R Z7596 u28 28),Z2074,Z2074⟩,Z3326⟩,⟨⟨(R Z593 u80 80),Z5588,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1391,Z6815,Z1391,Z1391⟩,(R u37 Z2313 37),Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R Z5860 u124 124),Z859,Z859⟩,⟨Z1752,Z7084,Z1752,Z1752⟩,Z2665⟩,⟨⟨(R u7 Z316 7),Z4863,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1060 93),Z6282,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1969,(R Z7416 u80 80),Z1969,Z1969⟩,(R u121 Z2949 121)⟩,⟨⟨Z467,(R Z5348 u117 117),Z467,Z467⟩,⟨Z1223,(R Z6638 u108 108),Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R Z7663 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨(R u93 Z644 93),Z5656,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1490 93),Z6858,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2429,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4581 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z6002,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1789 u43 43),Z7181,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z333 71),Z4958,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1118,Z6370,Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R Z7461 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z487,Z5392,Z487,Z487⟩,⟨(R u121 Z1276 121),Z6740,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2187 u110 110),(R Z7740 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3446⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5696 u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u93 Z1590 93),Z6892,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2488,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4194,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z768,(R Z5764 u117 117),Z768,Z768⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6942 u80 80) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4722 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,Z6118,Z958,Z958⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z7256 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z5218 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z6478 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,(R Z7561 u108 108),Z2057,Z2057⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z550,(R Z5471 u124 124),Z550,Z550⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6788 u80 80),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2258,(R Z7799 u108 108),Z2258,Z2258⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4306 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R Z5833 u117 117) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z7031 u108 108),Z1729,Z1729⟩,(R u116 Z2644 116)⟩,⟨⟨Z293,Z4828,Z293,Z293⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6202,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u37 (R Z1893 u5 5) 37),(R Z7322 u28 28),(R u37 (R Z1893 u5 5) 37),(R u37 (R Z1893 u5 5) 37)⟩,Z2920⟩,⟨⟨Z443,Z5304,Z443,Z443⟩,⟨(R Z1203 u20 20),(R Z6558 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2078,Z7607,Z2078,Z2078⟩,Z3353⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5609,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1423,Z6834,Z1423,Z1423⟩,(R (R Z2344 u110 110) u125 125),Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4482,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,Z5954,Z882,Z882⟩,⟨Z1757,(R Z7130 u28 28),Z1757,Z1757⟩,(R u116 Z2698 116)⟩,⟨⟨(R u71 Z320 71),(R Z4881 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R (R Z6310 u28 28) u80 80),Z1079,Z1079⟩,⟨(R (R Z1975 u101 101) u110 110),(R (R Z7430 u80 80) u108 108),(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨Z473,Z5356,Z473,Z473⟩,⟨Z1232,Z6678,Z1232,Z1232⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7693 u28 28) u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3413⟩,⟨⟨Z654,Z5665,Z654,Z654⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6874 u108 108),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u107 Z2438 107),Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z6026,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1799 107),(R Z7197 u80 80),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z337 7),Z4992,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z6390,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R (R Z7470 u80 80) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z491,(R Z5406 u124 124),Z491,Z491⟩,⟨Z1288,Z6745,Z1288,Z1288⟩,⟨(R u107 Z2230 107),(R Z7745 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3472⟩,⟨⟨(R u7 Z713 7),(R Z5702 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z6897 u108 108),Z1614,Z1614⟩,(R (R Z2504 u80 80) u110 110),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,(R Z5772 u124 124),Z773,Z773⟩,⟨(R u65 Z1694 65),Z6964,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2596⟩,⟨⟨Z267,(R Z4749 u124 124),Z267,Z267⟩,⟨(R u84 Z1001 84),Z6138,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1848,Z7273,Z1848,Z1848⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z5251,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z6498,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,Z7581,Z2064,Z2064⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z557,Z5489,Z557,Z557⟩,⟨Z1370,Z6798,Z1370,Z1370⟩,⟨Z2262,(R Z7814 u108 108),Z2262,Z2262⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z4350,Z35,Z35⟩,⟨(R u65 Z843 65),(R Z5841 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,Z7046,Z1739,Z1739⟩,(R u116 Z2649 116)⟩,⟨⟨Z297,Z4839,Z297,Z297⟩,⟨Z1023,Z6222,Z1023,Z1023⟩,⟨(R u37 Z1925 37),(R Z7355 u28 28),(R u37 Z1925 37),(R u37 Z1925 37)⟩,Z2928⟩,⟨⟨Z453,(R Z5310 u124 124),Z453,Z453⟩,⟨(R u84 Z1209 84),Z6582,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2082,Z7615,Z2082,Z2082⟩,Z3372⟩,⟨⟨(R Z621 u5 5),(R Z5630 u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u84 Z1431 84),(R Z6843 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2401,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4505 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z890 u20 20),(R Z5970 u80 80),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1761,Z7153,Z1761,Z1761⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R u71 Z325 71),(R Z4896 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6330 u80 80),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1984 7),(R (R Z7444 u28 28) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z479,Z5365,Z479,Z479⟩,⟨(R u57 Z1245 57),(R Z6721 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,Z7707,Z2151,Z2151⟩,Z3424⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5669,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1562 63),Z6884,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2459,Z3823⟩⟩,⟨⟨⟨Z163,(R Z4666 u124 124),Z163,Z163⟩,⟨Z915,Z6046,Z915,Z915⟩,⟨Z1814,(R Z7211 u108 108),Z1814,Z1814⟩,(R u63 Z2827 63)⟩,⟨⟨(R u7 Z341 7),(R Z5010 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z6410 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,(R (R Z7485 u80 80) u108 108),Z2035,Z2035⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z515 u43 43),(R Z5441 u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6756,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2235 107),(R (R Z7759 u28 28) u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3495⟩,⟨⟨(R u7 Z720 7),Z5710,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6904,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2515 57),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4248 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z779,(R Z5777 u124 124),Z779,Z779⟩,⟨(R Z1706 u101 101),(R Z6992 u28 28),(R Z1706 u101 101),(R Z1706 u101 101)⟩,Z2613⟩,⟨⟨(R Z271 u5 5),(R Z4782 u124 124),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6158,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1856 116),Z7286,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z422 65),Z5270,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,(R Z6518 u108 108),Z1177,Z1177⟩,⟨Z2070,(R Z7590 u28 28),Z2070,Z2070⟩,Z3321⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5497 u124 124),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1375,Z6810,Z1375,Z1375⟩,⟨(R Z2267 u43 43),Z7847,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4429,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z5848 u117 117) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,(R (R Z7072 u28 28) u80 80),Z1746,Z1746⟩,Z2656⟩,⟨⟨(R u7 Z306 7),(R Z4847 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1047 u5 5) u29 29),(R Z6254 u28 28),(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7404 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z2945 57)⟩,⟨⟨Z459,Z5319,Z459,Z459⟩,⟨(R u84 Z1219 84),(R Z6614 u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2093 57),Z7636,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3378⟩,⟨⟨(R u93 Z631 93),(R Z5645 u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1443 u124 124),Z6851,(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u63 Z2415 63),Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4546 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z895,Z5986,Z895,Z895⟩,⟨Z1765,(R Z7167 u108 108),Z1765,Z1765⟩,(R u37 Z2731 37)⟩,⟨⟨(R u71 Z329 71),(R Z4935 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z6350,Z1105,Z1105⟩,⟨(R u37 (R u7 Z1992 7) 37),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u37 (R u7 Z1992 7) 37),(R u37 (R u7 Z1992 7) 37)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z483,Z5375,Z483,Z483⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6731,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7715,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3430⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5685 u124 124),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1574 u29 29),Z6888,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4686 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z941 u20 20),Z6070,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1822,Z7226,Z1822,Z1822⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z361 71),(R Z5034 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z6430,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,(R Z7518 u108 108),Z2042,Z2042⟩,(R u126 Z3200 126)⟩,⟨⟨(R u107 Z526 107),(R Z5452 u124 124),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1336 u94 94),Z6761,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u107 Z2239 107) u108 108),Z7769,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3503⟩,⟨⟨(R u71 Z742 71),(R Z5734 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1650,Z6916,Z1650,Z1650⟩,(R u121 Z2535 121),(R Z4041 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4114 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R (R Z5748 u117 117) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6937 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R Z2556 u117 117)⟩,⟨⟨Z189,(R (R Z4713 u117 117) u124 124),Z189,Z189⟩,⟨(R u84 Z947 84),Z6098,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,(R Z7250 u28 28),Z1831,Z1831⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u71 Z370 71),(R (R Z5052 u117 117) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z6458,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,Z7547,Z2053,Z2053⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z546,Z5467,Z546,Z546⟩,⟨Z1358,(R Z6784 u80 80),Z1358,Z1358⟩,⟨Z2255,Z7790,Z2255,Z2255⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4288,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z784,(R Z5821 u124 124),Z784,Z784⟩,⟨Z1723,(R Z7012 u108 108),Z1723,Z1723⟩,(R u116 Z2640 116)⟩,⟨⟨Z290,(R Z4797 u124 124),Z290,Z290⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6190,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u37 Z1874 37),(R Z7300 u80 80),(R u37 Z1874 37),(R u37 Z1874 37)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u65 Z431 65),(R Z5294 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R Z6542 u28 28),Z1197,Z1197⟩,⟨Z2075,Z7598,Z2075,Z2075⟩,Z3328⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5591,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1393,Z6826,Z1393,Z1393⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4462 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R (R Z5864 u117 117) u124 124),Z864,Z864⟩,⟨Z1753,Z7088,Z1753,Z1753⟩,(R u116 Z2693 116)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4864 u117 117),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1072 u117 117),(R Z6294 u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u101 101) u110 110),(R Z7418 u80 80),(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩,(R u121 Z2951 121)⟩,⟨⟨Z469,(R Z5350 u124 124),Z469,Z469⟩,⟨Z1224,Z6642,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z7668,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386⟩,⟨⟨Z647,(R Z5659 u117 117),Z647,Z647⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6859 u108 108),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2431,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4582 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),Z6010,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1790 u43 43),(R (R Z7192 u28 28) u80 80),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 Z2813 126)⟩,⟨⟨Z334,(R Z4964 u124 124),Z334,Z334⟩,⟨Z1121,Z6374,Z1121,Z1121⟩,⟨(R u71 Z2010 71),(R Z7463 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z488,(R Z5395 u124 124),Z488,Z488⟩,⟨(R u121 Z1277 121),Z6741,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7741 u28 28),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3469⟩,⟨⟨Z705,(R Z5698 u117 117),Z705,Z705⟩,⟨(R u93 Z1591 93),Z6893,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2501 u108 108) u110 110),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4213,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z770,(R Z5766 u124 124),Z770,Z770⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6945 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z247,Z4739,Z247,Z247⟩,⟨Z969,Z6126,Z969,Z969⟩,⟨(R (R Z1841 u52 52) u164 164),Z7260,(R (R Z1841 u52 52) u164 164),(R (R Z1841 u52 52) u164 164)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u1 Z392 1),(R Z5220 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z6482,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R Z7563 u108 108),Z2058,Z2058⟩,(R u126 Z3304 126)⟩,⟨⟨Z551,Z5481,Z551,Z551⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z6789 u80 80) u108 108),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2259,Z7802,Z2259,Z2259⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4308 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),(R Z5835 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1734,(R Z7038 u80 80),Z1734,Z1734⟩,(R u116 Z2645 116)⟩,⟨⟨Z294,Z4835,Z294,Z294⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6206,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u37 (R Z1894 u5 5) 37),Z7325,(R u37 (R Z1894 u5 5) 37),(R u37 (R Z1894 u5 5) 37)⟩,(R u116 Z2921 116)⟩,⟨⟨Z446,(R Z5305 u124 124),Z446,Z446⟩,⟨(R Z1205 u20 20),(R Z6566 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2079,(R Z7608 u108 108),Z2079,Z2079⟩,Z3355⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5610,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u84 Z1425 84),(R Z6835 u108 108),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z2345 u101 101) u110 110) u125 125),Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4485,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z5958,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1758,(R (R Z7133 u28 28) u108 108),Z1758,Z1758⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R u71 Z321 71),(R Z4887 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R Z6314 u80 80),Z1082,Z1082⟩,⟨(R Z1976 u110 110),(R (R Z7434 u28 28) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨Z476,(R Z5359 u117 117),Z476,Z476⟩,⟨Z1235,(R Z6690 u108 108),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z7698,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3415⟩,⟨⟨Z657,Z5666,Z657,Z657⟩,⟨(R (R u93 Z1499 93) u125 125),Z6877,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u107 Z2440 107),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4644 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z6030,Z907,Z907⟩,⟨(R u107 Z1802 107),(R (R Z7198 u80 80) u108 108),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R Z2821 u117 117)⟩,⟨⟨(R u7 Z338 7),Z4995,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z6398,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z7479 u80 80) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z492,(R Z5410 u124 124),Z492,Z492⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6749 u80 80),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2232 107),(R Z7749 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3475⟩,⟨⟨(R u7 Z714 7),(R (R Z5703 u117 117) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6898,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2506 u80 80) u108 108) u110 110),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4234,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z774,Z5774,Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z6978 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2598 116)⟩,⟨⟨(R Z268 u5 5),Z4772,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z1002 84),Z6142,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1850 116),(R Z7274 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),(R Z5254 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z6502,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,(R Z7584 u108 108),Z2067,Z2067⟩,Z3317⟩,⟨⟨Z559,(R Z5490 u117 117),Z559,Z559⟩,⟨Z1372,Z6799,Z1372,Z1372⟩,⟨(R Z2263 u43 43),(R Z7823 u108 108),(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4361 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z5844,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,(R Z7049 u108 108),Z1740,Z1740⟩,Z2651⟩,⟨⟨Z298,Z4841,Z298,Z298⟩,⟨Z1024,Z6230,Z1024,Z1024⟩,⟨(R u37 Z1928 37),Z7370,(R u37 Z1928 37),(R u37 Z1928 37)⟩,(R u57 Z2939 57)⟩,⟨⟨Z454,Z5315,Z454,Z454⟩,⟨Z1210,(R Z6586 u108 108),Z1210,Z1210⟩,⟨Z2083,(R Z7623 u108 108),Z2083,Z2083⟩,Z3373⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z5636 u124 124),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨Z1432,(R (R Z6844 u28 28) u108 108),Z1432,Z1432⟩,(R u63 Z2404 63),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4506 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),Z5974,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1762,(R Z7154 u108 108),Z1762,Z1762⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u71 Z326 71),(R (R Z4899 u117 117) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z6334 u80 80) u108 108),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),(R (R Z7445 u28 28) u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z480,Z5366,Z480,Z480⟩,⟨(R u57 Z1250 57),Z6723,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7708 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5670 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1563 63),Z6885,(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2461,Z3824⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4674,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z928,Z6050,Z928,Z928⟩,⟨Z1818,(R Z7217 u28 28),Z1818,Z1818⟩,(R u63 Z2830 63)⟩,⟨⟨(R u7 Z342 7),Z5018,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z6414,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,(R Z7491 u28 28),Z2036,Z2036⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z518 u43 43),Z5444,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1317,Z6757,Z1317,Z1317⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7762 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3498⟩,⟨⟨(R u7 Z722 7),(R Z5713 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z6908,Z1637,Z1637⟩,(R u57 Z2518 57),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4262,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z780,(R Z5779 u117 117),Z780,Z780⟩,⟨Z1712,(R Z6996 u28 28),Z1712,Z1712⟩,Z2626⟩,⟨⟨Z286,Z4787,Z286,Z286⟩,⟨(R u84 Z1007 84),Z6166,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1857,(R Z7287 u108 108),Z1857,Z1857⟩,(R u116 Z2905 116)⟩,⟨⟨(R u65 Z424 65),Z5271,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z6522,Z1182,Z1182⟩,⟨Z2071,(R Z7592 u28 28),Z2071,Z2071⟩,Z3322⟩,⟨⟨Z574,(R Z5501 u124 124),Z574,Z574⟩,⟨Z1379,Z6811,Z1379,Z1379⟩,Z2295,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4430,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z5850 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1749,(R Z7075 u80 80),Z1749,Z1749⟩,Z2657⟩,⟨⟨(R u7 Z312 7),(R Z4857 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1049 u5 5) u29 29),Z6262,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨Z1962,(R (R Z7407 u80 80) u108 108),Z1962,Z1962⟩,(R u57 Z2946 57)⟩,⟨⟨Z460,Z5320,Z460,Z460⟩,⟨(R u84 Z1220 84),Z6618,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),(R Z7639 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3380⟩,⟨⟨Z632,(R (R Z5648 u117 117) u124 124),Z632,Z632⟩,⟨(R u93 Z1484 93),(R Z6852 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u63 Z2417 63),Z3694⟩⟩,⟨⟨⟨Z88,(R Z4548 u124 124),Z88,Z88⟩,⟨Z897,(R Z5990 u28 28),Z897,Z897⟩,⟨Z1771,(R Z7173 u80 80),Z1771,Z1771⟩,(R u37 Z2735 37)⟩,⟨⟨(R u71 Z330 71),Z4944,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z6358,Z1108,Z1108⟩,⟨(R u37 (R u7 Z1993 7) 37),(R (R Z7452 u28 28) u80 80),(R u37 (R u7 Z1993 7) 37),(R u37 (R u7 Z1993 7) 37)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z484,(R Z5378 u117 117),Z484,Z484⟩,⟨(R u121 Z1270 121),(R Z6733 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,(R Z7723 u108 108),Z2171,Z2171⟩,Z3441⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5687,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u93 Z1580 93),Z6889,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3898⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4688 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z942 u20 20),Z6074,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1823,(R Z7238 u28 28),Z1823,Z1823⟩,(R u63 Z2840 63)⟩,⟨⟨(R u71 Z363 71),(R Z5040 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z6434 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z7526 u28 28),Z2044,Z2044⟩,(R u126 Z3201 126)⟩,⟨⟨(R u107 Z529 107),Z5457,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1337 u94 94),Z6763,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R u107 Z2240 107) u108 108),Z7777,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3505⟩,⟨⟨(R u71 Z745 71),(R Z5736 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6922 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u121 Z2541 121),(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4116 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z761,(R Z5750 u124 124),Z761,Z761⟩,⟨Z1659,(R Z6939 u80 80),Z1659,Z1659⟩,Z2560⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4714 u117 117) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R Z6110 u80 80),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,(R Z7252 u28 28),Z1833,Z1833⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R Z386 u80 80),(R Z5054 u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1158 71),Z6462,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,(R Z7548 u108 108),Z2054,Z2054⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z547,Z5468,Z547,Z547⟩,⟨Z1359,(R Z6785 u80 80),Z1359,Z1359⟩,⟨Z2256,(R Z7793 u108 108),Z2256,Z2256⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4294,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z5826 u124 124),Z811,Z811⟩,⟨Z1724,Z7017,Z1724,Z1724⟩,(R u116 Z2642 116)⟩,⟨⟨Z291,Z4803,Z291,Z291⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z6194 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u37 Z1879 37),(R Z7302 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2914⟩,⟨⟨Z436,(R Z5296 u124 124),Z436,Z436⟩,⟨Z1198,(R Z6550 u28 28),Z1198,Z1198⟩,⟨Z2076,(R Z7601 u108 108),Z2076,Z2076⟩,Z3351⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5596 u124 124),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1421,Z6831,Z1421,Z1421⟩,Z2334,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4473,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z869,(R Z5866 u124 124),Z869,Z869⟩,⟨Z1755,(R Z7091 u108 108),Z1755,Z1755⟩,(R u116 Z2695 116)⟩,⟨⟨(R u71 Z318 71),Z4865,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,(R Z6298 u80 80),Z1076,Z1076⟩,⟨(R (R Z1972 u101 101) u110 110),(R Z7422 u80 80),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,(R u121 Z2952 121)⟩,⟨⟨Z470,Z5353,Z470,Z470⟩,⟨(R u84 Z1225 84),Z6650,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7669 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3388⟩,⟨⟨Z652,(R Z5661 u124 124),Z652,Z652⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6864,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u107 Z2432 107),Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4584 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z6014 u108 108),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1791 u43 43),(R Z7193 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z335 7),Z4983,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z6382,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),(R (R Z7464 u80 80) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z489,(R Z5399 u117 117),Z489,Z489⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6743,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2226 107),(R Z7743 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3470⟩,⟨⟨(R u7 Z707 7),Z5699,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),Z6894,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2502 u80 80) u108 108) u110 110),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4214,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z771,Z5768,Z771,Z771⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6955 u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨Z263,Z4741,Z263,Z263⟩,⟨(R u84 Z998 84),(R Z6130 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1845,Z7265,Z1845,Z1845⟩,Z2878⟩,⟨⟨(R u1 Z395 1),(R Z5245 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),Z6490,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,(R Z7568 u28 28),Z2059,Z2059⟩,(R u126 Z3305 126)⟩,⟨⟨Z553,(R Z5486 u124 124),Z553,Z553⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6792 u80 80),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2260,(R Z7808 u108 108),Z2260,Z2260⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),Z5838,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1735,Z7039,Z1735,Z1735⟩,(R u116 Z2646 116)⟩,⟨⟨Z295,(R Z4836 u124 124),Z295,Z295⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6214,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u37 (R Z1897 u5 5) 37),Z7346,(R u37 (R Z1897 u5 5) 37),(R u37 (R Z1897 u5 5) 37)⟩,(R u116 Z2923 116)⟩,⟨⟨Z450,(R Z5307 u117 117),Z450,Z450⟩,⟨Z1206,Z6570,Z1206,Z1206⟩,⟨Z2080,Z7613,Z2080,Z2080⟩,Z3357⟩,⟨⟨Z599,(R Z5613 u117 117),Z599,Z599⟩,⟨Z1426,(R Z6840 u28 28),Z1426,Z1426⟩,(R (R (R Z2346 u101 101) u110 110) u125 125),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4492,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z886 u20 20),Z5962,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1759,Z7145,Z1759,Z1759⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨(R u71 Z322 71),(R Z4890 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R Z6318 u80 80),Z1088,Z1088⟩,⟨Z1977,(R Z7437 u80 80),Z1977,Z1977⟩,(R u121 Z2957 121)⟩,⟨⟨Z477,(R Z5361 u124 124),Z477,Z477⟩,⟨(R u57 Z1239 57),(R Z6698 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z7701 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3417⟩,⟨⟨Z663,Z5667,Z663,Z663⟩,⟨Z1553,(R Z6880 u108 108),Z1553,Z1553⟩,(R Z2451 u127 127),Z3756⟩⟩,⟨⟨⟨Z141,Z4654,Z141,Z141⟩,⟨Z909,Z6038,Z909,Z909⟩,⟨(R u107 Z1805 107),(R Z7199 u80 80),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2825⟩,⟨⟨(R u7 Z339 7),(R Z4998 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z6402,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R Z7482 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z493,(R (R Z5413 u117 117) u124 124),Z493,Z493⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6753,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2233 107),(R (R Z7750 u28 28) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3489⟩,⟨⟨(R u7 Z716 7),(R Z5705 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6900,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2509 57),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4245 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R Z5775 u117 117),Z777,Z777⟩,⟨(R u65 Z1700 65),Z6987,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2602 116)⟩,⟨⟨(R Z269 u5 5),Z4774,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6150,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1851,Z7275,Z1851,Z1851⟩,(R (R (R Z2901 u52 52) u54 54) u184 184)⟩,⟨⟨(R u65 Z418 65),(R Z5256 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),Z6506,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2068,(R Z7588 u28 28),Z2068,Z2068⟩,Z3318⟩,⟨⟨Z561,(R Z5492 u124 124),Z561,Z561⟩,⟨Z1373,(R Z6802 u108 108),Z1373,Z1373⟩,⟨(R Z2264 u43 43),(R Z7843 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4362 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z5845 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z7058 u28 28),Z1743,Z1743⟩,Z2652⟩,⟨⟨(R u7 Z304 7),Z4842,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1044 u5 5) u29 29),(R Z6234 u80 80),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R u37 Z1931 37),Z7378,(R u37 Z1931 37),(R u37 Z1931 37)⟩,(R u57 Z2940 57)⟩,⟨⟨Z456,Z5316,Z456,Z456⟩,⟨Z1212,Z6602,Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z7626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨(R u93 Z628 93),(R Z5641 u124 124),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1434 84),(R Z6847 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u63 Z2409 63),Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4508 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),Z5978,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1763,Z7155,Z1763,Z1763⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R u71 Z327 71),(R Z4901 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6338 u80 80),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),(R (R Z7446 u28 28) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z481,(R Z5371 u124 124),Z481,Z481⟩,⟨(R u57 Z1251 57),Z6724,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7713,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5680,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1571 63),(R Z6886 u80 80),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2463,Z3854⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4682,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z938 u20 20),Z6058,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1819,Z7220,Z1819,Z1819⟩,(R u63 Z2833 63)⟩,⟨⟨(R u7 Z343 7),(R Z5019 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z6418,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,Z7494,Z2038,Z2038⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z519 u43 43),Z5447,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1322,Z6759,Z1322,Z1322⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z7763 u28 28) u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R Z5715 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,Z6910,Z1639,Z1639⟩,(R u57 Z2524 57),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4266,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z781,(R Z5781 u124 124),Z781,Z781⟩,⟨Z1714,(R (R Z6997 u28 28) u108 108),Z1714,Z1714⟩,Z2632⟩,⟨⟨Z287,Z4789,Z287,Z287⟩,⟨(R u84 Z1008 84),(R Z6174 u80 80),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1860 116),(R Z7289 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2907⟩,⟨⟨(R u65 Z427 65),(R Z5273 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,Z6530,Z1184,Z1184⟩,⟨Z2072,(R (R Z7593 u28 28) u108 108),Z2072,Z2072⟩,Z3323⟩,⟨⟨Z575,(R (R Z5504 u117 117) u124 124),Z575,Z575⟩,⟨Z1389,Z6813,Z1389,Z1389⟩,(R u37 Z2306 37),Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4441,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z5855 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,(R (R Z7078 u80 80) u108 108),Z1750,Z1750⟩,Z2658⟩,⟨⟨(R u7 Z314 7),Z4860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1051 93),Z6266,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1963,(R (R Z7413 u28 28) u80 80),Z1963,Z1963⟩,(R u57 Z2947 57)⟩,⟨⟨Z461,(R Z5323 u117 117),Z461,Z461⟩,⟨(R u84 Z1221 84),Z6626,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7656 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3382⟩,⟨⟨(R u93 Z635 93),(R Z5650 u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1485 93),Z6853,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2423 u43 43),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4562,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z5994,Z899,Z899⟩,⟨(R Z1787 u43 43),(R Z7178 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z331 71),Z4947,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R Z6362 u28 28),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R Z7454 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3018⟩,⟨⟨Z485,(R Z5380 u124 124),Z485,Z485⟩,⟨(R u121 Z1271 121),Z6734,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7727 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3443⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5689 u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u93 Z1581 93),Z6890,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3974⟩⟩,⟨⟨⟨Z185,(R Z4701 u124 124),Z185,Z185⟩,⟨Z943,Z6082,Z943,Z943⟩,⟨Z1825,Z7241,Z1825,Z1825⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z364 71),Z5042,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z6438,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,(R (R Z7527 u28 28) u108 108),Z2047,Z2047⟩,(R u126 Z3204 126)⟩,⟨⟨(R u107 Z535 107),(R Z5462 u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1339 u94 94),Z6772,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2241 107),(R Z7778 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3506⟩,⟨⟨(R u71 Z746 71),(R Z5741 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1654 u94 94),Z6925,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2542 121),Z4058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35399 ok35399)
