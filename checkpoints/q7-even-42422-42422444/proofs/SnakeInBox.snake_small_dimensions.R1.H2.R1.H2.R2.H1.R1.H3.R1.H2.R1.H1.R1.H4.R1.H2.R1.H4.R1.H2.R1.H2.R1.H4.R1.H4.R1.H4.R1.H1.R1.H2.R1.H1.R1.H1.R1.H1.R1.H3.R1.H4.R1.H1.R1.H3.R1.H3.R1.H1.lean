import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s38584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 972881984928333872) (lf 57349)) (node (lf 29140078370853) (lf 85769960849436) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581246) (lf 8265123235300205346880) (lf 1581246) (lf 1581246)) (node (lf 9076870068535266164902) (lf 1044919785072312328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 106507) (lf 1080958476085461003) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 1080956277599633448) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416439491) (lf 1035951066443415638) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192074449) (lf 1044917586317459468) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 112158239719435) (lf 11879456909) (lf 11879456909)) (node (lf 62125695639569) (lf 1080958476622889004) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573325) (lf 134705744805900) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293449) (lf 891795194289324054) (lf 3293449) (lf 3293449))) (node (node (lf 10671595675) (lf 8486276978811053899804) (lf 10671595675) (lf 10671595675)) (node (lf 100617327796375) (lf 8855491096656953032756) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087631) (lf 1103486374122078256) (lf 6376087631) (lf 6376087631)) (node (lf 3408201) (lf 127555160375328) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597573) (lf 774704900767711243) (lf 1071984267414585406) (lf 1597573)) (node (lf 810742502000967812) (lf 8264952085320225423400) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8338874188302428700867) (lf 1080969471739166784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307900137643) (lf 7231871349203642138632) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112711552868493) (lf 98965106901044) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 819749695953223724) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 119854821310554) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666396739890462770) (lf 1044931879968833548) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 126450683002891) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 8265006135112823734324) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 1103489670912180246) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 6494019608349008805910) (lf 3162391) (lf 3162391))) (node (node (lf 2214830101) (lf 7084369465202851627036) (lf 2214830101) (lf 2214830101)) (node (lf 8120623145) (lf 8855355989767643299894) (lf 8120623145) (lf 8120623145)) (node (lf 123710025179345) (lf 1103490773510832196) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375445) (lf 127557308121120) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 1080949681536499740) (lf 1071975471858434118) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 7822284270745919422504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954875284410613892) (lf 1053954471044661324) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1080994218401956012) (lf 7453376393276635529224) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 385031) (lf 98964099989515) (lf 385031) (lf 385031)) (node (lf 1062946280693907620) (lf 864785694508711980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027648652) (lf 1080992561483350122) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147495) (lf 7305586274501646270484) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 128651921014884) (lf 14295474325) (lf 14295474325)) (node (lf 12282405043) (lf 8043735278220454035508) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 134701583253536) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195173) (lf 8781541974282720559126) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 8633941003393546321948) (lf 6375596059) (lf 6375596059)) (node (lf 11946770586) (lf 1008906378800791606) (lf 11946770586) (lf 11946770586)) (node (lf 15772442787) (lf 134704671621200) (lf 15772442787) (lf 15772442787)) (node (lf 3408225) (lf 1044943976207532068) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7231862348606289805445) (lf 1080956277062172683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 954855486690852904) (lf 92919941079177) (lf 92919941079177)) (node (lf 180325276237892) (lf 1008922872817385556) (lf 180325276237892) (lf 180325276237892)) (node (lf 132507192058063) (lf 666609712812425228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433759) (lf 105559827677191) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 94566053756972) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 1103503963624030216) (lf 13893198023) (lf 13893198023)) (node (lf 210014640521278) (lf 7010555462912068419604) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12282224791) (lf 131950456012912) (lf 12282224791) (lf 12282224791)) (node (lf 3557072917) (lf 8486484157588052852788) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066907) (lf 134705745002532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309875) (lf 972891879056736282) (lf 3309875) (lf 3309875))) (node (node (lf 10625756967207516209168) (lf 85768618557468) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691372703) (lf 918839885153534016) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407277777095) (lf 1044912088490803208) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506539) (lf 1044946175365038118) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548871) (lf 3506553) (lf 972886382974910512) (lf 548871)) (node (lf 88253503491431971867082756) (lf 6641602578033813061672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 8855419045659984740416) (lf 4765294659) (lf 4765294659)) (node (lf 131957033582760) (lf 882780298318970888) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1155211) (lf 819754097288069172) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 7822230229749414133804) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 131948912345174) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057856689) (lf 8781343810401557757964) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027202705) (lf 116554944118795) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645491159056) (lf 819754093999734836) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709085556881) (lf 1103473178103300116) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293453) (lf 1071939182068498454) (lf 3293453) (lf 3293453))) (node (node (lf 14698127515) (lf 6715425576528734748700) (lf 14698127515) (lf 14698127515)) (node (lf 135801968320663) (lf 7822284278442500816950) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269373646) (lf 1103496269726875696) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195211) (lf 999903577189629984) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 918820090991050759) (lf 1044946177378304068) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 8855247895680004816936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5704884293) (lf 112156897624140) (lf 5704884293) (lf 5704884293)) (node (lf 129207851638955) (lf 1044926382142177288) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552966797) (lf 98962757812231) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020201997) (lf 8633895976193365557292) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323595) (lf 1080983765390327898) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007219) (lf 972886380558991372) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 9060679766) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 8855301945472603127860) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569875) (lf 1103503964563554326) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 1044931880639922198) (lf 3293463) (lf 3293463))) (node (node (lf 86321998758028) (lf 8264961085922410414108) (lf 86321998758028) (lf 86321998758028)) (node (lf 8120705065) (lf 8634031089679745056822) (lf 8120705065) (lf 8120705065)) (node (lf 123709958062288) (lf 1103503967650562116) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490133) (lf 130857453862944) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 810740300963545128) (lf 127557845991498) (lf 4630683653)) (node (lf 1384489) (lf 864783494143279144) (lf 1384489) (lf 1384489)) (node (lf 6912925767) (lf 116554944135252) (lf 6912925767) (lf 6912925767)) (node (lf 62129856929871) (lf 8781541966586139164680) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81605370723245044590002182) (lf 954863182198259719) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8633995055385167888428) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1103466580228128776) (lf 6376005711) (lf 6376005711)) (node (lf 974935) (lf 855765297221861396) (lf 974935) (lf 974935))) (node (node (lf 99516339626117) (lf 9060679780) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499315) (lf 8634031088580233429044) (lf 1499315) (lf 1499315)) (node (lf 12618104422856248672278) (lf 134704133701664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227943) (lf 8781587010278994346006) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 8265060165114212745244) (lf 10671579287) (lf 10671579287)) (node (lf 532509) (lf 1080963973644058678) (lf 532509) (lf 532509)) (node (lf 1603336999258325028) (lf 134705074339934) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 1044957170347261988) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 810742494416699403) (lf 319495) (lf 319495)) (node (lf 128104447402121) (lf 92365688324136) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 116556286427220) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 6493920523659648335884) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187857) (lf 1035933474257109003) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 8634058105779951190060) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1103464381473275916) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 8781442893991406600212) (lf 3227907) (lf 3227907))) (node (node (lf 14563860617) (lf 6715371533333206204444) (lf 14563860617) (lf 14563860617)) (node (lf 1098977826827436180) (lf 1008905279289163828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122060489244826) (lf 1103490771497566246) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277113) (lf 891802890870751264) (lf 3277113) (lf 3277113))) (node (node (lf 2886000675) (lf 981870487385358364) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 954868680830386240) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 675614713043927048) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375473) (lf 127557845696550) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 999917876343980080) (lf 286739)) (node (lf 99517413531813) (lf 8633850937998068514856) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 1008911877701107776) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 127552475889672) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 864790088797028363) (lf 1155085) (lf 1155085)) (node (lf 11745452195) (lf 810742497637990444) (lf 11745452195) (lf 11745452195)) (node (lf 8634058124478159274122) (lf 131949449314390) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1085498367919587504) (lf 7231862344203410636812) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812111379) (lf 1053958868151468043) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783081) (lf 8486322028001467220020) (lf 106114751783081) (lf 106114751783081)) (node (lf 1008921229322190992) (lf 1103496267847827476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244303) (lf 7305649325995941199894) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 810733700605444124) (lf 1286173) (lf 1286173)) (node (lf 1107986125593821334) (lf 864791190724673590) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123160269275294) (lf 1103512762401538096) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375437) (lf 118760409694240) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 954848888546885643) (lf 1071975471724216388) (lf 1597587)) (node (lf 100616656707747) (lf 7822239234749645635624) (lf 100616656707747) (lf 100616656707747)) (node (lf 55531042086981) (lf 8855419052257054507084) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062978719843958954) (lf 1044928581165465608) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7527046286980976582794) (lf 1035926877187244043) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 7822284272944942678060) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1035951067651424352) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 972891878117212172) (lf 1859795) (lf 1859795))) (node (node (lf 10182836931262867980292) (lf 119855828107354) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8855301943827497320592) (lf 8043699249423435006004) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 186922681647124) (lf 1103486372645683226) (lf 186922681647124) (lf 186922681647124)) (node (lf 3277083) (lf 7305793441184017317910) (lf 3277083) (lf 3277083))) (node (node (lf 10537304204) (lf 819740902141902876) (lf 10537304204) (lf 10537304204)) (node (lf 1405189058732654632) (lf 1008906378532274230) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 7181475939) (lf 1103496271203270726) (lf 7181475939) (lf 7181475939)) (node (lf 3490135) (lf 7305658340891777351716) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 864783496492089384) (lf 127557846040656) (lf 11074084997)) (node (lf 3288670247) (lf 864783495485456424) (lf 3288670247) (lf 3288670247)) (node (lf 1035941177349128326) (lf 8265123246295321624660) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 8191291192222633558024) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433745) (lf 100062269456395) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 8634031084182186917932) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1103475376321282056) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 118757188173844) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1080990361923141643) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1008905279020646452) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 1103478676735262756) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 1071984264730230806) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 8855355975473992138780) (lf 14966579351) (lf 14966579351)) (node (lf 1423172670111186972) (lf 1080963974181027894) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 13208400242012121219142) (lf 1103512765488545886) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506533) (lf 1044939578295173158) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 918828887084204043) (lf 1368199) (lf 1368199)) (node (lf 128104984289417) (lf 981877085797302312) (lf 128104984289417) (lf 128104984289417)) (node (lf 99740291233316286277107722) (lf 1080980466855444564) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1080995317645164718) (lf 7453151215494289850380) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957261) (lf 1080969472745799744) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 8486511174787770613804) (lf 16040583343) (lf 16040583343)) (node (lf 7583965263) (lf 1103473177566429196) (lf 7583965263) (lf 7583965263)) (node (lf 3318163) (lf 8781541973183208931348) (lf 3318163) (lf 3318163))) (node (node (lf 14496743572) (lf 756690507358601244) (lf 14496743572) (lf 14496743572)) (node (lf 3691405351) (lf 1008905280631341108) (lf 3691405351) (lf 3691405351)) (node (lf 1826911) (lf 134705745018918) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 936839987327189024) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 1008892085149630492) (lf 15235063971) (lf 15235063971)) (node (lf 4362592305) (lf 954868682172563520) (lf 4362592305) (lf 4362592305)) (node (lf 135805726941383) (lf 7305586267904576503816) (lf 135805726941383) (lf 135805726941383)) (node (lf 3482023) (lf 972874287944171562) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1071984266475061296) (lf 1106053)) (node (lf 6641602578041397330052) (lf 7527082322370501181480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 105561170149440) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 7305649318299359805448) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017446539126980612) (lf 918833285130780683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 810742498980167724) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8855446081551400173658) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 8781415867995595816972) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 123154362794070) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 7527136372163099492404) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728595) (lf 134700240994326) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 7674593214670058078230) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 8486313007608072929308) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691421737) (lf 864791192066850870) (lf 3691421737) (lf 3691421737)) (node (lf 193520556818512) (lf 1103496270666399806) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490125) (lf 999907975236206624) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 85770967482396) (lf 972891882009526342) (lf 872488965)) (node (lf 127005875314855) (lf 8633895973994342301736) (lf 127005875314855) (lf 127005875314855)) (node (lf 116561924366530) (lf 1080976068271964236) (lf 116561924366530) (lf 116561924366530)) (node (lf 15906726061) (lf 972885280778911752) (lf 15906726061) (lf 15906726061))) (node (node (lf 385041) (lf 1053941278180196404) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 864785693166534700) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 128650914381924) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007253) (lf 999917873928060940) (lf 2007253) (lf 2007253))) (node (node (lf 12147925139) (lf 1053965465221333003) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 8633995059783214399540) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 134704671178778) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 7674737329858134196246) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 8043645193033766928412) (lf 4228128799) (lf 4228128799)) (node (lf 12013887643) (lf 981884781036519478) (lf 12013887643) (lf 12013887643)) (node (lf 15772475619) (lf 1103512763877933126) (lf 15772475619) (lf 15772475619)) (node (lf 3473755) (lf 1044931881579446308) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 954855489039663144) (lf 1071984268622544976) (lf 13221601413)) (node (lf 26940786647049) (lf 8633995053186144632872) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436399685) (lf 981901275053113428) (lf 5436399685) (lf 5436399685)) (node (lf 110620845065368920025317422) (lf 1044957168468213768) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 100064887242806) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1008900880974135340) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1103490769484300296) (lf 14027448523) (lf 14027448523)) (node (lf 1999084) (lf 8191102047635353419796) (lf 1999084) (lf 1999084))) (node (node (lf 10256777044239291965446) (lf 128650914381831) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3557187621) (lf 1080962874132316212) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224209946) (lf 1103492970386636836) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 1044931880908357658) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164884652048) (lf 954848889621086236) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953575607) (lf 8265060184905422045248) (lf 12953575607) (lf 12953575607)) (node (lf 131407277777123) (lf 630578716770140168) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359083) (lf 7674737338654227218470) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11342520453) (lf 1008900880973791243) (lf 11342520453) (lf 11342520453)) (node (lf 1044931881915957384) (lf 92367030616104) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129206509478091) (lf 1053962166686400598) (lf 129206509478091) (lf 129206509478091)) (node (lf 202317723713616) (lf 1044916486805815308) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 3288604689) (lf 112159246549068) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 1053936877919043628) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 1103490769752735756) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 127557845549076) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 3691307031) (lf 98964100382772) (lf 3691307031) (lf 3691307031)) (node (lf 53332690001951) (lf 1103496269324222506) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227975) (lf 1071950177184858144) (lf 3227975) (lf 3227975))) (node (node (lf 12013887651) (lf 1008892086491807772) (lf 12013887651) (lf 12013887651)) (node (lf 532513) (lf 1035933474257289280) (lf 532513) (lf 532513)) (node (lf 9076870068535266394310) (lf 1044917586049024008) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424627) (lf 127557845729322) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 1044939578966261808) (lf 90117)) (node (lf 55528357437477) (lf 1035913684256079900) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953567408) (lf 981890278594658368) (lf 12953567408) (lf 12953567408)) (node (lf 9076870067985174806694) (lf 738665108095631368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 94567060668460) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 6715425585324827770924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 1053965465221333078) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192074417) (lf 8781325796003048243212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 112159515148364) (lf 14026940557) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 7084369478396991160372) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178595533) (lf 1103512759985618956) (lf 132505178595533) (lf 132505178595533)) (node (lf 3178765) (lf 936831191234117654) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 8633850931400998748188) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 1053941276905127988) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087583) (lf 1103489672657010736) (lf 6376087583) (lf 6376087583)) (node (lf 3457353) (lf 1071953475719790624) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204359) (lf 774704907143184412) (lf 7674737355146901635140) (lf 1204359)) (node (lf 810742502202318980) (lf 810740298614734888) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 8855392030659290234956) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 7305658325498614562824) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 98965375336500) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020251149) (lf 8043600165833586163756) (lf 3020251149) (lf 3020251149)) (node (lf 1495237412451287052) (lf 8634112174264247173210) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023669) (lf 8781442889593360089100) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 128649974693895) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 864790091213045812) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916739) (lf 1103490770423824406) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 8781415873493153955862) (lf 3211543) (lf 3211543))) (node (node (lf 2214830093) (lf 7527091322972686172188) (lf 2214830093) (lf 2214830093)) (node (lf 4362510377) (lf 918834387595395126) (lf 4362510377) (lf 4362510377)) (node (lf 123709958062288) (lf 1103492972534120516) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391829) (lf 1071971067906097184) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 85770967646236) (lf 1044957172628963398) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 864783493203755048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 116561924366468) (lf 1080976068808933452) (lf 116561924366468) (lf 116561924366468)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 98965375615028) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 7822338316140471222316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 1103458883646619656) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8781325800401094754324) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925125) (lf 128649974808587) (lf 12147925125) (lf 12147925125)) (node (lf 1482931) (lf 8265096207105371308084) (lf 1482931) (lf 1482931)) (node (lf 1098997070629994644) (lf 134701985955872) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3309861) (lf 972891878788300822) (lf 3309861) (lf 3309861))) (node (node (lf 4228112407) (lf 8855301932278463594524) (lf 4228112407) (lf 4228112407)) (node (lf 104465551409306) (lf 8634085132875273601078) (lf 104465551409306) (lf 104465551409306)) (node (lf 55531981545509) (lf 1103503968455868496) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440993) (lf 1044946175230820388) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 92368037412904) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 8634031081983163662376) (lf 128104447402149) (lf 128104447402149)) (node (lf 180324605132808) (lf 1035944469373681748) (lf 180324605132808) (lf 180324605132808)) (node (lf 132507192058031) (lf 6051198665889813790732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 105562176782400) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 8265123224305089069100) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 134705744773128) (lf 14966972619) (lf 14966972619)) (node (lf 210014103650366) (lf 7305703368091958116372) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 819742003734659206) (lf 131949449314315) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99517816152213) (lf 8634058110177997701172) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 1103512761596231716) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178809) (lf 8191291202118238208026) (lf 3178809) (lf 3178809))) (node (node (lf 1335331) (lf 1053928081825906716) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 954868679890862144) (lf 12819292335) (lf 12819292335)) (node (lf 131407277777063) (lf 8781280757807751200776) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 8191291208715307974694) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 7674755358550294872112) (lf 155659)) (node (lf 95119098552483) (lf 6715389554328785485864) (lf 95119098552483) (lf 95119098552483)) (node (lf 5033730115) (lf 981890279936835648) (lf 5033730115) (lf 5033730115)) (node (lf 131957033582760) (lf 891787497707929608) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1269899) (lf 819754091852234763) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 810742496698466348) (lf 11611234467) (lf 11611234467)) (node (lf 8634004080183119200394) (lf 8053882966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057660081) (lf 936825693675978764) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 936845489248239752) (lf 1035944471588290644) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524526761) (lf 8043600170231632674868) (lf 97318524526761) (lf 97318524526761)) (node (lf 132505178579089) (lf 1103486372243030036) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326221) (lf 6125057705276382412822) (lf 3326221) (lf 3326221))) (node (node (lf 14698143899) (lf 7084360458003596869660) (lf 14698143899) (lf 14698143899)) (node (lf 855784546461073558) (lf 864791189785149494) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008928926708908190) (lf 134704671359024) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260747) (lf 127556100014112) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 918820090991050763) (lf 972891881875308612) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 810740299956912168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6778626117) (lf 1053954470104973388) (lf 6778626117) (lf 6778626117)) (node (lf 1071986469458690250) (lf 7305676339897124077576) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 6346382602072256233604) (lf 98965107015732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 8855256905078282829868) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1080987063388242016) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 1044943974596919308) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 8053768203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7084346957107568115856) (lf 864790092555223092) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1744981) (lf 134705744887830) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 8781442895090918227990) (lf 3162395) (lf 3162395))) (node (node (lf 10537353364) (lf 819740900799725596) (lf 10537353364) (lf 10537353364)) (node (lf 1405158271735988264) (lf 8855392018564662329398) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 15101264080) (lf 134705745264708) (lf 15101264080) (lf 15101264080)) (node (lf 3359063) (lf 6494001601647080685604) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 810740301231980584) (lf 1044957172897398858) (lf 4630814725)) (node (lf 26940786663461) (lf 8486367057400671240232) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768159698950) (lf 1053958868151484500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929839) (lf 7674755336560062316552) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187979) (lf 954863185621057590) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 918828890037256236) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 134699301470216) (lf 7449747535) (lf 7449747535)) (node (lf 974903) (lf 882786895388737556) (lf 974903) (lf 974903))) (node (node (lf 117108525670533) (lf 9329115236) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 8855392017465150701620) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248573974) (lf 16443441184) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260711) (lf 999917874599149590) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 918820092602056732) (lf 12819095707) (lf 12819095707)) (node (lf 434221) (lf 100063612010550) (lf 434221) (lf 434221)) (node (lf 195719848296484) (lf 16443572440) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391845) (lf 1044928583178731558) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 810742500255236140) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 92367030501416) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979623499) (lf 8634112170965712289876) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913796782) (lf 7010429357724455305228) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140957193) (lf 1053947874981527616) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8855419034664868462636) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1103466580496564236) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 972885281584218132) (lf 3260675) (lf 3260675))) (node (node (lf 14563844233) (lf 7084306414808068325404) (lf 14563844233) (lf 14563844233)) (node (lf 134152566636692) (lf 8486511179185817124916) (lf 134152566636692) (lf 134152566636692)) (node (lf 122060489179290) (lf 1103496269055787046) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309881) (lf 936838887815544864) (lf 3309881) (lf 3309881))) (node (node (lf 11208532131) (lf 8634058096983858167836) (lf 11208532131) (lf 11208532131)) (node (lf 532543) (lf 8486457142587358347328) (lf 532543) (lf 532543)) (node (lf 131407143526599) (lf 6051207670890045292552) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408241) (lf 1044957170481479718) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 127557845778480) (lf 548883)) (node (lf 95119098552453) (lf 774711502937882664) (lf 95119098552453) (lf 95119098552453)) (node (lf 14161584323) (lf 1035933474257403968) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 1071931485487104008) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217805837) (lf 864790093830291508) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772016811) (lf 8486313016404165951532) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1008926170010091610) (lf 1679437) (lf 1679437)) (node (lf 1085498367919390896) (lf 1044925282898968588) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 1080980467862077524) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 8633895980591412068404) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080978823360118928) (lf 134704671129620) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260687) (lf 7674584207470803320854) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 8043591149838238384156) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220062870) (lf 8486367065097252634678) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610177917086) (lf 1103489673596534846) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391821) (lf 127556502716448) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 85770967367708) (lf 1044957172494745668) (lf 1597603)) (node (lf 127004935774371) (lf 819747496929968168) (lf 127004935774371) (lf 127004935774371)) (node (lf 55531042021381) (lf 981896877006602316) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071985919098699946) (lf 1044931879700398088) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046286980775231620) (lf 1053941275965161479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 864785692227010604) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 1053965466160939104) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 8191291194421656813580) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046450943836164) (lf 119854821228555) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8855301943827497287824) (lf 8265060178308352278580) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1531270608053633044) (lf 1103489671180615706) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293467) (lf 7674728322658879438870) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 7527136358968959959068) (lf 1302559) (lf 1302559)) (node (lf 12819259563) (lf 100062269718582) (lf 12819259563) (lf 12819259563)) (node (lf 6778806339) (lf 134704671539270) (lf 6778806339) (lf 6778806339)) (node (lf 3359067) (lf 7674593222366639472676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 864783491727163403) (lf 1071975472529522768) (lf 13221568645)) (node (lf 26940786663433) (lf 7822338313941447966760) (lf 26940786663433) (lf 26940786663433)) (node (lf 126457193447558) (lf 981901273710936148) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076833839) (lf 1044949471886704648) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 1080963975187660854) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 8855392013067104190508) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1103478674856214536) (lf 6375989319) (lf 6375989319)) (node (lf 16577773750) (lf 999880487445200916) (lf 16577773750) (lf 16577773750))) (node (node (lf 47832446984211) (lf 126452897874022) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 98962758090804) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 1103486373316771876) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 118757590827034) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 918820093944234012) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 7822338327135587500096) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 134706148212846) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359079) (lf 7305793449980110340134) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 954857688062918700) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 8634085125178692206632) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291233317385788735498) (lf 1008926169741606998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 7674512144379207122956) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731785) (lf 105562176946240) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 8634085127377715462188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 1103478675124649996) (lf 62128917192783) (lf 62128917192783)) (node (lf 3350935) (lf 8191291198819703324692) (lf 3350935) (lf 3350935))) (node (node (lf 118757323341960) (lf 6641602571436743295004) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691405335) (lf 1035926877187637300) (lf 3691405335) (lf 3691405335)) (node (lf 53332690034775) (lf 1103512761730449446) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309887) (lf 127554489204768) (lf 3309887) (lf 3309887))) (node (node (lf 11476983971) (lf 8486511165991677591580) (lf 11476983971) (lf 11476983971)) (node (lf 4362592289) (lf 981890277923536960) (lf 4362592289) (lf 4362592289)) (node (lf 135805726941351) (lf 7453160220494521352200) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506545) (lf 1044942877098541098) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 972886383914434622) (lf 1138821)) (node (lf 810742502202319010) (lf 7822230227550390878248) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15235342531) (lf 8634112159970596012096) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 7674584199774221926408) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112709673787525) (lf 918833289358835764) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 7084369473998944649260) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1008926171352268890) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 7010555458514021908492) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 9060515926) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 7822284277342989189172) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 1103472078725873686) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 972868789043773462) (lf 3195157) (lf 3195157))) (node (node (lf 1946378261) (lf 8633886960198017777692) (lf 1946378261) (lf 1946378261)) (node (lf 8120623157) (lf 7822338321638029361206) (lf 8120623157) (lf 8120623157)) (node (lf 193520556818464) (lf 134704671473726) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178833) (lf 127556636950560) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 1035913683047514123) (lf 1044949476047454278) (lf 1409359877)) (node (lf 127005338427555) (lf 8855256902879259574312) (lf 127005338427555) (lf 127005338427555)) (node (lf 954875284410613892) (lf 112158239916108) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177933) (lf 8191237149027105013768) (lf 16175177933) (lf 16175177933))) (node (node (lf 647185) (lf 1080962874132037643) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 8486367059599694495788) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 131949449314404) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007221) (lf 127557845483532) (lf 2007221) (lf 2007221))) (node (node (lf 14295408787) (lf 123154362990688) (lf 14295408787) (lf 14295408787)) (node (lf 3691405347) (lf 8855355988668131672116) (lf 3691405347) (lf 3691405347)) (node (lf 119311307415701) (lf 134705744920602) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244321) (lf 972886381230080022) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 8265006121918684200988) (lf 6375612447) (lf 6375612447)) (node (lf 12752142506) (lf 8634058111277509328950) (lf 12752142506) (lf 12752142506)) (node (lf 15504007363) (lf 1103496271471706186) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 1044939578160955428) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 92368037134376) (lf 127558248759390) (lf 11074183301)) (node (lf 2751766537) (lf 8855355982071061905448) (lf 2751766537) (lf 2751766537)) (node (lf 4765294601) (lf 1008922871475208276) (lf 4765294601) (lf 4765294601)) (node (lf 132507192090855) (lf 1071984263790706696) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302663) (lf 954868683179196480) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 94564711579692) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1103492968507588616) (lf 14027448519) (lf 14027448519)) (node (lf 7449862207) (lf 1044926382947483668) (lf 7449862207) (lf 7449862207))) (node (node (lf 84023517546408279781031942) (lf 128651921129578) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434213) (lf 98964100268084) (lf 434213) (lf 434213)) (node (lf 1558295504352788506) (lf 1103496268921569316) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 972885281986871322) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516225564) (lf 8634031075386093895708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 918839883811356736) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643271) (lf 6124949611188743929864) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391851) (lf 972886382303821862) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11342585993) (lf 94564711235595) (lf 11342585993) (lf 11342585993)) (node (lf 1044931881915941000) (lf 8634112146776456478760) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 120410282221763) (lf 1080983764853276758) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317723713584) (lf 8781316788803793485836) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5436088337) (lf 112156897542155) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 94566053871660) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395921) (lf 1103496267310956556) (lf 53331750395921) (lf 53331750395921)) (node (lf 3211529) (lf 1044957169273520148) (lf 3211529) (lf 3211529))) (node (node (lf 10404098780955983101962) (lf 7822194192156302082076) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638307581975) (lf 8634112153373526245428) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338127) (lf 134704671309866) (lf 6510338127) (lf 6510338127)) (node (lf 3260743) (lf 855780690384781344) (lf 3260743) (lf 3260743))) (node (node (lf 15235113123) (lf 1035913683048103964) (lf 15235113123) (lf 15235113123)) (node (lf 4362477601) (lf 1053947873035206720) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266394278) (lf 8781325793804024987656) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506547) (lf 1071975469979385898) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 972885283463266352) (lf 155653)) (node (lf 55528894308389) (lf 1053928082765594652) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581232) (lf 8486484164185122619456) (lf 1581232) (lf 1581232)) (node (lf 132506789404841) (lf 747672307484590088) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 352267) (lf 94566053412875) (lf 352267) (lf 352267)) (node (lf 10994736874783047434250) (lf 7084360466799689891884) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314800843) (lf 1080987063388209238) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507191877809) (lf 6272586616372495335436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 7527091336166825705524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353743) (lf 134700106776596) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195149) (lf 118757322391574) (lf 3195149) (lf 3195149))) (node (node (lf 10537361555) (lf 8855211860285916020764) (lf 10537361555) (lf 10537361555)) (node (lf 135802505322663) (lf 1080962874669400116) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195727) (lf 1103490772168654896) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490121) (lf 891817184522125344) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335431) (lf 810733704162213916) (lf 972886384317087812) (lf 1335431)) (node (lf 1368103) (lf 8486313014205142695976) (lf 1368103) (lf 1368103)) (node (lf 6778560579) (lf 954875279242330188) (lf 6778560579) (lf 6778560579)) (node (lf 131407411962027) (lf 7674593206973476683784) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479093893) (lf 981883683873701940) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703013) (lf 8264961094718503436332) (lf 3288703013) (lf 3288703013)) (node (lf 1495239061920055308) (lf 8855491117547673960538) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007267) (lf 1044942875085275148) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 128649974693899) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607913) (lf 8486367063997741006900) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916691) (lf 1103496267982045206) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 7305703369191469744150) (lf 3227927) (lf 3227927))) (node (node (lf 1946329101) (lf 7822239228152575868956) (lf 1946329101) (lf 1946329101)) (node (lf 8120705077) (lf 8265096208204882935862) (lf 8120705077) (lf 8120705077)) (node (lf 15101313240) (lf 1103496271069052996) (lf 15101313240) (lf 15101313240)) (node (lf 3424597) (lf 122060286967840) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 85769960259595) (lf 1071984267951456326) (lf 4630618117)) (node (lf 8486322024707362447494) (lf 8043645199630836695080) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1630279) (lf 981901273039814740) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 972886380290555912) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 864791193073483830) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 918828887755554860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 1103463281693196296) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 972862191839690772) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 131950455947364) (lf 14295408773) (lf 14295408773)) (node (lf 12148170915) (lf 954862083760619572) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 134703328296992) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 8191291199919214952470) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 864776898415689756) (lf 6375596055) (lf 6375596055)) (node (lf 532533) (lf 1008906380142968886) (lf 532533) (lf 532533)) (node (lf 195719848542276) (lf 134705745363024) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490145) (lf 1044949473765752868) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 92367030124555) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 954855488033030184) (lf 97318121824393) (lf 97318121824393)) (node (lf 180325276237832) (lf 1053958868151599188) (lf 180325276237832) (lf 180325276237832)) (node (lf 131407411994831) (lf 6124985642184786214924) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 105559827677195) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 981879283478380588) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1103512759717183496) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 972874286467776532) (lf 3195139) (lf 3195139))) (node (node (lf 10134659209) (lf 6346436651858344083484) (lf 10134659209) (lf 10134659209)) (node (lf 134152566751396) (lf 8855419039062914973748) (lf 134152566751396) (lf 134152566751396)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211577) (lf 999917874867585050) (lf 3211577) (lf 3211577))) (node (node (lf 2617548835) (lf 85769960734748) (lf 2617548835) (lf 2617548835)) (node (lf 12819292319) (lf 8043735284817523802176) (lf 12819292319) (lf 12819292319)) (node (lf 135805324288199) (lf 1044916486537379848) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309935) (lf 1044949473899970598) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 972888581998198832) (lf 286731)) (node (lf 99517145063587) (lf 7084324435803647606824) (lf 99517145063587) (lf 99517145063587)) (node (lf 5033746499) (lf 1008911876358930496) (lf 5033746499) (lf 5033746499)) (node (lf 15638249640) (lf 909801896485847048) (lf 15638249640) (lf 15638249640))) (node (node (lf 1400971) (lf 864790088797028359) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 8043591158634331406380) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 126451891093590) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506789224625) (lf 118756651302924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 1035944469373550603) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 8264961099116549947444) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353681) (lf 1103489670777962516) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162383) (lf 7010501420816051503126) (lf 3162383) (lf 3162383))) (node (node (lf 14698111123) (lf 7527082315773431414812) (lf 14698111123) (lf 14698111123)) (node (lf 1107989974220161190) (lf 8043645207327418089526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160269373598) (lf 1103503966308384816) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293515) (lf 891820483057057824) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 954848888546885639) (lf 1044949475913236548) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 7084369471799921393704) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6778691653) (lf 112158239801420) (lf 6778691653) (lf 6778691653)) (node (lf 1071986469458690218) (lf 7453250292487068925960) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7526974222789667537028) (lf 98962757812235) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 819749698234925100) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 123153356193888) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 8781541968785162420236) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1035947767908483083) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320616) (lf 7822338320538517733428) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 46734814781461) (lf 134700509429786) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195163) (lf 972881983183503382) (lf 3195163) (lf 3195163))) (node (node (lf 10537353356) (lf 8633895967397272535068) (lf 10537353356) (lf 10537353356)) (node (lf 1405189058732671028) (lf 954863184614424630) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1859683) (lf 1103512763743715396) (lf 1859683) (lf 1859683)) (node (lf 3408215) (lf 7010510435711887654948) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 819747500218302504) (lf 1071984268219891786) (lf 9463472261)) (node (lf 2751782949) (lf 8633941009990616088616) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 1080980466318360660) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211047) (lf 1044946173351772168) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187975) (lf 100064618528822) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 8265096202707324796972) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 891794094777696276) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 1053968763756265483) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 954862085102796852) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 16443572256) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 127557845565462) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 8486421093999130017820) (lf 14966579355) (lf 14966579355)) (node (lf 434205) (lf 1035927977907241014) (lf 434205) (lf 434205)) (node (lf 1892455) (lf 134706148081774) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 1044931881713664038) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 819749693805658123) (lf 1122439) (lf 1122439)) (node (lf 128104984289445) (lf 8486484150990983086120) (lf 128104984289445) (lf 128104984289445)) (node (lf 99739700883462732043010058) (lf 8855491114249139077204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 7231790286609372577804) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731789) (lf 1053947873035026443) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 981879284820557868) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 134699569905676) (lf 1712209) (lf 1712209)) (node (lf 3285391) (lf 7674737328758622568468) (lf 3285391) (lf 3285391))) (node (node (lf 10067542152) (lf 8264898035527627112476) (lf 10067542152) (lf 10067542152)) (node (lf 1499191) (lf 8634085131775761973300) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 134704671277094) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309885) (lf 127554354970656) (lf 3309885) (lf 3309885))) (node (node (lf 11476967587) (lf 8855419025868775440412) (lf 11476967587) (lf 11476967587)) (node (lf 4362592305) (lf 8634031095177303195712) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526567) (lf 6124994647185017716744) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441009) (lf 1071984265803972646) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 1071975470382039088) (lf 548899)) (node (lf 99517145063557) (lf 6715425583125804515368) (lf 99517145063557) (lf 99517145063557)) (node (lf 15235326147) (lf 1053947873035321408) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 6125057697579801018376) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 918833285130780679) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15771984035) (lf 8633886968994110799916) (lf 15771984035) (lf 15771984035)) (node (lf 44535388921925) (lf 8486511200076538052698) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085498367650955440) (lf 1044926382410612748) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5570224147) (lf 116557293224020) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607919) (lf 8855256909476329340980) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670224) (lf 1103503964429336596) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293455) (lf 1044925283570057238) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 8264952078723155656732) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 8633941017687197483062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1103490773108179006) (lf 1843297) (lf 1843297)) (node (lf 3440973) (lf 936857579513495584) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7158066364012550996100) (lf 1008892087498440732) (lf 1071984267817238596) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 8043600163634562908200) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289283) (lf 1008918473428697164) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177963) (lf 1044939576281907208) (lf 16175177963) (lf 16175177963))) (node (node (lf 139271) (lf 1053941277911760948) (lf 139271) (lf 139271)) (node (lf 130303739125901) (lf 8043645201829859950636) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 1080987063925211232) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 1044949472155140108) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645553156100) (lf 1035951066443415563) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8855301943827363070096) (lf 918833286741590068) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1531270608053633044) (lf 1103490770692259866) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326235) (lf 972885281718435862) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 7822284264148849655836) (lf 2214846491) (lf 2214846491)) (node (lf 12819259547) (lf 1053942375477067830) (lf 12819259547) (lf 12819259547)) (node (lf 6778806307) (lf 1103503967784779846) (lf 6778806307) (lf 6778806307)) (node (lf 3391835) (lf 8191102056431446442020) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 864783496760524840) (lf 1044957173300052048) (lf 10000375941)) (node (lf 2751782921) (lf 918826688732299304) (lf 2751782921) (lf 2751782921)) (node (lf 126457663250566) (lf 8634058127770183745620) (lf 126457663250566) (lf 126457663250566)) (node (lf 7449960527) (lf 8781587002582412951560) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302667) (lf 100064618807350) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 954857687056285740) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1103486371437723656) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 127553281196052) (lf 25233924214) (lf 25233924214))) (node (node (lf 10256632915856606773254) (lf 126451891093515) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434227) (lf 1035926877187522612) (lf 434227) (lf 434227)) (node (lf 1558297154224275530) (lf 1103489671851704356) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 1044926383350136858) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 8043735265026314502172) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592311) (lf 918839882871832640) (lf 4362592311) (lf 4362592311)) (node (lf 13208400238163494748198) (lf 5460866824533992112136) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424615) (lf 7674728331454972461094) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 954857684640038923) (lf 1122313) (lf 1122313)) (node (lf 1044931881915957412) (lf 1008898683561574440) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 113813212455107) (lf 119853479051350) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974385) (lf 972858892767887372) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 105561169854475) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 1008900882584829996) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 1103486371706159116) (lf 6510223437) (lf 6510223437)) (node (lf 3482023) (lf 1044949472692011028) (lf 3482023) (lf 3482023))) (node (node (lf 14496743560) (lf 6715389547731715719196) (lf 14496743560) (lf 14496743560)) (node (lf 4228309031) (lf 1053941275965554740) (lf 4228309031) (lf 4228309031)) (node (lf 6510338139) (lf 1103489672254357546) (lf 6510338139) (lf 6510338139)) (node (lf 3350935) (lf 1071947978161569824) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 8634085118581622439964) (lf 12013854883) (lf 12013854883)) (node (lf 35738356162593) (lf 1008911876090413120) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 7674521149379438624776) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 1044943976610185258) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 126452897726475) (lf 8191291221909447508030) (lf 1204357)) (node (lf 774711505958748292) (lf 810740297675210792) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161633475) (lf 1035933475465379904) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 1044925282630533128) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293082253) (lf 954862082686615559) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288703019) (lf 7527091331768779194412) (lf 3288703019) (lf 3288703019)) (node (lf 1495239061920104516) (lf 1053962166686482522) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 7305703363693911605260) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 6711590923) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 864790090273521716) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 1103478675795738646) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 8191102048734865047574) (lf 3227925) (lf 3227925))) (node (node (lf 1946378253) (lf 8855247889082935050268) (lf 1946378253) (lf 1946378253)) (node (lf 4362526761) (lf 918834386253217846) (lf 4362526761) (lf 4362526761)) (node (lf 1585320401457250336) (lf 134705745215550) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211601) (lf 1071965570347876384) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 1053928083772227612) (lf 999917877820375110) (lf 2483101701)) (node (lf 127005875298467) (lf 819747499211669544) (lf 127005875298467) (lf 127005875298467)) (node (lf 112163408068740) (lf 8634112166567665778764) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175177901) (lf 1044942874816839688) (lf 16175177901) (lf 16175177901))) (node (node (lf 253963) (lf 98964099989511) (lf 253963) (lf 253963)) (node (lf 130303739076749) (lf 8633941012189639344172) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 1053968764695822438) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 1044957168736649228) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 123153356161035) (lf 10537312389) (lf 10537312389)) (node (lf 3691405331) (lf 918833288083767348) (lf 3691405331) (lf 3691405331)) (node (lf 1098997070630109380) (lf 134701180551200) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3277089) (lf 8191246163922941165590) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 864776897073512476) (lf 2080595991) (lf 2080595991)) (node (lf 12752142490) (lf 8855419040162426601526) (lf 12752142490) (lf 12752142490)) (node (lf 15504007331) (lf 134704671572042) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 8191237164420267802660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 1035920282600914984) (lf 130857454731374) (lf 13221666949)) (node (lf 3288670217) (lf 918826691014000680) (lf 3288670217) (lf 3288670217)) (node (lf 5436399625) (lf 8634085149367948017748) (lf 5436399625) (lf 5436399625)) (node (lf 132507192090831) (lf 5534689831825006821388) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 105562176667712) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 1053936877918928940) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1103496267042521096) (lf 14966989007) (lf 14966989007)) (node (lf 210014640652382) (lf 6494019607249497178132) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671546515) (lf 128650914381835) (lf 10671546515) (lf 10671546515)) (node (lf 434197) (lf 8265123228703135580212) (lf 434197) (lf 434197)) (node (lf 12765570287405265141786) (lf 134704671260708) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260721) (lf 1044942876024799258) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972919820304) (lf 8855392004271011168284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575583) (lf 8486421113790339317824) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643239) (lf 7453115184498247565320) (lf 128108608643239) (lf 128108608643239)) (node (lf 3441003) (lf 8191246172719034187814) (lf 3441003) (lf 3441003)))) (node (node (node (lf 756683911430455428) (lf 1035922479140667403) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 1035920281325846568) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 119854821228630) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657386792661942320) (lf 7305586270103599759372) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436219409) (lf 1035940071326973963) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 1035922480349102124) (lf 62126769446957) (lf 62126769446957)) (node (lf 7584096337) (lf 134704671064076) (lf 7584096337) (lf 7584096337)) (node (lf 3227913) (lf 1071984264596013076) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 8264916049926136627228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841255) (lf 8855473082258443518004) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338079) (lf 134705745051690) (lf 6510338079) (lf 6510338079)) (node (lf 3293511) (lf 891809487940616224) (lf 3293511) (lf 3293511))) (node (node (lf 8338730055520019054755) (lf 1053928081826021404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953567408) (lf 1080969471202082880) (lf 12953567408) (lf 12953567408)) (node (lf 8781695141208057757862) (lf 693629111553441800) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3252619) (lf 1044957170749915178) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 1044942877501194288) (lf 286725)) (node (lf 55528894341157) (lf 1080949680529866780) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 8634058116775067467840) (lf 1597507) (lf 1597507)) (node (lf 16108036326) (lf 765686706262507528) (lf 16108036326) (lf 16108036326))) (node (node (lf 614411) (lf 819754091852234759) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 7527082324569524437036) (lf 11745468587) (lf 11745468587)) (node (lf 129207314768067) (lf 123153356161110) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507057856721) (lf 972862191302819852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940553) (lf 116557293060180) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491191824) (lf 7822239241346715402292) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353741) (lf 1103472078591655956) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244301) (lf 127553415413782) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 774704905868115996) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802505322647) (lf 7527136373262611120182) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195679) (lf 1103492971191943216) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162443) (lf 118760006991904) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 819740903148535836) (lf 1044943978355015748) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 8633886966795087544360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042021443) (lf 981896874993303628) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411765419) (lf 8191102041038283653128) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552835717) (lf 1008905281637974068) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 819749696892747820) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1053962167626055770) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 7674737324360576057356) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 131950455947350) (lf 12013756563) (lf 12013756563)) (node (lf 132503030800529) (lf 8633941016587685855284) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569923) (lf 134704671146006) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 972874286601994262) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 819740899860201500) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120606761) (lf 954863183272247350) (lf 8120606761) (lf 8120606761)) (node (lf 15101313232) (lf 134704671522884) (lf 15101313232) (lf 15101313232)) (node (lf 3473749) (lf 15571025952) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 85771236081692) (lf 8191291228506517274698) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8265006128515753967656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839052867) (lf 1008922871206690900) (lf 5839052867) (lf 5839052867)) (node (lf 7584211051) (lf 1044943974328483848) (lf 7584211051) (lf 7584211051))) (node (node (lf 647215) (lf 864791188308672523) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 918828888695078956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 1103464381204840456) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 792714901499150356) (lf 974951) (lf 974951))) (node (node (lf 14295670933) (lf 131948912345099) (lf 14295670933) (lf 14295670933)) (node (lf 12148170899) (lf 8486457135990288580660) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 134703462531104) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211559) (lf 1044949472826228758) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 7822338307344378200092) (lf 6375858207) (lf 6375858207)) (node (lf 532525) (lf 1053942375477182518) (lf 532525) (lf 532525)) (node (lf 195719848542244) (lf 1103512764549021776) (lf 195719848542244) (lf 195719848542244)) (node (lf 3514795) (lf 127557845680164) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 810742499986800684) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 981877083784003624) (lf 128104984289447) (lf 128104984289447)) (node (lf 180325276221448) (lf 1080980466318475348) (lf 180325276221448) (lf 180325276221448)) (node (lf 131407411994799) (lf 6272559594774731063308) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574581133446) (lf 1035933476472012864) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 8486484153190006341676) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1103463281961631756) (lf 14966972615) (lf 14966972615)) (node (lf 3219847) (lf 1044931880505704468) (lf 3219847) (lf 3219847))) (node (node (lf 14563860629) (lf 6641584557038233780252) (lf 14563860629) (lf 14563860629)) (node (lf 134152566751380) (lf 981883682867068980) (lf 134152566751380) (lf 134152566751380)) (node (lf 122060489244874) (lf 1103489671985922086) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227961) (lf 127557845598234) (lf 3227961) (lf 3227961))) (node (node (lf 2885984291) (lf 8265123215508996046876) (lf 2885984291) (lf 2885984291)) (node (lf 864796144030826654) (lf 8265096213702441074752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805324288167) (lf 5682272789415183171592) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342703) (lf 999917875672891430) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 972891880533131312) (lf 548875)) (node (lf 99517413499043) (lf 7822194198753371848744) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 8634085138372831739968) (lf 13356277955) (lf 13356277955)) (node (lf 16108036264) (lf 936823494652723208) (lf 16108036264) (lf 16108036264))) (node (node (lf 1663115) (lf 864790093561856052) (lf 1663115) (lf 1663115)) (node (lf 15772000427) (lf 8264952087519248678956) (lf 15772000427) (lf 15772000427)) (node (lf 8634058123378647646346) (lf 128650914381910) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1085498367919587536) (lf 127552744325132) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 1053958870097805396) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 819754094939258932) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670284) (lf 1103490770289606676) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3211535) (lf 7231862349700968775702) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 7822230220953321111580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974220161174) (lf 8265006136212335362102) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008928926708908190) (lf 134705745100848) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342667) (lf 936856480001851424) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 127557845942340) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 7527091329569755938856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6778560517) (lf 8265123241897275113548) (lf 6778560517) (lf 6778560517)) (node (lf 1071986469458493610) (lf 7674611221371986198536) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046280383705464964) (lf 1035926879402246196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 7527136367765052981292) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 8855473106447699329120) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 972888579582279692) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 1053962166686400523) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 918833285802065972) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 186922681647172) (lf 1103475377529241626) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244315) (lf 1044939577221431318) (lf 3244315) (lf 3244315))) (node (node (lf 86321998758028) (lf 8855256896282189807644) (lf 86321998758028) (lf 86321998758028)) (node (lf 1405189058732671016) (lf 981884780365398070) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 6913040483) (lf 1103492972668338246) (lf 6913040483) (lf 6913040483)) (node (lf 3424599) (lf 7231871364596804927524) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 819747494782369803) (lf 999917878491463760) (lf 10000343173)) (node (lf 22542605918217) (lf 8855301938875533361192) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263053914246) (lf 116556286312532) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584211023) (lf 972891877848776712) (lf 7584211023) (lf 7584211023))) (node (node (lf 1302673) (lf 1008906381149601846) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 954857685714108460) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1103473177297993736) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 936830091722489876) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 1080990363466727526) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 981883680853770292) (lf 1466531) (lf 1466531)) (node (lf 15034163412) (lf 1103473179177041956) (lf 15034163412) (lf 15034163412)) (node (lf 3326247) (lf 1071975468637208598) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 8633995046589074866204) (lf 12819095703) (lf 12819095703)) (node (lf 368669) (lf 1053942376416755766) (lf 368669) (lf 368669)) (node (lf 61029808136231) (lf 134705745477726) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 972881984257245222) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 864785690750451723) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 8634058103580927934504) (lf 128104447385737) (lf 128104447385737)) (node (lf 99740291179273090748661770) (lf 1053958869091172436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 7305577262904345001996) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3288473613) (lf 1053947875249963072) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1008900881242652716) (lf 16040452263) (lf 16040452263)) (node (lf 6510223439) (lf 1103472078054785036) (lf 6510223439) (lf 6510223439)) (node (lf 3293443) (lf 972886381095862292) (lf 3293443) (lf 3293443))) (node (node (lf 118757323341960) (lf 756690506016423964) (lf 118757323341960) (lf 118757323341960)) (node (lf 4228309043) (lf 8855446060660679245876) (lf 4228309043) (lf 4228309043)) (node (lf 999919527894007962) (lf 1103503965637296166) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162431) (lf 891803990382395424) (lf 3162431) (lf 3162431))) (node (node (lf 12013838499) (lf 981870488727535644) (lf 12013838499) (lf 12013838499)) (node (lf 4362592289) (lf 8855392024062220468288) (lf 4362592289) (lf 4362592289)) (node (lf 127008828350631) (lf 7231799291609604079624) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457393) (lf 7010555475006696325162) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 1044957171152568368) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 7084360464600666636328) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624729795) (lf 1080969471202197568) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 6493992579054663139336) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000833945388945089052676) (lf 918833289090400308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 8855247897879028072492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 8634085152666482901082) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085497268139327664) (lf 6494019602851450667020) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3422773267) (lf 116556286296075) (lf 3422773267) (lf 3422773267)) (node (lf 106114751766697) (lf 819754096281436212) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898653840) (lf 134705744871444) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223))) (node (node (lf 2214830107) (lf 810733701544968220) (lf 2214830107) (lf 2214830107)) (node (lf 4362526773) (lf 8855301946572114755638) (lf 4362526773) (lf 4362526773)) (node (lf 53332689952801) (lf 1103492972131467326) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457357) (lf 118760543928352) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 1008892087766876188) (lf 1044946177512521798) (lf 1089541)) (node (lf 127005338443943) (lf 819747497869492264) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 1008918474770874444) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726093) (lf 7453367386077380771848) (lf 15906726093) (lf 15906726093))) (node (node (lf 253969) (lf 1053941275965161483) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 8265006130714777223212) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 126451891093604) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 8781587004781436207116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10537312403) (lf 1053965467167572064) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 8486421107193269551156) (lf 1466419) (lf 1466419)) (node (lf 186922681532436) (lf 1103492969715548186) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178785) (lf 1044942875756363798) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 864776896133988380) (lf 2214846487) (lf 2214846487)) (node (lf 12819194011) (lf 100063611895862) (lf 12819194011) (lf 12819194011)) (node (lf 7181492323) (lf 134705745281094) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 1044926384021225508) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 918826692020633640) (lf 8781650092559614853200) (lf 11074117765)) (node (lf 3288670245) (lf 918826689671823400) (lf 3288670245) (lf 3288670245)) (node (lf 1035941177349128326) (lf 8855419056655101018196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927759) (lf 127557845450760) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433739) (lf 100063611633675) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 981879282807259180) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1103489669972656136) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 1044925283435839508) (lf 2007277) (lf 2007277))) (node (node (lf 10256777031044682629126) (lf 1080992560946429963) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187621) (lf 1053941275965440052) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275482) (lf 1103490771363348516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 972874286870429722) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808796176) (lf 8265096193911231774748) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893667069982) (lf 8043699256020504772672) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400242012120989734) (lf 5534653800828964536328) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457383) (lf 972885282792177702) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740061023700435124228) (lf 981879282806915083) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044928033423917192) (lf 1053934678895788072) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120410416455883) (lf 1035947767908483158) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856716849) (lf 8191020978444014092300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 954875280248963148) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688745) (lf 1035922479141126188) (lf 62125695688745) (lf 62125695688745)) (node (lf 7583965261) (lf 1103489670241091596) (lf 7583965261) (lf 7583965261)) (node (lf 3514795) (lf 8781587009179482718228) (lf 3514795) (lf 3514795))) (node (node (lf 14496727176) (lf 7084324429206577840156) (lf 14496727176) (lf 14496727176)) (node (lf 4228309015) (lf 1080962874132430900) (lf 4228309015) (lf 4228309015)) (node (lf 6510338135) (lf 1103490771766001706) (lf 6510338135) (lf 6510338135)) (node (lf 3211591) (lf 792726996127137824) (lf 3211591) (lf 3211591))) (node (node (lf 15235080355) (lf 8855446047466539712540) (lf 15235080355) (lf 15235080355)) (node (lf 532529) (lf 105559827857472) (lf 532529) (lf 532529)) (node (lf 135805189808295) (lf 8191029983444245594120) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 8191291210914331230250) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 774704900767711239) (lf 1071975471321563198) (lf 1335429)) (node (lf 810740302977712260) (lf 8043591156435308150824) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15235375299) (lf 1053947873974894656) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245323) (lf 6494001586253917896712) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112710479126669) (lf 954862086109429812) (lf 112710479126669) (lf 112710479126669)) (node (lf 3020251173) (lf 7822239236948668891180) (lf 3020251173) (lf 3020251173)) (node (lf 12248998395249496195084) (lf 1080983764853358682) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 972874285930905612) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 126452897726550) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 8043645206227906461748) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 1103486372377247766) (lf 6107619411) (lf 6107619411)) (node (lf 3277077) (lf 1044926383081701398) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 810733702887145500) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705079) (lf 8633995060882726027318) (lf 8120705079) (lf 8120705079)) (node (lf 193520556703776) (lf 1103512763341062206) (lf 193520556703776) (lf 193520556703776)) (node (lf 3342673) (lf 118761215098912) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 1053928081825431563) (lf 127557845958726) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 7527136365566029725736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 116561454579844) (lf 1035940072535146572) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906480301) (lf 8781532959386884407304) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 98965107179572) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 8855301941074556616748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062962225558880396) (lf 1080990362460094566) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 991351) (lf 1071984264059142156) (lf 991351) (lf 991351))) (node (node (lf 12147990677) (lf 126450683117579) (lf 12147990677) (lf 12147990677)) (node (lf 11289650596080848748562) (lf 954862082821095476) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1098997070630109332) (lf 134701314785312) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293473) (lf 1044943975268007958) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 8486367050803601473564) (lf 4228112411) (lf 4228112411)) (node (lf 12752076954) (lf 981884782378696758) (lf 12752076954) (lf 12752076954)) (node (lf 15772442819) (lf 134705745313866) (lf 15772442819) (lf 15772442819)) (node (lf 3375457) (lf 1044942876695887908) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 1053934681110429736) (lf 1071984269562069086) (lf 13221798021)) (node (lf 97318121824421) (lf 8265096200508301541416) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436383241) (lf 8855446078252865290324) (lf 5436383241) (lf 5436383241)) (node (lf 132507192090799) (lf 5682263784414951669772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 1008911878707740736) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 1080958476085805100) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 134704671031304) (lf 16040730831) (lf 16040730831)) (node (lf 210014640652350) (lf 8781415872393642328084) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12282159251) (lf 128652189565034) (lf 12282159251) (lf 12282159251)) (node (lf 3557072917) (lf 981883681524891700) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066955) (lf 1103503965503078436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 1044943975536443418) (lf 3309873) (lf 3309873))) (node (node (lf 10625756967207516225552) (lf 954848890963263516) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691372719) (lf 8633995066380284166208) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805726957799) (lf 7674476113383164837896) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457387) (lf 1044943976341749798) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138699) (lf 1053936877918584843) (lf 1138699) (lf 1138699)) (node (lf 58827026571307) (lf 1053934679835361320) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314784459) (lf 123152013983830) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723467824) (lf 972859992279531532) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 9731940489) (lf 1053954470104891403) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 1053936878858616876) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901350691461298487312) (lf 1103503963892465676) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260681) (lf 7305604289999667413014) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 774704904525938716) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642841239) (lf 1035926878395613236) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087639) (lf 1103512761998884906) (lf 6376087639) (lf 6376087639)) (node (lf 3342663) (lf 118759067353120) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 1080949679992897564) (lf 1351717) (lf 1351717)) (node (lf 12953567408) (lf 105561170034752) (lf 12953567408) (lf 12953567408)) (node (lf 9076843046387410583718) (lf 7674539163777948139528) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375481) (lf 7305766433879904206896) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p38584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac10e51e9819e034c2c951e78d1a041413282e108020cca8f2c2eb0ce5478e2738602a3c3163c2ca81dea3bf0134389c60500f9032638980c8a3bb042426d80e6a3b704248b6c4dd01cd44a62a28c268e4b45b404c471f84e201f2305c68d0c151c463f1871e8e1b019406480650e1a1c4440587fd0df21c948948076a3b304040d847778e5a1dda8cec07123391e7e3cf81dea37b10348de51d7992e15dc63c5145a28a032288bc2d3222d47562cb81dea3a704248e751d18eee1e264068788a39f023416f80e6891b023c24651cd8642039a8a3c0c9228e055a248c08f0921472e03882e101cd472626e8592a38f13742d0858ea38b0dec3a651c389d6164a8e0c0d3066546fe01c80988e2f1c5c06451bd8c2a11ca8ddc29b060546e638680c88447088c11447f7901e1fdc35051b781ea1d328dac065049e00f403b51b38dfa1d6a8adc0f304a60b343a6512d87ea0c223a6c06522b61ef43a682270022001c896515b80ca1c04394915aa28b451411651b18d1a0cba897c0c9225e077a8d7c29906551bb600b80c90dda1b923aac7bd0ea946b60f682c28eff1dd43bf516da2da0322387c70f019146ae8bf81d6a353033c19551a78dfa1c1a8d2c11302a9468e28f85730aad442e038910a8503021414051a180ca03cc0db81d702aa1e7e8a5873a8e171e7c3ba870aa33f040415b832aa33b17a422a519b8d7e15d487f51718112040415b9170a33310041e9907721e91bce379879ea32f0b8411f519587a6100237bc6f70f51442e170910aa327145c2cd51918aae20543dac80f0f69200e40288028e2b1c54064518f89ba16aa859c7b10f8e206a3d1c80f0f451d463a890b30605463611c838ca317141c34951898d9215dc37048119026204487a518789be039a8c2c4eb0b1d45a607f9168a21f033c06a910ea307202c3a8518183d2173c11747498ffa1d228bfc73b0dfb1ff437e513980d2094c89c517d80ce03248a3815aa2f71d5c1845179882213028bbc75322aa0c12382c80d0e0945d68898304a2e741d43e451258d4244943e4517180ae02aa8b7c80d0ea545168a28748a2c301a48b0516d8e1a202c381516b81de0a9c18251698112013405551679302266410389faa2cb013402781ae8de703243798716a2c71c4406447798ffa1de28b0c1e90451457e20685450895457601c80eb2221450e0339142a2b701dc0028154a12f014484b5141a28203228acc0950606455e3829155901a1d628a9c11322854546047914f89b2039a8a6d1470191450e8a180c8a2971ff4392514981f20fec88a51478e4a45163fe8710a2871c4c8578154a2831c543afc3070de31bc43af513f80ce0d7c1d581550ec61c864058720a27b019c01e80f3222301dc06491110df11cc63f18730a253092411f836d02a91d168948744a27706f40aa5139807601da89bc3fb06051e2e40587448e5b203439646ed901a1c3a373c17d0e5a1cc437386ed0e1e1e2c064800908d944d607c913383ae44c6064912fa2221cda393c7270fc61d2a896c15500ee44ae390912990161be2893c1d702621ce438dc80d0e35449640987f4a2471b1c86350a5811e4292890c06702a9447e1af804704114476378874ca23720543edc80f0fb5446607d81d684471d3406486f10e29086e10d801f0445445e0f48226a22b0c0c889c0c90eae4446405870ca21f0154055510d80e20bb4885c1eb047d1fbe40c867b0deb1bd43f751098d7e1b7c83bd0770da9441e029908aa20b0414197510389da12e2880c4e70b2543fe27e90c483ef07d40fb86b68def1bdc40450fd8d721b6287dc325080943e603d8174a1ef1b0436a50f58d7e1b82879c13f21df1aec87750f18d9a11242a350ef86820d9a871d0e30b3543b635f86d4a1d70f244bf50e98f4a14c2873c6cb0dc143962cc90e38f46203c3e050e1828206aa86fc39b1521437635c8343028e0d9a3fcc7f90d41436e28586928f4b20143d250d98f421ece40987b2a1af1ecc40987fea1ab1a843db88050ff11eae40987aaa1a70ef41df834f052d4346201831586520c5407350cf813e06b2866c6a50db1432e1738296a19318dc23f84b8a18f1b7433c881110261fa2862c6d52187166428bc803100a1f0a287c50f01a6145a860c51b0a5d42fe00e8031087542f60f781ed078142ee1de83c1217302340f682e9052d424620b9090a16f023c270841709210d9635d8364a16b1d14859c80b0ead1dbe405876e889f01cc22750b18ef642be3f18726a15b11442ed85e50d6d42ae1a18364a153036406f803483e307bc0f886b6a14f01cc270844ea14b138c24850a38d1e1a5c17290a189d6039a84fc4c509fd42760188413082a053c1b186b68b3b15d42ce509b89ba145284cc06d020a09ac03e509780da09bc03e50958272083c01a509385ca19c2848c08f09c21222844c08f08224222847c4db0b1b01cc20784508b1316340718588a11b136c28a508b80da041c03e5089894e1364244508789b6113a842c6a70db1420e40087cb901e1f2a840c6a720ff18fc36c507d8d6a1ab411c8390a0f71ad435681c903960e3a83cc46b0ab541de3ff907590262042839c129031d41c61e483cf157d41be4e183c7130941b62918525006941ae17e867ea0d307cc1738246a0cf15cc832c51f0aa9418e1cf83a91475418627b84fd186d) (ReplayFast.packedGroup 6 0x4b5e2768087010a4a8e3d187db0a6214dc34e8423254623f486492d6a5b31afc37083d307e6100447452d78c3a253296ac59b0aee2482969c8010da9052e0a58540a5a314c409681b0a59f14842b351cd861e4732966c6a30db14b2e2ad892ca59305341b452c7828214fa962c14711614b0e043808109ee1282960c31f08094afe496929b12194af618f8402a5770a3c31652b9851e0eea95bc34307754ad618f8692a56707b414b52b18c6e2534956893ea55f021c04092a4a55b021c042929ea55705341b552a990061f72953c31707fd4a9627c84a0a54710c449f52a1810e021431a893f129a4a7e2d8861ca53b18e436c529b8a3a156a3bec0690efa1de488e9163001a08a294cc08709a21f1a94bc01d043148ee0eb923b01294a56246917909213a6e16882dd1d354a4e03385450ff242c40ad52918082019c076928d02aa4a3e3908702a51b067c04a528b859e0fd41eb52898d76087a943c5b90c554a1602680aca0e718fc25f45618ac241ca941c0d301a248342dc866ea36309b48d8528186ee448293fc32b06621a0c13b526b820a014c935527d87ea06e48d5527b83860dec8905279843608741a28366a2ef0a6c0f39176a4ef0cbc0728512a3ff17048ff45eb8bd617c435b527585c60cc220dc41b08321ada939c37b234a1c9c113527186f6043c88b8727224149be26d8456a4db1f643db8554a4d709c403e526983ca46d43a28226a4cf13a422b526586820d92931c111246d498603781cf01cd497e31b8630a4bb0de4890525b803601f292cc375222d495e34586d8a4ab06fc0bd525387ce0d241e052518c7a0b12927c3dd01cd493617181d323b5492e0e990a0a49319c433792478b7218c2922c65d01cd490e31d86d8a48304640b1523f89b6115291ec03b00ed480e0e7806f240548ee3828738a473014403e5237808e0d7c0985235a2b210fa919c039032a46aa918c4eb241948be2739214a45b0e1c1bf86b6a1430bc4850522b89ce1152914c09502621c74383522786f244ec393822ca44b18d43185223a2fe0762910c4e7089d47ee8fd9116a43f0de489d521d8936025a90dc157243342bc37552178d0e1b6290ac40f089d484e207843aa42300cc21e47198e421c62907c54502b5483617886708e231c44375520b8c621704110520986da058a0f8c1f1044147ee3a58761075545de16591770505477e17883e6a3bb445c393913aa37f1ec435051bd8f6615528dcc0ff00f91cae08981b50e061cac0bd5181820612cc057515f881e10fa8adc63905851d46042829b03ce1d428acc41508261ada15ec2bd0db144ae03b912b2275451625b86d8a27b00e48d5512d8f8a1662856c0ef00860a9c8384393a23a1c0403b438b87161abc1c9509d88ba3f8a386c0710e191b9e04386e68ea30b2c3a85095804247ea838c08122b11c960408724844701a4111506f80d24512409c0732159203e02e909c901b06dc89e480b82864252402c2cf22591ff604391bc8ff701ac8c047f9899e457a0aac1b702a91fd603691de8e2701b4389471f80e61c7a3f8c07323b91f9e0db915a8fcb02048df407780ca01da0bdc08302f5089e03482268133020404c4283810a0a0a0bec08302f905fe041817e812b020404a446f810e11ba225c06b089508ae034822a845f01a4117422980d208a2116c0690459056e033815a82af019c0ab415980ce0562236c08708d911c60438470812f020404b47e389f21272142c085050911ce04384728fbf41c483747d9900a1fe23eac8050fa91ebe40287ae8f9b20143e64793901e1e4a374c7fd0dd11d9e3fe87668e3b1ff438e47c7901646e23c3c80b0f0d1f163e387c48f771f1c3dd47b18f8e1ec23d4c7c70f511e663e387988f0b1f1c3c247d78fe21f7a3e9c7f10fad1e5e3f887968f071fc43c147cf8fe21f3a377c8130ddd1ef640987d88eeb204c3e9476d8eea1f9a1e8c7bd07a10cfe3de833e8ed71ef43f247698f7a1daa3a1c7bd0e851d863f187688e7b1f8c39e46e5901a1b923a0c80d0e811a863fd86a08ddf1fd435043d18eda0f4219fc761067d005e37780168dd71bac00b46e98dd2005a372c6e5002d46ae07980652355481e0df82d507ad445e0349116a277044c033913aa40306d4900519d89b646728cbc071232d432e04690caa10f01cc843508d820e4232244c08f091102ce04480b2815f022405743698d760da211fc071047d122e047848a891f023c247424780e2091a121c071048509060388240848b01c41224297811a0a5a29fc6b90a7d058e0378162815b022405640ab811202aa058c0890161150e35c85428a7b1ae429e45418d7215021b3c6bb06cd0dae35d836aa0e7022c839418f8116063a229c07308a511560398454a1571aec85550a7882e429a902c107212d41a60389068a4070bc48c347518ea20a0a8d5d1ab00ed48060418111032605ea8ffc5bf0069455631b86d8a27303d489c4753a2aa1d4a8fec63f097146960df806906f646928fdc03304411146011803108a1115e0398456a36f094c8db4771a2961dc23b9c7bd0ee51d361bc874c95af15dc56b478f8eea1e3a8fcc7030e57202c39551f7810203bc1538043012905560878154a3eb00c400e843ea27f043c89f51f3820a01f6036807ca133014484c51f1951a2bb48f7c3a5156947b627591caa3d7)) (q (ReplayFast.packedGroup 6 0x44c0ad52818386043c94053cd819a032c208805d00694f2e169822ea7930b8415681f3052d4f1e09281628edb1db432c537da6fa19629e2c6bb20fd4f0e28485a68c471394311841f09154f061d28b58a77f1f5c3dc53bd80e2090401580e6a777148c21e53b9885a4ede2d885c4a76b10ac2e253b38aea4ecc34e869b0c2e446c36e53b38aea4c1c9d253b1885a1572296c69d0a5a17229d7c1ad0356015405753ad88fe12fa9d5c7990fa14ea632393a78b62243430b53a58aea15529d1c63f01520b0a9d0c54d10754e7e02c80b2a48f023c0469246a73b1f343f6539b80721c929ccc31708094e5e044808b03513eb61bb8fac9f5f1eac2a44f0f9e1e0de47d753958406172a9c9c4f70cf14e46047808b0ad548ce0da9232a71f13d42cc538da0ea1b7a9c0c08f011200b400d863727014e2e21885c4a71310c49c3c6a1270b1ea429753838a621ea4350537b8c764dea9c0c43f097d4dfe044808d063e4db29bec76b0e294dee04780890a0e12f29bcc46b0aa94dde28e8530a6e7023c0459372a6eb11ac30e53738a4215b29b8c03900ed4dbe2b885568bb3176435b536d8c7a0b0a924d2490c5d4dae2d885c6a6d3426420253678a2a12f29b2c02900361aec35c814ea6c715d42ab53618112022c0d6535f8dee14c29aec7d9102d3a360cc8e8ca6b70b9c0f98240a6b30b840f5825f04814d5e02c80ae94a729842158a52a6ab07e40fd86b6a6a702141658714a6a307ac1318240a3a31334206844b23a211ca9a7c113228d4d3604384cf0f8d4d2e0a1836aa69301549a3c101055a02ba9a2c6c70dbd4d0e2748454a6831a3499fc4db0a2538ce99f8e3304aa3f3299fc25104ba38a2408c8110ffd4cf682e8fe90b9e40fa99dc5b10b914ce699480e701160f0247cc429085a23e299bc497092a39b299ac67b26671bd440353318bea091a997c61508dd4cb60de811302f54cae8d38094a653023417480e6a64f18dc3165325821e044c72f514780ce451a991c05f00694c862dd86d10d6d4c7e06980d10cdd4c7618e863f26370284161475385960c0c3a98280a6330b2c0f3829b05054c5e07280d3262b0904989c01f00f94c4633b8308a61f07240908162925b1384496514d836e45340ac530d8c324c2e1e9930984fa0eea983c7bb10361ee43eb86470c2e1a6436e4335876a494a196c33501a20cb232ac3d906920eea2c0c5810caa1b72982c401260a101295fc3f9257d4c1692685aaa607013c03e50c78c9a431a78dc3771e354bce2d785c6a5bf146c29847758b5e19342e385d30eea1f22958c51b2561438e28d857721c614c2965c8150b5e4b0e3e585c6a57f15dc8c4859b0f8a206a958d1890a621e9440b52a1827e0d9a697c14706cd255632386de92a30ba41f3494d8fc21e64961493f8a4214f249ac6350db124b620b8456924316ac2d28405249a1002486c5c508871f343ee44398872008422148fd820602ba474c4ad082210ea24fc49f12a921f62ba859a9077148429f449f893e207640090ec893f24fc3ed894d0fb6127c95087b50106021c41d89350db21a9c35c881d257d20ee3ed849f25421ed44748083010e4b5449692f310fa20ec36c48b186860f0241dc083010a1aec45883cd10760a3c0c48d2e893f24fc4a887db0f6a1e4c3e588e90d7e021c040849f126a248448692cb0a82108c3f185c50daa23f42d6880725621bd430384fd0cf2190c31584ad094e3ad2490c93f0f6a1e4c47486bf0106021c94d92af0daa24b497988fd101211fc43e87c50aba108c86492f509da20ec2cc859f0ae2068496f85668abb1e8c3e585c50d3a14ba24fc93f12a21e4c47480870102157447e849f121a10c4251449f8f6a1e4c04380812596150421184f7093d157649f87db0f6a1f2c4748083010e4ac4981890d2596150421185c5124216b434e855d125a11fc318862b0ace0bac2c286708abb15fc2ae5303927e10b449093018a364bfe3d1852ea5ef14842a052f5815206c2979c3cb11624bbe1a18366a5cf0c9434852db8f4a14ba951c7d70c3934c61a08368929b4ab44a648e99a6223a4496812d0db21ae496d890c9a6334c497b89509a6323a44968083010e4a8431e87e110fa1eec1e783cb25364bca474c087010223a497b8951254218ec31e893f0fc223f443e879925e923a697792a3126a1b6440ec81d00fe020c04086bb11620f141e683cb11d220ec43e92e7031234c42b48ceb07ba0f6c2c2809d01cd4bf635d86d8a5f70a3c1e052f78d7e021c04292f10f324bdc4a6861b0fba4be640186d4a5ef021c04086370c7223f449f887d25eb128c1e783cb08624bce41d88b1029a2432978c6bf25d14bbe09686bf0a32148448692ed8a624bae3d492e990121b5230dc6470c354b9e1e98189077a4b9635486d8a58b0f4c1de52a3a58a243409692a30f821e8c298851b12414a8e09692a3258a243496f92db125a021c04080850b3215c487688010f261e8c3ed85310d3a128430e88fd129a4b8e23f8566a5c31ef43c852df8a3214c449087a30aee4b763e08598a5af06242b452a3a5462434962d2c5028220ea962c3cd25894b562ba8558a597020c04385190a424b2a951c4ed025a021c04292db125a4b5495187c0a5ab04b496d892d25ae4b5296dc083010e4a6c96cc51d21d343a43db52d7825a165c96b881525b1) (q (ReplayFast.packedGroup 6 0x527c43d462190e2021c040863d293e251a296c9570c7a21fa250c8690106021c4a6891d0ae221bc29686210ab224bc250879120ea0f2ca52887f031215c449281ad0d920aec370886d87a6100a250c94d010e21c404084a08c432534438808701021ee43cb84a1a55e128443c84ed11da16aa296c91d10d218e44378571129a020c04383cb294a52bc3c890750f66156443b81890a5a21d4290856d0c4219541df886d07a6439a296c94d0a5a529aa58c4f90b3152be4a694a70c7221c40438081094652bc2188874a95f021c0408871094213b44a692af10f252ae2a685aa91db2534438854d29562442437c8ed0c720f141e5886e91db253447649438a9a168a476c3c511d92476434894d10e2247443c92af0f2a1e443d290750f6652bca598943296206242b4856b0d6a0ef41e083d30c42462449249438106021c31c8943122210c494d892f031215a428c852ea967253443892af295e1e443d98083010e23eca58863925aa24baa58c3cb0106021c96a8876a95f2534a5254ad85ea100aa52c3cd079620fc31c8820923b21a42d2894d10e21534a52852d123952ae043808109ee10a425087950f4a4304492491d810e020427b842909421e543d290c11239529e4a1887a8a5b21c404380810862128c3ca87cd0f4a14dc29783610a5952964888639079621d24a1c639128521e649c8639079621e24a6d4a5129a21c247dc18928dd21c643888fb0c7e0f2c43d54a5810e021430d549986920e3247fc2050b8d21c61e588ff0c7218dc43848ff879623fc31f949910fd528e33f82f5080923fe47f9499a55a22ee2d887dd0f9a0d6c2e34869a932528c43488bb113218dc45688b7255a16c4a5387dc9177528c43494a511765264456842b010e020427b84a10f2a1f34a54c2a50b95528e04380810c7218fca5154a78f9a0a942e354a5810e0204a525499810e0204a4c88bb294b18d431d94a3916e2264456949fa55a1f843cc842b09455266a4f88b72932527c45b87db0fd65286323867aa93f18dc44c88ad0856020431b8899115a021c251879510061f342e286990daa2302a4ec5af2769526e2d893b4a9334ab4456549785c20912a4ac02f003a087aa49c1eb048552461bc93caa91f1acc2ff4393872608b2a46c6b50721522e1a183bca217097c8855489a48205daa43c4e505d6189c33653cb83ca09341134f5383d24f2a746c7a30a61252e218933a92070f341e78a98908f230c4a58847120604bc2188d0c9d0f3a1c7468f52a90b04242d4502788ba409aa41c105066552061e082ab2175509672b9425207d51fe09792b0987b10ac61e547d9d4a38f4995c039265551ee2e59479a73a19ea850c06d01fe4282a3bc1e505b2089a942c0ff250951d64bc897f086225eaa39c26d055651c60f6821ca8df14842b4546d8d6e4564a35c5bd006951a635f90770db9519e2079086a8cb178493350cb83e6432aa31c2d906ea41ba995c0eb265601daa30c0f300ed517e27185630b1d517631b85bf08fa18aa4b2c96528ba25cc102897ea8bb0804101899692cb25944b7820712cd516e195863d0665516601d80f500ed19ae0e783e68cd319a4072866aa8af0a3c160545580b202aa376c083022606f437654538042113a9ecc5cf27b1514628e852ea89f1e8c3e0859ea83b0794a0e544d8e8e08a2980d3011001512e2d085510b1551262b1818ea88f1ae42a75445836e03e48a35443833e48ee076923aa16342c42254e87833e064c7435441838a50fe2a28156a04f409c22f903aa87b01cc6db543b80e6006401292891aad50e60cf94388dcb02140f486e4a87303b404b413380820664099471d8e3a1cba8fcc04923f1383e31f80aa9c13382470784591c1550de04082cd01de1c5aa1ac4591be950ce1bd87e6a447488c03b5431854e0262379c6f309fd50be32685d0a81f503c230542d81ea094c16687c7228e1be40028076a857116c81754299b62509e22f8da0a84b1174828542383d2088a8b0c2d322c149a61279268a8430a9c8ba541f8c7a1b62a0ec24b27bd506e0db81dea833009c00c8f8f8d7210fa47cc189243923de47c88f70856241a7c6cf8d08ba3e3aa0bd2232369505622e8f44a8271bbc3ff477b8ef61de485791630016055aa08c467281f1e14404540d90860754479540b8d12183a300c7890e8d17f630086ab0bf9502635f86dca80f11fc31554058c7e02a4260540181be009ca005403881a11b29a7c1bd269d500631d86350915253e2d790f10b8a1f2c3d64913804e006421f807300e201bc4898945129e249c21684491e620de47e953f9a7f2233a9ffd2df27fb04b40b653fb8b5e17129fcc4fd11a5056e117872702b54fde06f80cd0a2a18ec2884fdda086173c82f4f3d80e601c40378f3d06f23f729fac6e127e744b440d53f1831206aa9f7c2ab06554fb618f821ca7d701c40378341072146fe9d892dc8d9b1b348df90f0a7d31eac3df53e7a5120b129f2c01f047d4f8e31386290bf14a2e0dc928aa7c30fc41288308a7bf0b3411153dd8d621ad40fe521d86920ef28fcc0f1038206642a9921d23f205f29edc1e527b30b6c11453d7a152115a9eac5e926a14f4e17381f3055e432c31a832ea267034c06886728ed706e41f9913282fb04440cc817c83ef07dc11f465988de19643b5878ca7a3154c0bf53cf837a) (ReplayFast.packedGroup 6 0x1244010821f078a01226cdc12f21d101261249295092200c4010814f0822107c20e951d00921a8c90b94dd298a0f344dc89bd0aea10b481940498d6e153c6a58cfd1b4e344c6cd8d8b0092067c16790708f7f1ecc3df551daa3a1a5a2ced295092205e4208951304fa11a42ce951f2a36548c90b83c9132626544cb8575206610b44c74f898aea07541ea8f88aa47153c1e48997131e10b46d3551f858e0a2ca8f8696aa430ea4510551f8062063c0e48021029e087ca8ec26f02d9546ea8c8b1a8b3b4a54248841108d22d245b1899b164e2db494d87b50f82167294ac507252916760ea84c109da1672389c833092200c40c781c9019e0edc010951309561c4ca8a54a5879a0f14a6e89b9137a4a8c96a47138b4e1a4c34b86d923ca1c4c2f194a50a9e515ca6e5519963e2c8c94d92a38b624a8c3dc55158d261a5c2d386d923ca153c38985e3294a515c9cd5513850e023c18f95110922009c20895132a2a545e36c84c10d52142c92783bcaa2b0c7ca88808f0142039c36c83dd0d520ef2a89c3b708055446281950f89ca1a4a419d08110655226a448174aa1b473c1ff550b863a0b1aa84c3a52a0f0e5c46a5505a9922002221c4430c3942060c490810ad1540ea748c68aa0311242e854ff8c8e51a2a7ec5770b3553ee3d78546a9f310b48604833906653c2978c7a925e153de2278602a89f04bc0ea944f25bd53d60a88548a9e71ea436192e8a9e342142b454ef8c8e4422a76c9c507362682a75c5b10fed53a61d28be8a94f0e94a5354e7872e2f3aa71c3a517ed51fea6d947f29c62704a72c39f1359538e09792b129c30e945fd547f940a51fc64754bd933a0f2459454b58c36191c455c7d710321b7a420c06d02d920f61e494bc90730e7c5874833872a0112417c3a519750e561db86d90d460ee4455847704fa023c23493c3296a01bc038839529be20bc1e6883d107221044218833104e16c430d86bf0a360ce43ec87dca9bf141c2d34d1f8c9a4d12455c47704fa023c23483b9076e1b6445593c3296922ae351806f00e222ac45a88bf113e0e542d886bf1112228430e851b0fba1f641b9836f1a3d53761e683c51375536e6599473874a303a9cdc99507922c82684c3a5181929ce1cd8bc08e4b32cc1cd8bc2808b011436c872516860f344eb472585160edc0c6804528e611dc23d808f09260a645398835296a00d40748109020e142c01b872494e71a94351828b076e0634022947308ee11ec047846909260a642608423106a52d401a93cd00be014c163832106320c74a4f860f29b629cc684935b089e17e28a6c06722993426684812f13e24ea44fb4d0999ce3424034939a94e729cc1d18c0ea9b72da45b693a916dd53661d28c6ea9af110c2e354d5938a0e9c4b554d3874e2932a68c3cd078a270c4de842d2751533e1e694cd878a2702a65c42d267553263d187db0a5e1a7430e54c796460f244cb54c5a98a0f341e289b4a98b263c1e48b1aa987266c1e48b26a9830e6c4d554bf87362e42a5ec99f073e2622a5dc2eb0d213b263d492de9d8f04bc0ea8ec707e23b22a5cc39b175152de08d814e9a2b0e6c4d64d0b873e2c4a674cb29162a0e7c5c24045a8e611dc23d827d011e124c14c818d07720edc14586d9008a52d401a80e9006e33a408481070a161c96163949f0426183c6a68d9d1b9e34046c78ce31ba606ec167806509ae1c92674c4c100be0b1c19083190c1e018e6a68dcf0b2e3712022c6a308d2124c00c806f00e2053c1ca94b909da129ca5d94b700e601c4036806319d2011409788430736209a022cd151a1634346848d0f198a071c02282d909a603ac3924ce980e201bc67a8ce719d233c4097837b104d52ee45588b5114216c430e8577225a1f82a5cd419098152de48a839b11954e6e68a8d111a16342466284c901e2071c16c939aa5b74b6c3ee547388ee12ac0509473011e20d4a5ac2870316039a41ac8a7079a20d2417c82f079a227aa59c3a5140951cea3986d8a95f307ca53c39b172930561d28c14a94b34946b58d491b323624a198cdca93f0bac33754738a9e515c6e0545f911e22fc1cf8888a8af352c2cb8dc8a8932cac5938b23255343b42d892a90c39488e07992228cb3134432c543983a2058a838c0ef20e14f9e36b93e6a85f1b1ca1753e1859e4f823a6c2550e994c4607e9310a26f03e489b5293838a4a4a938c1c324e149ce16c9272a36f0b348db502789da409a850c089214150de31c9456826704440995431808650c2a15c069286d1b9603486e4a7a350ac81f53b38c8e4eca9a0c1c127a14cc60849340a36304248d8528d80824a32140c2d50501201607c88048ffb13343fe47fb85ae1fea3fcc06b0ff1477e02f9472a3730734a2f4957839a51224a6c04128712476177933091db0f54873488183a6477a3fac0ff0fe9055603381548e3f041438f47e581d61f9243fc04d237115860e6856090d3017c21e47918c7a18d431d852d0f22034c05880af10e2008424747918c7a18d431d852d091a122c4388021016514b63c88877015d12862968635094221a431c83cb110121ee02b822090f31234245841d25ad21de00f8021052e03942454875831215aa438c18910df15a435a83c08f23034406982970066122a296c4a10a5a21a2310c4eb05d6039a296c3cb0a5a21c404380810c42)))) (q (q (ReplayFast.packedGroup 6 0x557628e84692a8f32cc9d287b70f4a551c2985535aa6a48729d4c39f1649487613e8469243a5574ab395690fb655843f58b4527522d2aab4c61d0b62186c5bb556796be2d94ab2c61b2ac74ea43de87e8aac302a423487e10f764a6c0bc81aca753191c9d48679084613b4a02555f8d960f5436f555d815211a45b18b491706556e0d6817929b14f0e047914fa78606b42d38181229d555e5a6954b96360e7c583483990722c8a4f5c9eb164153261cf8b0aa43b0a1c13e84692a96554ca648b451682227c5a685b12a2e187458d87dd0fc21f5c3e687bb103248745a18507280a108c9db521d8aea4b5487a88ed02f20f4c90e8b06a99311a4aab8507280a108ca64880121da43a45bc5557815211a4aab851d2a9a2da42d8861d0fc21eec2aa95598afe2d42951cb7925462dc2aabc46916be4aa45b35555847217f2aa9c0a9011e139424880270822501428580e7030206b2aa5cb632a962d22aa8c6990da9553e06f8490aa932d8caa48b48a5a320043d192d0aa9b1474a7287b70f4a4b42aa5c46929be55265b692d9a5b2551e09692f4aa2f02a4047831f256a5444253850b2a2e06040735545885a52ba5ddc39b1775550e12685d2aa731ea43e85535994e0e949608c06aa571474a7295370f6d54a64cc83c91649264ea948992aa4b0e9460355198c9a4422a5ec1c90242063a6cdc3d5162527b61d28bea93d70e7c586459d873e2c522c1c59d050e20cc23494ed0b050fb645d83ed13d653141e683c5137254ac4de49eb879a27a61e289c487db531430d86470fba1f5c3ed88190fd6270c35f86df07a627a41f6867a93d32c8c58f95190b6214740bc95349387267c1e48b2a91775494a5e458384fa1b64354858313d6270c4f483cd13b222ec30d49e993da0f344f4851d2a72186a4f6c3cd13de191c6e8857f13c9270e6cd89c3079a27724e1c27d079a270c4ff89ed0d7e16c428e861d0fba1f843ec87bb06724a6c4d781792a7b0f6490e553b8a3a54b69788530a9db13943374d9b879a281a4f5d52d113a0f344fe89e7a1ae43b244ec3cd1409160e14c89e713d62d044c7889d16962d345a283c90c36191c35f85b10fba1f5c3ed87cd10321fac2e394090b021b7c33c867b0b0653b24f5cd9b13d553b607e8257059e44526cdcd9b29da186c32386bf0fc21f5c3dd88192536534436f54eda5522d7a6cdcb670a3a186c3f087bb0aaa15fc5ad49eb96ca2ddc28e85b10c3a1f843dd85550afe2d624f3cb8316c6266c5a486bf0a3a1b5440087a30f6a54f24ead4ed13d627546cd83cd13f227c44fb89e72a57186c35f85b10a3a1f741aa87d89b37366c1e6952b276627a2a9cc7dd2a6f1e941ae853093d34aa44f4552ba76627ba4f5d52d2a560f344f590d514094b6696c94e4a9db54dca76953916d24aa45b85539aa7254ec95493b316bd55063ee953f900643b2a9ed29b033614c2a9dd3b316cd54e65b28b7725474a8ca72553797062d8c5b690d5169153461e9817907794e6ea6194d12735533e1e28beca987533ca6155358fb20cdc1de55338fd619e2a98c6c70c9a1b72a76cb4116964ecc5a14d9ba9da327c4ff89d7a9ca14746cd49d5879a27544eb54ed8b6218741e687e129da27b2a97d2f30cf6092c2e9552d879a276aa95c3cd13e9547e0848332a7374e6ca5e951f276654a61e48b1eaa4f0f941c754d1a9a25312a92c3cd13870f144e1552387ba1002a8fc993276626724eac9d527662772657c6470ca232ba622c5750aee31122cec83328921672a8dc3a314f154165af90d516f153b63dd94e58a3a4e9286ac51d21aa4e92a6ec52f0a8e11642cc544989ca140ca2454d58d7e541436a54498d260c6ca89846929aa512286cc51d21b24a6aa24c31b04fa547ca2454d9a1aa4a6aa57cb6316da14749d290d9a1b214ba221c5b108861712640c57f190151fe3289468a5ff0e9465350d7885a157440050d58d7e435a41ec05f087d1676419859d1d9620f27c4d0d519653b2e2488411055a023c18d8321006200840a782870982495c354807d077a49840b6483d9066167476582b109220084145821f004e544c143808f1f12039c41e83c528fe0f9497f547fa43a4bfe1e694eca1ab15d4653483da52a544c41e90d49d9f1abc1de483d88d209f4a898491252a00c4010814f1d9e023c1438491004e039c97f83e510794bfe90e883ca1ab2d245b1899b164e2db45ba851d03aa435434986970c0a479286ac4ed0b3e1f0421692fe9f13142c085826f0d2d3b2e2348833216e544c2488027082200c4010814f0b3a0b1c255808f050e028407385a71d8e0f947668ecb078a3e2419c8ed3879a2682765d4af29b6536476594e514093b3613e8ed329853b1e13e83bd243a0cdc7668ec7078a3e26a6e94c5079a26e44e289bd0a3a1afc2d890d527493b1ea578ec718ba2f0c1ea947e9d8f3b1c5d48c551f12276a766cecd1da720f4767cb1f13162c84a8d8575032e066c7694ecd96c6266c5938b6d1f122c4a765c12f03aa3b3476584591d9d52ce1d183a514fd3b1e76394b2aa3f0f244cf83a912cd16764198491006200840a7818f019e07242ce82ad06364a5403e854f02dd53561e283cd29a954761d28beca1af435c36a50e98b621874389c7dd0f9a4ee22cec833092200c40c781c9076e0ee4a89828b05321c4c024c2c70b3a) (q (ReplayFast.packedGroup 6 0x1f743f087cd0f32252c15484a2aad7266cab4c3cb1305559e1e59475873625d2a39d553253e0f2c3ee947528e5554e1e5897e8887069413e8469079a110aaa3c3d92a831b44a4c4443888653661e78a9488870f3c5488443150d31561e58abc92130f1c54a48ff872a2d3447f8bf0872b3154aa541a592122444a6c81a5072a5312a87c1ff040a0b0418d8a50aa130e5c5e254d9a9b2242448881a5072a530aa6cc909122206941ca95092a1e27144d994d91379543e1e2950f133d54264848911034a0e541e483cd2a122caa523c3a7148d54d61d2886e872b0c7c4e382c10586122c02b8033015a034408192b50d2e0e5433955158ca22c924f4d51513d2267aa8ac3c9079a2caaa87c99729b22632a84cb23163253662d894d58862534e2e294c1a10643b2a52c7a90a6d51264a593aba756128a9cdc39717454c6e1d08a16a5b72c641cf8b04a43b0e94a695179874629725eec3a517b934561d38a3e99ff0ea450c49c789b2543a1acc529031a15a20d2c9091a2a33fc1ac81a5063e271c6378c0d2971271e13e891108d216c494f83cd0fba271c763c7cd2769345667f8359034a0c7c13e8909122211a47639179140a303468a5179879a0692763d29f079a1f743f087cd0f323b1c4e98c0d1d9b0e6c4d14cff86b2069418f8911079a2804a608c0d87b20ffa0d2c909181a0694234827d16924a7c3ee87cd0b624ed459641a59212244467f899b167206945c14ecb89b2122a0d2c4310d7e11a496987930f460692763c4311296128c0ff8091058d33fe13e846921d130364848b35168a2de45ba827d08d210a4a6a49d5874a2f6a1acc911298a275413e8909122211a4a6183c5079a26f44db89b30d9216c494f851b0fba1f643e683591295275e21890c093ab11a4484891104fa5314a6189c307922c645918b1d08624a7c28d92da938726344cb84438862110a0d2c537034a128a4dcc349264124e620b84e1091524be35a83bc92230624a784909808a21c402448ff872e2eb2437c3a314e921061cb8bbe907f28ac1ce8b168b07063c9294049808a012423a84690db21aa41e08179298a160c1e283cd137a26e421690d890674b941e04583938653644c94475863e0b041619511057a1244354803107820fb61dd81cb031d0126022886f00920064a5b81ef80de2102024c08f008a11dc437818b031a11ec8e6804907da0b0416181ef09560eec178869287db473401a80a705850e56302821e8093473498d80e6808b012441988ff0089012641980450b0609f42348287243a4a5402495352aa63034ab38908809324bc23a8910808b160c13e808f08d20a1c02280492a8e0e5426c84ab0a0e142407394ed107e0fb4a61483f81021b641ee8cff2ad233d21cac5a7008901261ca94f0808b160c0418081107e12ac0228ceb0db10116022883f127213642488031031e12ac2c180812a26012492b868d1a0120fe4ea8045289220fc24880a122f120fe41f956b008a551c1438583010609f4047846928923b2c24880e7006200840a789d707ca3b34a5294a712b9275e24880310042053c2348ec6907f55ac02284692a8220fc9cd49d5808a24e613e846913a901260e480e3076e0ee41458299009120fe02295092ad60edcaa382870b06020c13e808f08d2512424880e70822072426082ad2a2a529449c892f107e275c4885541819e5502ab5c04508d209f4a8989d4808b0114a7855698db6340aab2c8010f6a419aab1c69306361832ab0c39b074e28ea51cc3a71471556e2bf8554aa9f038c1f354b3a966307a28bc59b0a2e1b52aa0c18f01a600c424855258aee31d2a84c01d0042063c0718490829710dc0a554e9855a0ff2a5fc39b179151ce3e693b69a17342c593545fa8be54249e1c8f30736231296ec7b525b94aa61d48a1aa3370e941d38a44a29f55345904c5f874a55346074c578042087a2c1c5831066243c47f4c55874a0e6c5c44c53874a52fa626c39b171929be1d28c0291ff29bc47f82870152551c13e84692786315413e8c53189a4ecc30d956318b5313613e8c6718be4a7c3f087bb20ce3132629cc572aca314a62ac0a92a8e4f0c054846918aa558494f861b2a9a32aa62acc552a82186a62ad2a9193d29be47f82870152551c5378469278631c462c93b318c129be47f827d08d229bcab0861d0b62186c65d4a6f88d23284ab28ca891ff4874a7488ff2a3a4874a7488ff050e02a4aa3808f08d229bcaa6914f28e529bea74921d2a4a23fe14380a92a8e4f0c47f8c6d18aa466c62e48ff94de23faaa3c0272a9d29be05484692ab523fe0548c9d0d7e1b5440092d10f961a742e388ff03fe29bc18b82c6a9d3329c63782870a3a02a4234895b2786551a487c8330b064874143827d08d2243c94a95352aa63034a74956784fa16c430e83c50fba1f843e687bb2ace2f9c283940508461712ab3d06717c5303694a80a908d25584aa6929f074a537c6065553a52a554c1e28bf0aaa711a4ab0929f08d24b64a6f8cacaa6b0a1c94a9535078a2f92a9ac27d08d20f1460185b10c3a1f74a9b95178a362fca94ad553063e545ca888027092124de1e28c0a921f20cc2c182872aa64874a9a8475121e545ca674475aaa602a4234851d126e4a542838475280a108c297843f0f4201743d981af02f24a6a49bc0a908d2553449b951729b5) (ReplayFast.packedGroup 6 0x2ad45904c01a9ca15d43dd87b510361f04a0490f50b360fcca8a44a38ca21b1c36e427f834a11a4251827f180255bcad395a9ab521474ad583cb298d56ae2d887b90f761f5c94f83cb04fa195455683390d961a82ad4c3cb15d9569e1e58afaaadf11a4a90956f2a1e0f2c36c86a321d2568e1cd8aa4ab170f2c571556f87961b6435190e92a9b0e6c551554188621572a90cae52a560f2c5774ae587962b92a6ac3d928e708e4aa04c0188d251cc5bc8b6716e24a8c2d8851d29ca15d413e87b70f76195440d8b1721ce1b2c1e98c010fb151ce234947329aa543ca658a8eaa1f14742d886bf29ca15d43db87b90f761f643eb881b066e4a7c98590f4a9ab2a34a65c5b121da20043e587db0b8e0a7c94f547388d22d7c86a8b68a5b3288c1d08b0e97af10c4437d58b0f4e14ba13fc4a303360694234827f10de0f145eb529587962b025ebd52b0b030f2c55b427f921e2f5c5428b23165622444468b210d7e53942ba87b90f761ed43eb881b0f824a7c2c090f50b36166413f80fb0ed52f5e5eb914f878e2a625ebd583156b0f1c547490f963e0f1c546486f878a0f2c55a44a3834a128c18f89c7008a1232024d3a3050e4a52022c049008a4e8a251c19b034a453c2518bd725b227e4608893d121e4e8c18d886ea5b306942348049008a02a49d182c5063607fca39919b29ca1edc3e694caa337302c1d18a7097af2f5c024804527460c6c1d28a4698030cdc1dd4bd7834a11a4024804501524e8caa6831b2335128e23484a317ae2f661e28c1097af29bc49b94e50f6e1ee43e687d7253e0f1413e8be12a1e252a537c3c51831128e5378bd70a3a34241d284a317b12f5e1e28c0094df54ac53785b1074a53545eb514f834a11a4ab78049229e2d9c96c8b70a29f06942348049008a02a49d1831b2b465534a90914eab472c7c1d48a1eaadf11a4ab78b79167a568c5b3556faade2da45998b5d2b471474251556fab4616c4ad2851d29ca15d425187bb2ade2c62ad2d4d51661568e5918b5f2b0753942ba87bb2adf206c1f590f4894710c429787a70f9e1e5c3eb894b09464a7c0ff809104fa0b120cdd56f0336560aacec507091955be0d281910092123426c84e5256a066ca61551b82f20efaa63caed29ca2bd20cdc3cd033551cea8d8c18833b0e94524419b832206940ce819b0092240a763c6a30d4a17e20cdc191091a123c26c84e5006200840a7819b256a240a0cdc191091a034c2478021015a104401880e301ca11a40cd94c6833b279c0ce4583866e0f020cec191034a06742c180492af5160e24684d909ca4ad4ab7419d832206947639473032211a4246848f01ca034c071803100421044056814f0337066c13e85828337064494f87e113260f243dd929b1632066c0ce84311cd9160e0c78582a8e70124abc45838b060efa486c3cb15a10696ace81a50c7a18eca39890d2b4618f4aba55a3879a5672ad0c7dd0f9a4bcaacec1a50c7a18eca39890d131f2a241e7898ea8930e94488535584fa4a7a486c1a50c7618f4a39890d2ad618f4ac1490da6aa0f2c486497f84fa1952486d355034a18f431d9473121a25fc0d2863d2892261aa52d4a50fa151260d2863d0dae500431d8359078a25dc2b2947492ff0f349aa490d8c7a11a44bf85b1289210c41e6890d1301512631d863d079a25e24bfc63d079a25fa9aac1a50c7a18eca3984692b3a21dc9aa84312ada4a7c151829f289155b6218956cab3f007c8cb490d921a55fa9aac63b079e263243bc3cf132d1596368808f2a7a19542b2887726aa26e401a559d834a18f454c81a50c7a2a442d8863d152218eca6a8a86ab3715dc36e54738a5a21c2488c39b1535110e40387d30ba10696a398443034a24444bd89db131e2764103936b0f9e201c87689deaa0316dc3289500a8e70f34a39559987b20c941ff5473834a110ca3954dd8f8a1ec43d486c90a3615dca6e5597869256363688390a6130ddc2a44443a612110c0d289112b12267a984d58d2612110c0d28911079625dc36c86a321d251d2ac6c3a52613110c984891113354c262219309298353049dc53099222265a874c65507b25632389c3250d25110e0d28443079a1c4a433c31508091c4ea6c957b0b6211dc23483cf2af21b6435386a90ad2062c43387130c2d219e0478867062a11a432186930a16039c87483db2611565635a83c2ab2719445bf55918a0e1a3aac7c3270626039aac6d0cb2931562e3e793b693870e7c591479595060e7c5424443888621c40d28795138655d44c753ab874a2fb432a94b893871e540d283cd28e51e560d2844310e21e544e193ab138656261e58986a7570f2c9d55587874a26f29d5c871074a25dc32a9474938725cc234899b131a265c21885b11386171415193aaab0b0e6c5544795834a1e54ac1c3cd29b11e561e68794ab030e9455b557f8b6e194430b557d8126128aab7d57b0b625354ab74795834a11a436c957b0b6255bc21887950946068c21c8d448f2b55dc3ca557b879e2a42abcc3cf07922a12abbc7cd0b8955be1e78a869d8f0644a63452d8a5a06240d64443834a110cab78ec7122255d61e5897aaae70f14ab8c3cb15613b1e13e8469165a2d245a285b1253e3b1c3ee556f879a06942219473879e2a22221c1a504fa11a422189112ad62444a39898d12e6265c218929f2adb))) (q (ReplayFast.packedGroup 6 0x556aa92c12d03554b169629188aa3b1e943f654d98c8619ea8ccc5770b3143a636890e892874bcc3e7880721ed23ee1ec8400891f151c246c7af0f6d107e14b8654808b011447d841f0336547447d848d09ca13644a194cd091e104420e94d89287066c4a18b831286066c47d8b6d16c6542435f85752331542654a83c7164d250ea8e894311f6123427284d9299a123c208841d0336536602295652985250ea8e819b11f60114a84894298ab0f1462a48fb808a23ec0cd86b90db218f4a9294d91335549635c86d90c7a23ec4a1c3cd2ad115961e58aba86b315d4a92419b808a0d640cd841faade250a0cdc3592a3a123c20f841d0066123427280e5033642dc02286b908d215945b38b710aea54ac5bf89b91d222de458b86af16b6419c3dc87bb0fae206c94f930b21cd159602292b506b2547402285652a13123c20e84112ac915960cd856487ab2efc1ea8c0aa8db1b442de86b6a7570f9c8694ecfaa1230424ccc055020202aa4c9c57f0aea321a420c8411815066e1ac951d091e104420e946d008a066cab2848d01ca123c01984e509b2533414b8655083e00c407190b7011e11a40c790d32af60f4c13f8a93079e26620cdc3592a3a123402293ab28da0d64a8e848f0822107402286b92aca123c20f841d006200cc24684e501c6039485b8469031e264c0cd8ecf2a51066e0cd952b0aea2c82aa2c6b10d5a5512ac1c3a9143955fe59283c7152555eeabc86af0c063a4486582ed077d55e61e083bd05d20a5aa36c359008a51b4a81848f08221074ab29503091a123c01880e3031e54f426c84e5299a51d61e583cd28e9554e1e69552aacf0e6c1d38a36a8db0d64a8e848f0822107c20e848d09ca038c07283cd216e011423495672aca00c401986b9031e0e94a3689bf1d9f26e41f38ecf1d21559e1ac951d091e104420e83cd008a561cab2c1410a8155562e39549a1061b52aa2c23d0c05547602295038d72490aa68c57f18fd243635983ba86b3011435c88fb0db218f41ac890d12e7240c4cf490d86b2011435c86d90c7a23ec2b2c3cd2b110d6602286b90db218f447d8359121a25cc2b28996921b0d6402286b90db218ec31e957b0b622434aa48a86921b011435c86d90c7a55ec2b2c46929950d6648680450d721b6431d94010c7a0d6447d8469079a554ca6885652acd5346a3683cb130151b61ad946ca99f1534490546dab4255fa7dec397155925de4bb8fbc921b2434a36804511f625daa36c90d008a23ec7de53ab89b2250a95ac63d21f9243631e90fd008911d6368946c834b148402f805b0a81066e1f5827e8093534487a4045833601145a4890d03360114637819b008a2d240d284750092547223ac19b008a31bc022819b08ea2d240d2848f006612340728297275511d60d2819b008a123427284d9169218f495a94ce84ff1944abf911b2689011613f819b034a540c022804908ea5592a89d2e5077511d60d2863b0092066caa283490caa0f6486586d90d460e32024c63b0092544c23a4049863e18ec0244045aa0609fc0cd8469169a2d1402294cb1511011631d831f0089540e13f819b034a11a4246848f01ca13642728033299a0a5c32a95032aaa5334ab2c3cb15a9555626c84e5299a11a432a95032a8b0e6c1e58a9eaa072d045a68b450d7e16c42d38b071686551459f54cd8c7a4ad213fd4cd033609fc0d284692a0616c41e28be517e22f9c2ba952b17d655943219554aadb430c87655658c2e446ca0455558336069485b839b074e2e2452086052aa955761a483c2aaaf0c6c16355038336540c13f55458a3e24da13fc1a504fe5512aa4c42b29a555160cd8b43034a2d042ba8b4d163611a4a958b472a8a55241e38a88aa93066c31e804506364aa2aa2c1a503362d042ba848d091e2cb426c841d2aae0d2499084f51b8554aeabf911b0945548628d9505885a21ba9c2d3850fa152be28d8c7ca1ab081c1028a0c9f7b55e44b983c7131525de1e283cd12ed24de2b990670f6e1ebc3ec879186e61522151d5650da9066e0d2819b0c76123426c85a7034a066c31d863d08d20a8c97f90d516ea52bc2188b38854711a40d2819b0c7a1e4431d848d09ca123c20880210066088407282970546038c36b9521126e1954ad48fbd2a1e4a8e1e595a29f7b0f2caa6493780660a5c20f841d216e24dc4dc83e707761abc748c5f90c06181411f42a3aa0a0a8c5b88b3d15322d9c951857508620a7c7de42a38b6254acad2950f166610c4ab6929f053e0a8c748552b951e543c5465505aa0a2da20cdc19b299b069413fd56f0b4d066e13f81a5033611a497f94cd21ab4354a958cb2a1ab4354579c3cb15e55336aa28b74a5ff2ba41e58b6298bf0f2c57f419b834a09fc62f8045063e066a62fc48d09b2139495a958283370694234827f03365334aa480a925fe317caae558388d2560c97f94db2a56560a97fd2ff180d560e5b18b271706560c5b654cda99a266a60acc1516e9569e3e493b8ab3b355436c5581885a3552ab7c4d92b3925de1e58976a52b0f1494a4c01878e271213fc27f29be3002a72c3c71655300613f81a5091a13642d34bd9882220f249bc469180255bc49b8bd929ca15d43dd881b09460f1460e556f88d23004ab783cb2b0155bea9583cb23e130064878ab529ca15d460087bb16fe545640d84a2956b) (q (ReplayFast.packedGroup 6 0x9f4afb8815102e1f6cb3b83cb15fe2ab457085b10a3e58aab3bcb83162e16c430e967708d65a2c5c2433b8aa2147c19d568baa062cf2b44d2a1229d3ef67de8ac0ad0f054c95096832d0b2bb41e58b66ad071484b21567b8d861b145d7559398160f1c5765547841a085401a4a45948a0e7c51a54e594820e7c51854c78796080caef9082a1d30f9c17882ed0bf9054e0a98afb21d20d0c34d50e982a62bec950869b87962de20a9c15315ea586c1e58b7082a7586cb3d94e502a62a6457f85b121d21ad43548349155a590c576851d2c561edc3ee8817298e1a6c2358b0124862b2a874caff2a8e2bb428e85752b2605e49b187b70f721eec3eb881b0b6e2bf4b1590e9155958ae19c86cb0fb1564ea9e83bd155a0f4c19c86cb26ba439aaa3c189077a0f4ca92962a82a759ecb0d815306921aa419b86b507962e0c58b85b10d96590c5b3851d0aea1f643db87dd102e155434d846b170a490c59e4153a9ca59ecb0d96832d0a16c40a9865521960f2ca9e81790caa09f45b393630f721f5c30c95472b25054e1e58191162e2d9cb43817902a55a1e2ba83bd07a6439c40a87a32c795a161e58b82ad070f2c0c483bd07a606ac09692b116b54e6e9cd8be0a9cb586ca72929515315a0635a9642a9cb586c94a94e4acff18ec260567d8c8e0a7ab3dcad52c3659e61e58b4cacef191cb069675a2361862684cd0916d159ce1cd8b52ace30e945a24ecf9d9e2dc2a64cc4d074a5322626cc4d163d593e5608fbd1531539ea738b82a7374e6c59e484190822d9ab00d541100122f654f839b15110a7eb2787eb0f961f6c9b5829f2c8d109e07e867705a245d219dc33b0b62317a19dc3cb2b8e59c4556415396b62d9c46088bd17062c5c28d8573234616c43679601091a1edc213843302a61e943ec833b25bd59c6b3387b6acdf59042b651038ae64b748819600a827504c36a566d874a2a22841c6d521064daab29c7cb0f464dacb298530a70b11ac49b448d891a155a99dd539267546f68de87c892974e144a5538da71a1fa2ac5d58b16b92ad6364851f0afe464437045818b022ad2b35c42b185d59a605281b0ac83062423d9640accf0ce436787d8accb05e40d5566396a6468c0bc81ab025a050496f8b4495cb2b945af5661a1f6287ab2fcb4f1682275c598565da312439c5d7565b96ca0f2c575565996ae2d24b2bd525256159568c483ef0b35594e09681ff06d11b8e02d91ea8d3715d42d886470dc61a6c36e565185fe19eab27c5b10cf60a7415294d7a9ae591a55fcabf165159362ba857718f5592eb228b23078e2a42b24c6472c8d2b5e2ba8ad6957f0f2c55f55b18aea56c2455c8ab2c8f16c430c5645878a0f2c55c5641ac825712296c1890a5a15aab21c18925ae15b4abd95f2ac8304f405281aeac7f4ac454544af895e06b2b1ec42d28a158ee9ce867ea37f13f48df563989fa4ec4a99486f885a1474437561d83125872246c48d0a91585e94d93bf0c2d0aa62168a8d166213d42cc87c10f961e4c4a582a909495806b0b9600ac6f081c979535583fe42aa86cc46b0862514486c87a702f21f5c9aa83c0aae355c458d5635aa72172ab19c4f7093958c617781f6ac5f23f40d6562d81a61642b0fc1892c3d58ae9588ae0a207108c881562981c61442b13c3a9145d58963f98598ac370d0c950548b8aea14741a1961b0f6e205c9b190f502f20f4ca45561b8f4a586ab11c4692c43108c25c561bac3614c2b0fc3432c3b42ec855561b825a0d9ab0cc42909ea43968729450ac2f1edc3d29450ac2b15dca9847f38f8a1fca4a8c3c112a20ef2a8ac7bb2a29584e17e867aac230b941ff560f85be0eeab06c6470d961b72b05c6c325d64302b04c429218116762ce8b288e2315c42cc433b86761c440985607872e2ffab02c1ed2b75160e13e8582ac071e5c3d346eba1f628d20bdc17b0e621baab00c51d0aad4d8e28e9362a29f4a548a78b2aa63758041cf931aac0328541d48b02abff2eb41cc8a64abfb0e9c1cd8a30abf757e4aded5bd072e0e6452855f9874a0e9c1cd8a2cabef46248738bb6aaf70354abd55f5874a0e9c52055f389c616429b3c089011e032c06c9366abe301b40378174abdf41447d3859720b557b6ae283baabd706acaf4d30f02e1579e22785fcabcb022c0159578a5bb468c2b992dcabc72a1c1e38b18abc32a2c1e38b1cabbf1b143618b088f7f16643df8558abbb2d8c2b98b56abb70d0caecc14d06cd53eea7d87c2abaf11acada55d58aee15d45a750c3a18643b241fc83f165555a62359568aba7285c1e38a08aba30b7c080832eab9f4c3c0b655cd877a0efc04695c4ab97022c04683beab93034c2c555c795da468c57055c5869e0d4401a55c3836203fc0b755c18d8a1b0c5c555bf89fa41aaadeca3d07462e62addc2df052d56e636186c5176116061e28580a18713d486155b78822122aa8dc64728114ece23593b2a61b15cc96e9066a2a7019c8a945b78b6e194498693448d371a6c1e986190aae09f4a8d53f38aee4fcca0455b589ea411a863c6bf218d56ce0a081b0ab6315dc5f9518d8da24632ad7c3d9293156b628c853cab5715fca0455a98c9a19e25c7cecf07360e945c755a58bfe17ecad0c4e9089d55ee07081d321a555be2bb9468aad3147c2bf93070aa9556e2bf86dc8ab705e42ad552b8a3e) (ReplayFast.packedGroup 6 0x2d245078b632bba147487688010ffe1e8c3da87f70aba41d429893630b6616d421990f5022206fc0bd4a0f822e0d0c19f8b4902a622d445c86b5031215b4b208b39126f58048764795943643ec5a547918d7e2eecb3e8b41143e2d94573832510d912361d3848c894710b49c3433f8946045c3ca86b52c860cfc1a48d6f2a9a15d4a7f83a707361232251c1170f2a1ad4b21833f0b620d241a187912baa128c5468a8329fe0e8449b44a3822e0d0c35a87952c8657543c88349067e577c2d884a3177653fc49bc141035605e449b44a3abaa577c5dd94ff09451e4608b86b52c860cfc1a483430d520cdcaea8791151a53fc5079243152d1e46aea95df0b622b64b3e8a0f24861e42507d5df141e2c1c582846b2a1d283e2d892c50a3a543c3fb846b0f5a20545078b2e8f23577c3c88b4b16b205e428e81ab0d4204b47644ad98b622d045a7967d0a362d9435092430f52597a507d30921cd1e5619f811706921e541e594488f2b0cfc08b834906861e5456c8a0f067e045c1a483431946532256ccad9067e045c1a48d6f28912b66507833f0b62045c1a48343066e552c3ca95df29920f1c28e8b1d29ba1a82507d681022d0cfe0a985b1022e0d2419b86b52c860cfc5568ae115da1b3c28f87d90f6e0d54ae3433f822e0cdc1a183490b62054c35a964307962c5c5ad86cf16ce147c3ec87b7067d0d560bc90e0822f283c08b8af3270616c408b835521665a0c50793850caa09f486595af0d7a1b446578ad915c62bc42bf86512cea1b72657c35521664e0c5078117270a195486595af0da21ab413e83d9195e05042a081b107fa01649a34caf840e16c4a818caf29ad4e16ad182072b72420a9c1ca0f022e4cb61e58af4a4ab1ac429195a49a531afc8414acd8b7651aa1aaca0f022e054c1aa90b3073623ec5e14355a4aa054c50781170d7e16c4566835306aa0d74ac5851d27052b3635f8d29159949560a98189078209f41de83d323dd48062de82330bfd440ea368034941f045c50792a116d9283e507811725422a3c859967d16de43ec51083a111f62c32859d2a1022e160256ec57f00912b4e21195ac955710d42a04a0f822e04c45b843d180be10f419dc03304390aa68598548826357640a94117822e0aa419d83d10aea0f2c0988adc87a3045c15483d10675282e50790fb15a50f461d3857529fe0f441e5839b11f6123655590fb14150f461d2857507962acc098c51f009243b208bc2a906764a8408b8130809320043ff87b520ea01242ab41318aa206445ab95dd21da04c44008b490f6a0cfe0a09665234504c628f90ed100220243d187b50aba1f1429891a30866166c08881310e3a480208bc33f05520cec950848d151616c41f481910ae6147c36186d510021ffc1e887b50fee41d439991a3022e495487a448d8b620cfc154833b254212340a081ab02f21afc2ba94ff177623ec49bc6bf126e1e462ba86bf162a2d6428f87912206462249bd50321f6286450e846b0a3e24dc50a52ff84fa1f6cb234bbb8406420a246c33f11f60cec154857529fe0cfc95094c7091a2c5487d8a14891b4a8419d82a9298e0cfc2ba94ff0d7e16c42468bbb258a43ec86c8a18a58b2cfc596851f27092eee5a590d91675123619f82a90aa216242ba833b25421234921854f1b9112362ba94ff0d7e16c45a58b590a3a1e448ca9188867f4a84a8482a906764a845dd836d0b621544aea86bf2bc2147c19f83d307760ef48658179091a44b60a8838a867f147c0c88ab5231205e440a88172af21fdc3d781e3022e152419f873326592eee154833b25422eec6518794a2070ddc2464ca399461ae4aef85b1073e2c742b9851f126e11ac96d924321fe2ca25ddc5b10552154419d92a12a965754a8790d929fe4b6c2ce863b0f2a11a4aef8bbb19470f1c5814bbb8a3a0e7c58e91030f2205e49624b31859e03f488a4ae990021f2c9dc4ae7a1da53bc400965b0aba490c2188b308947287c87d8b648553128c19d92a105525a0c8968bbb0caa432cad786d115ce2ba46518207128544b6aea8b630b622a3497f951b16ca540c59894cb21da534c404849522594bfea9f88168553128c19d92a12a6e16241548bbb0caa432cad786d125fe2b9e35f8d2915ae51fc5734bbb977655346b7c6bf1a53081c84142a9abaa2d8c1548655219656bc368947f16c10aa65b185b116822d3c28d86bf161657dc98787912cba58341e98b650776432c15492431ade0dec69442a996c60aa45a04791902a205c3fb87af0f2157de5a08b4f077a0f4cb2b553786764a840c483bd078254dc0c4953d0796561413e83d3031247baa9bc18904fa0f4cb2c91efa1da20043ff87db20ea4a7c87a84690ae215aa251d2a123de5a0c8f884a3040e47bcb41833b0d7e0e948418c06a3df0cec2519537079647baa9bc33b0312590c1de851907a60f2c1d28ab1156654568c49537102d128e95084a32d06243a7d7cfaf0ffd128e950890f254206241de83d309462a24a92963e894706241de83d3078e5784b2b8b1a86775a1c2a892a12d120cec32a953d219605e4ad786d10aea545425187bb0796571a251c81b07962bfc2518afcaa2b15d45c18b5b16fe54548d1433bad0e054c95095f702f258ac19d83cb15c158ae2ba8b5b156a468c1e987b907761f5c13e9676abef15d41de83c107a6))))) (q (q (q (ReplayFast.packedGroup 6 0x59f45a5452d8312283c29649098b3a2baa45bcbbd0b3b53bc25a839587a652b20cdc41f03360d0c1a48c9d072a16c40cd834906861aa419b841f0b3a490c45b8909074a16c448492db08620f1c5468a830a3a1b149c3490992120f2c4884909963e2c0c58c851d0d8a4e2245bc6a9248622da2cec19b06920d0c20f8909074a16746298a968b3b0e94b3e859c92130e540cd834906861aa419b841f1212252c39249099812313428e83cb0b622c0c3629412872b107c0cd834306920e520cdc97f083e32bc0cd8aa912122e9a554c6bb24862bb45ef839f21e62aa25efc3c715db2f7c218961d180e1426978945083372fb45768bed073e1422024c63b0a3a200402487a30ae251440cd9620995f107ca60841f254232bc1e3966c995f4a8458d8d6f1561328e17183e6993b32741cf83a516253276a538b26989f55345464c0992222a124bfc41f254225fc55f83c7189d25fe604841f254225fc629890898bf4c2cb234c53a9de0fc425a497f92fe55c428e8ba72cfa2a1435f90ed21060d849af4c4f874a2a5a604d2a1083e06241de83c107a609f46048abf074a47bc5c04c158da217ea604cc0929de24261d28908981353bc5d3cc55164d2bb61d28b4895c70e945a54ad9aa8e0d924bfcc071812191c88490ed07a6200497f83ba90f31474a8b4509a1e62ea225ac647266a43b220fc117083e1ad419b86a906860d2425a92430db22b6443c86a112fe14245e7839921f629fa284c5b115c614742168509270e081c3658aac95c72efc1cc90fb14e125fe59e8b83162e2d9c21885b10a3a1b2c9c346a1831215b4a0086a090f359e456a46a1a6c24b5c2c3858510cd12d620f86a90e4a0d241a186a9066e1ad456c86d915c621e42578c5f022e16c45738ba708661bbc35087a10f7614c409681b1035612d40bc936f0b4d12be0c484af0ad921e69b08343189e2454637887918b210cc2bf897e90f31ad443c4ae3969a2e0c5ad8b170b62146c36786ef2b4d2b661a1914e92970d2435a811703124b5c2b68587011e4eac06e9640916f0d2435a811703124b5c2b68587011e4eac06893ae90f30624b3747258c821b622abcb01040e2e12297c7cb2a65142699d94508917142445f441f883e122c3928879116e323c6208ca70a3610c42bf852f0f421ecc2ab81790a5922de2d892a1129643642188aed18fa22dc5b3494b986630b459e84330afe1b2462988fb174521e620f848b031214b2392c41f0916313c6378c250b6214b40bc818918b210cc23590790f6e1ee43eb929f04fa19545d6966725422d32296d579078206b400f93470809122e571848b2b2614b486c87248a5b2b2c1e38be08917062443c8951022e0624abc801f03560f0486580330a5a1614b1785ab0916059c2b686ad072121e608b80e30b0e21e443a48b78a36081c4a5441fabca045c45b8a0f15b2141c31d85a715e2164c06f80e509c613ac27384b9097a045c283863b0d260c942d38af124861a8c86680a5013e428c21f860d0066107c7484af1830255ea56ccad915fe0f2c5784ad9916e30542198ad92a0a313a629d66706721edc35085570f5205e4a92853095b31b249508ad90c8e2c041e58b8492ff1b242d88c71169a191c36e8815102e1f6cb33964712fe2eb260aca0f18b22e9ea908c7c95e71b2415486dc916f22dc392c72515fd2bc69508b82916f22dc577c63b25fa453a45bc8b72b262bbc61083c716012bbe3238aef0d922b62577c29f15c122de571811703120ef41e0827d05d222dc2c392d710ea06ac28c8469025a4a7c3ee87a5085a14ca573c6c90d962eda571cad5078e2fc2280c5930a0216aa56cc57f14e61b740bc881525fe0f02539c6c90afe147c8c886dc941f06241de83db07ba22deaf28117031255e4867802501ce11dc2c28874916710ac9ca4725878e307a284d50711e510ce28e851f189d0cfe284850101cd04c69df9078822f045c0988cad067e0d0c1a48a7316d10cfe08b813115de0f2c9508b688263045c0988af90866576c08b81311972319457c833f193a522c219c3cb16e90cfe19f83490262045c65c81892c3a54f460a433f822e04c465c8c65178e10cc64e948b067d10ce0988117178e32e4b2186b52c3a0cfe1cd8b748263045c21986b5067e590c098834906860d643924433867e23ec5078433067e5a0c098811711662b64361857315c60e841cd88b714452b8e55383cb161d2b66b398bb2941f576421948b7a1f643fc5bb4433867e23ec08b843302624a841ac833f0e4b22cc3928b0f0742288c87d8b772c1a20543d187b52cc522ce5dc883987362d7a392c39b07962a9a219c1170312590c1de851907a6587c21983cb159e545456d4433968a595c5a9433f8262045c19f8433022e43ccb2544338262045c0a995d9022e04c40a9811702625874219839f174e522c5dc443397d2522c601433f86920d0c0a9cc53107104c608b8afb0d360d0c0984117822e0d0c1a48153067e1c945b6433f867e10cc0a9811706924a8a19fc33f0867054c08b8343265a2dc219fc153022e0d241a18a8f161a0e84510967d16de43ec2c04153822e0cfc0a9843302a60cfc62f415382a60cfc08b8343152a0f1c593814103560ed4200417ba9722d220a9c117067e054c0bd843386920f2cac2417b822e054c19f86bf06860cdc0c888b71166) (ReplayFast.packedGroup 6 0x206c3e281d5258e210a9fbce5112513f8e728957b125139464938fe31ca220d42bb88dc9fc70e9472888350aee2282728c92700e201bc72883a5073e5532728c07100de223c1cd9415118937de234862a924f249c9fb8df7074e0e6c06f80db0b221af47a286d3109a39444084f45a7fe560a728c07300e239442fe864328d1394606f80cd00e201bc03686050daa234c28a93f9100e3d147f18e510dea070c8db867eab170f64ac15585828205b2ac1c07100de0e2a08ac115021e14c2493c9272af715dc41a4927a7ee37dc1cd88cd074e216c038806f07160f4c368891f1bee1a8c0368019004a5464493832504e6507c11055718a36151aaa6c889282b0e2c9ffc3d310214fde41a88a10aee037c06d85911bee01c40378811213b0f4c48c838b1111389e039807100de3f9c7a5903d1c4e3c7635e86e10dba0dec2e788d50da2254a713c06f00da20543d193fe9bef20d496693f71bee15dc4944df781be036c2c8883500e201b44948f1d0892254c36888d51bee0de484e8e269bef01bc03694151bed3c762bb807100de3cf4aa688d4923301c4037837706ea3c7241ac835123124ee2b8881091bf190c88448cf80e201bc35986ab0721229e19b86ee906b24ec038806f106a229c1cd83a5119e237caa6c3d90715552e13b8317044120d641a806f00da24160b681470a9d20d649d86c300de01b40b9812d106a54fc482483580de01b40b98147028220d2a9fc51b25d954deb2381ff04fa0b029f5c6d127d554d624a84a2aa5f16bc40a881710321f2c3ea86f52a5d54ce95d828f12194aee31c92baaa4b1b4430155178bea314aa8ad0ef043d1dd63638774a6230b4498851b786f246da9a3c635268d50b6302942caa1f02a483950a183a64282a18c0ef28614eb631b93aca51b03b4946527f85ca49faa0bc0f3282d1dee033877aaa170dd4a3b52f1836e4bc2a84c74b0dfe541e03b800704515416041934e861b0c7418680e6a9af08441b246f78dee582221dc05d0875532e0ff85caa98f153429f54b9842242aaa59c54d0b4907560ea859a9023204487654af8aea439aa53c09d2a1506a602c805d0351522e07080e30cdd51fe044808f097d51ae045808f0ad94f469e88e56a893057c1c8542d8626198c34a54138d5a1abc0954f878da208e4ad240ff81fe02ba5d3cba720020fec7c349eb971e27aaa00c6b30d560e3a9dfc23103f94eaeae781a8a74301040dc923a8be717cc35b539582d609e29c4c6d10bfd4e160a0939695e3264c5788c9aa70700d40c295cca2f345e459e4d159a2a2c629b7c34126414d8e0a093a0a6bf13b423353478cb618b299dc08b011a0f0299cc13d00c14bfe04792fea66b074c1de532d89ba164298dc5910ad50cae072832aa613033cb1451a981c246a2195c0d306554a5e0179296833731f40cd8c8ea5ff104401a52f1821e055a96dc31f058d0a0e30a8282a58b1ad41b352a98a0e23f2951d5f30ad9493e17886729bdf15149a74c59820237ba219c433295e31628f7c1830ad146463688c5f0d6d460617085faa1b3185432c50cfa87205b2859ca6b07462ffa626cc4d163a3cce1d38a429e6357d49548b1a9d93049435b4e91868a0d1c01a4c5f8696317a6f7d1330d2535be02c9180995f07440ba4c5f869a00d262ac4dd0a21314e177824098a3069c0bb4c4f80d250b2626c3a52b05311627a859e95e315dc63e4a47988a2bc2510ca471441311e0c181aa9813147c2bf90f095d72bac5f84c07815212f25efc13f06d52ef635a838c974f0fc41f98f7e95e3311c2bf8c5095db1b4c35b4aeb94ca0e8c5a6411d823a047c35b4ae78d7e2b9a523d535148e3042510cb7114420ea45904ae389ea2b8a574c09d035920fe54e883e95c710a4815483fab7a20fa554cb2b170a0bfc5154a9dabf24c6a507c3db249d282e849920d07f925fe04e831d058522f628385aa90df317c4aa452d95c62fba280d2b3256d107e7998def08ba3cc2024c0490d72107c36c85010c8214b408b85ab24ae1012280c86f022e1ae436c85ab0b4a12c4578853d0a42140220fc8bd083e012429681410a8643b421188010f964edc45b4911a61e06aa30ec27d0c3924260c4856c917b107c8a745018a02169245bcc552a1121be2a681168c3b11a430e479581a2033c1f34791a9662e0a375c207040a284a350c60f0bf114b608b854d009114262078452895f14142869338894716c430b441fabb601220cdc46b185905ee21685088093066c47d8049083e586c4f3817a891b435c36a40498b62045c0cd841f00921ad419b86a906860d2436c848d24861a8425184af0d7e313c28e938708622a741cd8a86895f490c25783cb0a3a16c435f8bbb270e10c448444af87961e42251c3430cea0d243ca8a89074e282a246c19b00921aa436c834906860cdc35a841f0c8212bc48888b70a3a16c435f84a28093066c20f92a10a5a21bc33a88fb0dd622f46278049091a2a0a024c39b07420122375c52d0f2a1bac35f8bbb0796012686c8049121343ec50c40498d7e045c28380490da91bae35f8bbb0dd61afc5dd839b2cc11e5635f8bbb0f2a43ec51847958cea0e6c3ca486f83364a84296841f11f624444bf886f121125fe47d891112fe59f41e58b1492ff1b144a5cae90da922de45b839b0b3a2d92488c8bd122235bc58349118736)) (q (ReplayFast.packedGroup 6 0x5a9c20056b58b4e153ab59c3f307e2350ab58c5970376077a906c4e52419469e8d387e4ad3b5a745a656af8ae251a2b56c45d1aad5aae23c862aad53183c11c8606ad4f0f4c49d56a588be359ab51c6030c0d5a8627e8b58acdf117422f966f1b6d42ce22e8db69e6742cc1d28f32ad3f116c6d3569d88622cf2b4dc6830c1d5a6622e8db2abff180c30655fd8d721aecafe95ff169957f635c95fd0d721aecb4bcb070742286ab4ac6a926755a4e07b80f51b115a468d98308ad1f472c2fd568d9ab61a346a8568983ca093c11556878d7620fab41c3a714615a0635d8051043e07b410d86d710fe426416156798d1a183ab3bc1892a7959d6255810309b2144ab39c28f0ca9449689285c4acdf36ac02f9658acdb3334b32cd5708ba356ab31c2db059a3642b30c1e5059a08a2b2fc6f900ed59762598438a37b1c1404b49ef8d72281450089ef13be46f44e9565b80a6457ab2cc6b922bd428e07186d709ba428ab2bc313046a09e2b21c87f02ed590635380d928d6162a889c0fd222558fe2dc862cac770a3c14a821cac5f0c64163562b85ea45b20fbc60303ee0df435b41f785da07da2afc41d0abe1242b14c11d006958862ae92d2ac3f0a2c1e05211803e4842b0ec25b04ba5846b1d85ca90eb11fc43a560389d6138c9435335839a4cd2b00c461124e5142afcc06500ce01ac6f855f7837a06d46f450ad87ea0b3c85655a3ab260964ad150c58d8615cc86242a98d920aa437055f58a361b248c48577055157962a6854281ff013407f55df855e0cb28dec51d0b6210c42e2846b2379577602e853ca6f3147c9bc55db8c8e1862aecc4eb0eb94d1e2dc9346a90f1a0ca4351238c9a448aae7c5070971571e32d9286977b1ab45de55bd8c4e0a5aadcc26103d60e0c7e6c2ed047d3b460dc80fb0e2d33ae675824d04ae3f32675cfb904a23eda0c9c1931a5a067c67541938332064c6764ec59cea3b140ca8ed0ab6f29e4515820714250806100820316f156bead78b0f04022a9aad7c20504062a0aac9c03d2b251d76178866e83bb077439e875cab5b00b421e55a78bc6090220ac4150879568e8d98302a2ff45fc03b559384b201daac5c6d90962495cac2c1090a25560e06780e30a2554b626c95b6a95b0074a56550d87060ff2742c08501063a12889c2d122264c423a9c1e705361d4a372c2d30dc91d467348e630ea2399aa56c031087952a608284048f3f06dc3cf9120a93f0214165829b222951e62e681e504513c2e1ba8f0aa89b010c04b541580b24514057540f83e60b9c11f540d820a0b8419953f9843647ac9b7c34100b60d9a9aec2e52382424a97cc4d709961662372c6e5289941de23f856c93ef283ca8692b693eb27d45c383a5160927d61cf839b163127ce2b9859a9393017c11049bb9d2200d409c83669353146ca964995a6ba1b824bec6bb26dd25b627b842b123319e49ce85c4872b051c1b5429f92da26ec87d896d13760a7c4ca83950c6e272431c897d13f227dc4f886bf085613dc48c867f0daa20043e594a892334be43f6439593f227dc4f886bf13ea191c48c863f12fa26a43f588150cf60e544aa49a98f964dac103940e923327dc4fa864713f227c435f89c90c820c5c1ff83d312aa205440c87cb0fb61bd448c499593f21afc4f881ff21da420c40089f50f9618dc2e5842b13910a7e4dd940d282a26544b6829f080920de2168835aa92172a14fc29f13e207fc41b883505ea09b4192825f13ee27e483b89f30bfa26a432389f5250e105caa3813925dd26a683b89f30d7e3fb433d87eb0fd21f2c83a85c70dbe16b41ba85fb0da226a283bc64d28f24bca14fc64313e208444be821503fe4fe44f989f90d7e43ec4fb90770dbe0f4cb08829f019e038c28a80ab295a51ec211842b0982272214fc643106e20d41ff829f064627d433280e6a7f3527c9fc5415a81a50544b6557b8b7217eaaa6c5b92a6f4a1ca9ad0a70c055056a0a89f8a93f101497982f528f150564dd81ff073626a41ec947313e6250c4f8540d937625b4a06831712fa50544d4926507962652a0ac9f90736503e8558994a81b10144dd49c7938e197431553f9a1f627da598c4c9038e2cc29fbd40f0da94b2e2438566a51f0bbc13a520fa596347a8b6c5b10f9e1f5ca9b85c6a13b017c97f47e38fc6580c860503d80de5734090803486c31f2c3d185cb06c214d27f3cbcd183a0e5c5bf4fe385260a1c08b4f998bd216327a5c10700da074c8b64f45811a0b9c0734f3d838a483a78ec94d251e0552728c1070b42315271dc627293d389e18d8220924f1e8c3c049198cf254d49db48d580e201bc49340db9232235406f80db0b22075441a8e270aee38ec2bb88109c7701c4037909c9c4f01c403783a50736389c49388c49c4f20d41cd83a70d8615dc713884d21f643fc4694e278aee3d1248cc8d512322282497c5b9257524661d2839b11ba562c46648d5925257c406f80db0b22075441a807100de07bcabd8919124e235248cc6c9025a01b479e892f122a14ec48c93f508ba116471d492f92324ac2493c3490721122e0c4892e83ab4fdc4938e511fc607542a7848b124e39447f180df01b6164441a807300de01b47cc95852819122e4938e5127ee122c368844912a5075606f80db0b2220d447986ad00e601c40378e27207a3f9c7a589151e3a) (q (ReplayFast.packedGroup 6 0x1c1c15687030d4a1ae435d831b0c7a096c1af8d3b144628ac50d8a1d0d061b0c316894b144d340e383807502ba1ae435d8d0328325afa681d4470e0e0ab403a86a918a20f023f2c4d70f8d06760ce8a228e0f1c0c01e86b906360a6469d868d0d0618342e68d0319f6371c07590d91ad617a46d8845b1b4a10e424987e50e0e1bf49f350d981d64362681c31b1a761834341870301ee1174681927b007a4f9e12d8076a4f7117422f86b905321bec38287e50926125c21c8da3214e3682681c5cd1a0633e42f48cf121b3093c6e1d1b50e8a4f6a381c31b0c7a49ec3818dc309da34ec22f868321b218326e1c31b24f61c0c155863d27ce1c0c155927b063618f433a8d3b0c1a1a3434185cd268e436467d8d790982371c22d82d71b8636c2381d27b19de03ac040863d058a019435c831b06420bd414c8d3b0c1a1a34341968d1ac6117c22e84cb1aaa355ca1d84390bd2124c25e8d4f0fca138416d8703239e06cc3e3527b856e49eca13845f2dce3552a13d27b056e5ab2a0cc055029d23a602c86b911d149ee15b82f52d1a34ea8c1c6b92cb94366352829905565b8c3168da5098235d46d6845d05ae3684b6e85e912721c0c6b38da3230607a41414e2780ba053a6e1c9391b76102c24c90d89b3f1aec190863d239a473c0448e27058905766cf830f005e0c6c35186a902ba046418f86bb107e0e44120836d02365064a4a8031003a1ae431e96e51afe599401e825b087e370c22f96f69b8734cc8958d209b3f506407b80f32dca35220b9c5950a9d0576a0c807502e605740b64d7faa2e17a434741738d760c6c18f96ed06361aeca4a941902e6008c01491cd2de600c400e8d7f1ab61ae421f845f1aa935fe35486a702560c6c086941902e6008c01491cd2de65bd4018801d0d72370c21f8d3b0d061834b7c8d7f0df246d46cf4d7f8c1a17346bf8d9f9b3e17a4b524d9f88ba509a6bfc78b0e42093c93d93db22c2367c1db8d7eadf3117c6904dc3a8320c6c0b9802300524734b7996f50062007469296f90df2019435c843f1b4a3714341860d1b8e116c6d884e109ce17a46dd8dc31ad6071416d934cadf35064018801d0d720c6c8da8d3b1ad610fc30685e91b4a5bde22d8db0adeb03dc0798d48ade71ae4282854e82e7506403a831b063e1aecb768172a8330c6c00e832100fa5062b74c6a30d521aecb7456f18d763704a2b8a20addf1a8c3548390addb057c41f5419a8323374b72c68d1a75506618f831b003a5a1c0af80310d461aa435c9419087e183466b845919b217a41c84d3ba83234ec6e2521980a601f269dcd3b1b561ae421c850724314f9e35c82c527ce20f2a1ed35b26b20b1290cd4471b9534ee90c94191b8a1a146e9845b1b6e0c7c18d9687287a1a8c354830f2dca34ac1c78d3b01120ab415b924d1afa35846a68dcf010a0b5c12d84d710195b9626d8161089e00b43f84d3ba4323404075831f06365a1c1b694191b8a116c6db84db287a00fc35186a9064234ac1c78d3b27ce421a69dc2ab239e35840e5825b225634ea90cd4190d4a1a8c354831b063e18f46e28ce32d0e1a14b40887f2dca17e4162935b24314f9e019802127cd5bae1b6883eadcb506418d832100fa0084b7256e9872220fab72d0871b89506618d83210c7a13b4347941908b2117c6db8ce300fa0084ad054198636506443f96e51b565b9e02c9658adcb13b485954198c7a13b434786a90d721aec1908dab08725b8c25e82c50c4e506427291cf266a0112b71c6b90872017cb70c4bd2dbf104421f56dd89da130467b8da112721f9424b8da2aaf7196cabd4fb79f6e096c7144bc18782072c1dd4aa5961a2a941038bc0adb71acc31283c0adb3163c98d80e6adaf285c86a8a48a6db117422c8e3ca4a3007c435c033087d212e1d2884a904b4944713936c904720941e68822904b20941e7886aadab023c0469224ada74dec98d4ec589f2167a743ce871d89208e1e58822a4a3022404692509c4f006c0158e27043d5b4607e8752a637036406a808f01164c6a923c639248d523e35786b30bf14db6044808d26d94cee06b80d5011a022c10483e7077d496e357948e8e87032c92d420986924cea00bc0170e860822458c08d011622c23bbc7f90eee4d02b67c21117bd5b363619549aa924edab65c2ad05c60f040e580e6ad93050497a56c7806a0634ae656c388ee16142b356b9851e50dcb59c2c5015b0404056563ba1564bbc02d963aad4f16142d3517fa2fe0782031c35d00c54bc635c8d8322be3612031c6bb00c62d6a451c45d1a8d018e03186bb080a2c74b5986b925e20fec4518d4aa5e31ae435d8405163a5acc6c588a38a9e221e49d85a680c7018c1cf86bb161204b444381770752228c35186a90d72153c2d396a7071a08e4133922b2165221e1d488a30d461aa403c826504d609c44439219ad760e42443c39f07d21ae435d88ff161e222c443842d1b9635c46a68d611b5605a40f28047087e34ac203810f24324bc2451c6bb1439018eb5c96c3020a01b42d386b90d761a9c4518b3f16a62c745a8840107a60b8c0318271143a0e8458483e121da039c40888012baa1f2c2b38477090a2cbc5ab96c588624edab61d6b90b4e04b4b60c6b92d7f153c0bb56bd8d4a1a8c307860704ce180a859cce321663712b5dc1691b955ae635d8b1d2d6f) (ReplayFast.packedGroup 6 0x5642a291e79cee0734a1d4a2d86b60eaa50bc10706ee39841f983d303fe06dc5168d311cf209a48f38e6907fa0b3c7348257142e214c0ff806b2dae292410382bf22924d6c26a85e31cf55c7613283fc945b567c73483fd04ae57d4516571b86ee397236dc6db1cf55c668438e72ae2f4f2c731415b925a39c2006c00b001a056a9efd0b51cc94f3e04281e9283a4f7c731824904a648e46ea422f845e1c9c9e757158cea19dc28a8e72ae2706dc0dc97119cba0e0c7354ec98706058c0918ec883cf079c169824f04515c3e22e8e72ae1b1364739970b9cf209a4b84c45d1ba959062a29640ae0f178c73c570583a6189c2b68592ae0717a498b8456ae03032c03e56ff8b9a19c43418e78adfb01b408280e6adf70db41c1913b1cb95be622e8e730b4239d2b7bc7c7001a089ab7ac109287239cab79c1b9059e1f1ab78ce6904ba01d4085817701d20344a309593006e001c731943d27be39940f582632a2a08fa16ac08505aa458ab76c6110ea102ee73a8cc91baa130c05d8e73098e39bcb75d2152873117c73640bb9992375405d80c7098605841c98e6f09a650e473b439386da339c90a923f089e39b42e686d1083600fc1c08e6504aa0e4a8e9c2cd05a639a48e98e66add3137ca1c56e5a14e39c2b71c10702ed4c8e8ac9322adbb01c4673959300ee398c01b81eb007e00d48ac8e6c860f01ac262808701f611647368e7500a649ac73481f32d5a1f1c39b87572d1a13f41fd8309060e094412b82991cca34ec73156ad836e5a960b48e5cad0f5a1c73b55a7810e39e422c8e6d24d639a40f98e6101f6131c03581bb0f8e5a920f9c2c905960b341688e671cca39ec0f982692b4d5a967308597037611647368e7924d639a407d96998e6e5a361fd81dead0f1514b2eccc91cb959060b18e5ca6274c4c069803308ae580e2f48e78abff07ac1308240a33f134c8cf8e76abeb09a473c53e5a7ca01f2acfc2652b3e01f22afc28f008a138c2af552d88b239b2395c72b1cd552568538e6e8657508c733808d292a37541f483fb1cd20b8c082952d1cbe020c837822306f2079472e8e6324c209ac155832aaa5b508ca8bc3b71ccd508e0429422a92b01a4981543d836606ec73b943b89ba50e62d08590a607000c1ba8e6b2606021404193e79cce0edc72f53038f8e088c37c800728c14a0e04280871cce39c426c9328800708b4837878b0006597a931d2051cf1494e12582531cf2398c6ea90b5240a39ca85ac25108ba375416d85cf1cea05a47308e5d07f60de498890b504594716253952ca33f13342638e711ce6023c7a54e4f838e06fc73b85631cbd38e68db8e5c9b3f471472e4d7f99ce1b6269dc26123d5286e0bc8a1b1a0b3754664c1691ce9286e0e7845b08ba39d47368e7309ba1684a1c858b003a00c4092843d094e15b2311c4c709aa39cc73d924b0c46142c94149efa1320934731472b8db639da38cc6db1cd5177e2e7840909aa112a0eec3f5037207722ecc5df0bb11c0e04e81b086430c8471c845d20550c8622c845b1c9d0c3e2d785d48327356c6aa849b19dd04be5f889c5025e2caa0aec7030326057466541d98c1a1a3a0c9c6bb06360c7c41f815d1a960c6c1b681d902ba1a8c354863d02d234641c8838f287621fc69e8d05058a0edc696819322761c6493141d986360c84981415d8d760c6c18f96eb233e27bc0b6831f06361c0c4f7919f198e5b9466e9687143601c40ae86a30d520c84187863d071e1cac664943d0482076401984c308ad332611e8d7e8e571a8c354919f063e0c6c38189ef2d0e0e3c66396e519ba286c038815d064218f466c84c703b250f411e872b00b64a22395ca1b0e0627bc31e8cc32dca337407d919f198e4f9c0388299199a0b14021944303a6367c2718cdb092e0edc04c8cc9032a1caa0ecc1b701f61ae435d8089055a50640d38cd10322332404281132276450c8a582d70e7633940ec924b0b2e33824f7d3e702d60c6c18f86bb107e0c6c50d943b27ce467cb7280710d461aa43538321061e18f414c838f07a601f400f804d00a609046bf8d3b24a60b140d884c1076e510c2b881d31b3e138cb01856d292a064c40889eea92b116468654438d725ad2a1dc051284d467eb7293e714361c0c18d830f063e0a640b481512d0e059c1c18cc519aa0fcc03181b9287633348cf9427198600dca21543b99aa1ae435d835f16362cac28d86c319c61a0c67286db1f5f3ebc87653e7a7ce1a346e553e7943601c4a1d85ab27ce0c6c190831f2d0e3704b7881611b3e590427390a31b6649ac22c8da6a8774f9c18d8321260605c2a13c6bb03d6087a93dc03308ad286e35286a30d520c6c190831f143601bc93d968702c2367c06c93e7071a511c28285a72146139c92595fea7cf1c0c66f527b943605940b48d1314360c7c18d816924f6054435186a90d7620fc510838d07a64f9cb728062a7cf1ae435d93e72bea3cc29f3d5f50d721aec575527b80de16ac2d2850503a2367a929ccf91a464a4468750d98042115a69dccfb1a224a446924d03821e450a50dc31b063e5ba2383d6991b811c0e6818707055a057435186a90d721aec18d830f063e20fc69d868d0b56169c381941902ce069c1c781d324a51c0e681831f063634ec34685a70d7620fc381807502da3444037816108ba367c2738d0e8e07)))) (q (q (ReplayFast.packedGroup 6 0x56c73984c924f637541958e6f01c61ca40e58e6b287e4692394c72b1cca49ec6ea9313059a39a484c8e6303ca397c1958e6f01c60de490f824d0e524474115943f8b9a1152989ce5f01064c940ad8e7309923d2c3958e6503660de48a1527b82b639cc1958e6f01c65baa92ec3f30f3d46c61f981dea34b1cac732815b1ce63d2c8d281b305b20cac737837b20de0924a2951a5865639bc07180871ce2105c2274f4b81f63982627c1ed05560a5a195c15b1ce60cacb8447698b9a19c2195d65d02b639cc263872b1cca06cc73080fb0656151473b81d3039a39ac72f932505b20decb95432b82b639cc73080fb098e1da473581cb1cbe54143958e65059a39a43b48e6b02b639cc263845d1baa1cac73290991cc609341bc832a8ed3056c739845d1baa39d40678e79212e1da4731415b9cf2056c6ea8e610e5639946738f4b1cd20b3407c8c4e9e97033c07082710d1a0cbc83f9582989f1cac73291a51cee1f947a580830016397c0e481cb1cba39ac627837b236146968d281d11cb946960e68e5f03a639ac3958e6506f646948d8c72723611f9626987e51cdd46c63958e6502b6375490297169e97056c6ea92051cc61cac73280690366032438a90af223a46c47a58e5ca3631cac73281cf1cd60dd49e54f4b82b637549028e630e56399403481b3189e4c940e597211cd5313e3958e65036649720adc72b1cca056c73581cf0396397472f8c4f215e487a627ce7902b639ac0e98e77039639840798c4f1cde1f9472f80830e56399403481b30dfe46d47318f4b01911f9626b84cf1cf61f947384f4b8e56399407082d3059a46c2627c15b1cd6072c72f80831cc203cc0e98e77039e39749928e790e5639940d980e109a61514a208c4f1bde42bc73482d30dfe399c8da8f4b1cc5056e73c872b1cca06cc07180cf05b249ec72e81c903a2397c73b8e61010603cc0ad8e690d1a0fcc989873703be165428a53138e56399403481b3269a1f1c73884d709a639ec73787e5882e51920add27b1cba398407981c91cbe020c0e88e771cf21cac73281b301c6033c12983f502b6077c2ca85150e56399416c8069036619d434088051cf61f943ab415ba4f6397473080f30392397c04181d11cee1cac73282d900d206cc39b873d0f8e542426985cd02b639ba93dc72b1cca0b640d98e6101e61d328d8ce671cd23d2e15591b0942f1a1428a415b899e056a395ca1703661cac73482651baa3d2cb9980652e6239ac73b86ff0dfa1cf473080f307e6077cb93934f0b2a397473981c91cbe020c93d86851cf6597c26b9162a4f7038c06785148e571cac8ddc0f91cc13d2e50b81cf2e5a3972395c72b07f63982395d7390e42285c7a5875b0dfa5cc46ea82611cc646ec3958e6ea37750fc7358e750ed25a92395ca17262646ec2fa8e7b2e5a1caa8ddc0e301c249ec1234f4b85ea4c4c50b8f4b2e6e5cec73794871cc609ec2f490691cce0b2c8dd573bae6e5ce43908a171e9650fc73582cf0606521c17a97390ede4c4c50b81b31cc609ec1eb829b06ee399c72e906903a2178c36d8e76a87f06cc0e781cb03a63974992943f1ced5ce637c97312e6e375289bc2cb053644dab9bd5f5142d5cc650b8e7904ce098c7348e632e5f03d4ac9548784c639e298ac2671cf10f5e1f882cf07ad4c4e0b08e5d2e5a285e98a97311cf2521cb978e7b1cba285c07093132e6b17a4120572fae6a033c00f807d2e61514e07180cf28a601f2a43c0cf01c24f927a5c2491e96397498ac1cf03a239ac73b972f0db53d2e98a8f4b290d4c5612480e1047e007c067807d290d3d2e98a82491cf2178c2f48e7b142f39bc26a80cf243239b41b684591ce648147318f4b142e39aa98ac249019e038498a548781c2375473c973726a2521ab9bce790bc639ecb93872b9cba073c0e8872aae6b0384b838240ae670744b98d7271cb95cbe07081612e0e0912b96d5f52e4d5cae0419142ae531dec8a68085001e399c22585cd26b55c9e0a8816cacbf0b7473581cf02d9001e11187c7000e597ab92c07d1ba95bfe2fa9266ad63073c0b1548784b6398a9a7c0f72d6149ce22e8e6ea3ab0fec8ea51e79cf2099c73451dd84d25c0a195ce6101f601b419585cd0b9e39ec73c83071ce247740828e69059a0fec9e597250e954776272808f05e2492c0738e770396151472f808323ba4d3c73382cd290e39a2195c1e51cc203ec0db806d04561d2c857972502b2448419583fb0a8a4c9416d8e691cee022c73d8105249542c68f687691cd639840db90b11cca49cc3a590af02b244842a291e7264949ce0f293d9279608ac73d82c9059a137cb7f8e68a16357d47a5c2ed020e39840db8743220e01f47a58e6d003e39dc20482410a8a173485851ed8ed239ac73081b70492093412b87431cf23994734926b05da0414acf807d1cda467c1b6801f081209042e68a2d1ce63d2c73b8545216342c40ac4769a4e639cc3b482571cf239a4516d26b2a591da60358e61036e131c07d97211cca0ddc1f9972523da1ca43b48a2ca3db39840db806b02b244842a2800b264a39dc064808b039a0b3c16e8e691cf604148f657259cc203ec0db873d0ec2075cb91c3cd07555c861bb81e5049a0b64113971f8e961d2485791632877002c890527386ee39840db8a171cca079412682d9044e49cc3a58e5f215e) (q (ReplayFast.packedGroup 6 0x3d2c73984db1cde173c536826b0e9e398a391d2531cd209544f78dd48ca7048472f80bf0ca6138426c8e6f1ce6117468246538242397c04180b90986031c732806901921cc41c28e6b021a39c49a08e7709ce39bc0af8a1a8c53176473c4625a4ce39ba2f9c0230052056c0748f4b01ce137c739438582420f4c09183bc8657132c26a8e73210e39ba063c15f024a048c0178ce7048e031c73782d98bde17dc35b40c7824a048c0178247047e048472f80b905b257d46ea832b018e070473b84dd2e1d0cae07a91e6818f339c2f995f51baa39ec26a806b0492020c06342d9805e08fc16c95f51ba90b66014802302b6039c0748ce7024a048c01782470be639ec26a806b047e09240908e5f010602e405f80c7a22200f473c82631cc502fe0da8e6081730b243148e7b005e02fc05c9707048d02e63148e7b017e5c1c1a6836d0c5239ec1958e6f05b2184405f80c701720b24018801d004600a40178ce70482092498a8e6905960b3c7338e6b0c4a189c1c183850d6e39c472e906d0252103472f86531baa098473196fb0e4639d43c490b1087e11bc99b8e728ca744ac01e8e6326a239e2314c2d9017e0b24017864305ba0b5c1688e6b1cce39a4314865318f242de98a824098f34a1c11c863507b2577a314c2d11cd202fc164802f0ca60b6416b8e670c520b4473482dd1cd6190c1958e6f017e02e4164802f19ce0db41a68383070a1adc72e85290252397c63c85f9216e37548c38a2d1ce542de22d8e6d21125c3a63cc24126b209241328e631baa00f4895432b865639c4270855f8062113a195c55f065639aa2afc0bf00620b7485b432b8abe0db405f80c3021a0e0c72e8c791baa4484391872d065613a42738e7b1cee0b5c9a093e6865702fc0188029065639ec2fa845698f300c4b8c855f017e0e141a68c78a16f5bfc73d4c79a34a02fa2afc0bf059200bcb01824685b302fc164802f05b239ec1688e690abe194e98a823e8abf02fc16c8e7b05ae399c16e8e6b076e397c018802900460074ae2810d02b60db41c18e5d025614a42af8e6f220242dc73b8e7126821cbc8a5913a8abf00c40148023003a02fc16c8e7b05ae399cae282dd1cd60edc1c1812b0a520f641688e6921960aac1b482c90ca639c4248855f01a65c341994653806200a4011801d017e0b6473d82d71cce571416e8e6b076e0e0c0958529005e41b472e836d1cbe0b4473490cb055e0b24086815b08d2194c73b91db097a39cc22c90bf1cd9194e2a985452526194c63c42d985b2137c27484eb09ca39cc737925d9cee39c422e927a85b300a41648023017e00c400e8ce72b8a0b6433985f38bda17ca16cc031017e0b24086815b024a14a40948e5d0922397c73886730b9a17d473787770183164c73b40bf8592008c014802f02b6399416d82cd05a639ec7348e67017e030414b91cd0cdd030673282d31cce0b6473583b7017e0b6c73d815b01821cd673b86e9ae0a14a42c940c19cca0b4c73382db1cf6189c738861105b239ac1db8e5f018e0434018855326821cd43c78473081a568473740bf9cca0b6c73d84e51ce213a4737840d09d639dc011925d1ce60b4c73382cd1cd20b6473580c7018202fc0868031003a00a4ae283b71cbe154c9a0872f0e6a1e3c23986112902398c0f286e9007a49eead38dd4a4bb0b6c73d815b09be474a8d8c03308a508be16d85450b9e08ba8d2cce708be39b48ac845d1cde39e42f4845285ab01a47a5825506ea445c3a482d50eff06e4730471f89d2056c17296fd00361c7c73c474f9cca079473793d90e9e1d2488e877f234a5a1c7328e6f03ca4f643a590af0e92135416d80691cc239447398f4b1cea05a4b568e5d22c60de4a1d51a589aa0b6c2e780691cc2177c2258e6d001e014c8d28e771ca239cc7a587152d5a39d28d2ce610376458c07480f900fa39a41388e78a30f09c4b3c517b85ca461a898c27104ca17f2846c3e91e9639840dd9131269d0a0e16b8282884f39841838e7109c6023c0ad84271cd204148e586831cca173c73d44278b9a109c846913784ae398a846d09701a24d441288e64884f07cc33a8e612d5a17342638f4b00d6109c731909701a205a49a883fb1cba399418483790eb61d5c3a496f6884f07cc33a85cd1cc20c1c73884c71e9601ac0368427211a399c89b8e7b0b9e3994134935aa26f189c899442789c6023c2638f4b00d6056c07384271cca173c73d924b05d639ac73383f5293d109e0ad8f4505de399c73d80850536109a728c7291cde398426e81071cea5ab42d085151cf248143468e631cd2095c730868d1cd203e43408e7b05a213549028e630cea041c035806d02b639447328f451cce4236042829b22e939463468e690d0239ec16892051cc6041c73083fb03ca03e4036815b27b21d2c3a4873d0eb644dc1848e672e2a4ca42ca8e6b0372077a394d221081e105c73c872b0e5239d2395c0210e3e39a420b8e71010e39cc2628e7503e6398407c922b2d5a17842f48e7b1cca19dc03487c707f609448bd47298b423944846863b097d0cae0ad82c905a25bf4734415b83661cac732815b1ce63d2c730832b1cee07440e981cd1cba39ac72f932505b20dec041914309de4972195c15b1ce639842cb84c91e961cac732806903660cac72e81cf039239ac72f82d90106032439e91b08657) (ReplayFast.packedGroup 6 0x39ec064801502f2504c1408e6f0062007405f84cd098e39c473986230bfe1a0471d8450817f00a42ec8e69017e008c0ad91bb0abe039c00a8e5d037a020c03380b9021a1c3c396817f0aa247a2060c5d91cd2032473280151cba0dec06045d9845e39ec0648e65002a39740de80b90052056c17285f30abe5bf43a68dd48abf08bc73d82811cde139427584df14d90cae00a8e5d019239941bc832a88a357141e0432b9cd202fc0648e65050239bc00a8e5d018239ac195919f1baa1f9c730432b9cd2030473591bb045e39ec0648e65002a39740de808302f20a04737806701720434011802902b61c548be911d0a8a39dc73a84eb249648c489996e90c6a1ba4739810b1cce1a5c2138f52818302fc8dd80c91cca18a41408e6f002a3974011802902b6130c26380e71ce6041c6ea94331cc102fe8dd822f1cf6032473280151cba06f41408e6f017204340ad80e505e20bac7358e6706f602fc314817f09a61544060422f8192399400a8e5d037a020c1408e6f0172173c26a855f045e39a48dd832b0ca637541bd84511cd508be2af80e5050239bc0648e65002a39740de810d02b60b7c1718e671cd607a41bd822f0ff6194c73b8e750e8e3d2c3968e73289605fa2afc2811cde032473285cf002a39742af83790255157e00a8e5d019239941bc865282570a0473780151cba0434011802902b603a47a580e71ce6137426c8e77252639c2064c02f0abe03248dd8e6905c242da064c1790abe1cbc00a8e5d01920bb42ec8e6a8193020c00a8e5d037a02e403381790abe1cbc06490af050239bc086802f02b6091c120836d069a5c2c79e812b1ce639dc29491c71ce91cbe1408e6f002a008c014802f02b6130c26a84d31cf639dc177824701ce0d34095852923d1157e0bc82811cde00540118029005e056c39782ed0e62157c11f836d069a04ac29486290986134c07391e91ced157e3998e6902f21cbc1768731002a39740de8083050239bc03380b92e0e39ec2af95f509aa098c6ea87c71cc61be4ac94733805e1ccc98a91968e67020c00a8e5d037a02e40bc872f05da1cc41408e6f0e6639cc263810d06da450a399c1790e5e0bb43988083050239bc00a8e5d0172008c014815b021249340738e77098637ba398c5cd050239bc00a8e5d021a008c014802f02b603a47a591bb0be6039c7398e690abe137426c8267232e39dc738836d25251cbe00a8179282600bc73c872f237639a41339197069a0e3a397ce6b1cf2178c73d81210ca70a0473784d50c53005472e8083037a189608680b9228517660de808300ce02e408680c9215e0484890455fa826523c2fc86b10255049e093812905b10e1e00a83791cb90a0614080151cba0e1c1c2445185c60ba47348e672376094ca114387ac060e1a1e1c0151cba008c014815b07850e1e018838708ad0f0e92681091cd6472c1bd8e64870f0a041b680151cba00bc0728247070b0de473242818abe139c73b80151cba130c0e284db1ce63d2c08680b909c239c40439142824b1c9c7a94121802a5c6a063c4e709c239dc2a98e70817f1ccc3b987550e5e1d240f4837b0502089c17c9206802b00c40638e7b024a189400a80c71cf60b9473482ef1cca09441788e6b05d6399c92c8015018e39ec1778e6500d2048472f82eb1cce07a41728e69237602fc07280830172043401887470e9245bc3969163050a05fc2668611070904960638e7b024a048c6738628818f00540638e6905c60b7c1708e6b1cce39941c38747078617341ba8f5287870e1c3a38015018e39a41708e6505c639ac16f8e67078639bc1ba87fa878700540728450870f048472f8015018e39a416f8e6705c239940f480bf01ca02e4086803122de1cb4142817f0c2218541c2c551092239c2063c121002a031c73282ed05ce048c1e140c7802a034400e80c70492094cb92432ba376173ca0e8e63216a498c73940c780620cac03491bb017e00540908e5f0106049409180b900621c5488e80c71cd602fc0908e5f010600540728031089e39bc2e79462818f03941748e6703d24f640638e6e817f048405f8e5e818f339c4098e78802b00c43298015089e39ba00ac3871cf61764014802302b6194c07380e9070a39ac0638e6500d2048472f8083017204342e784d51cc206d40648a1b0efa088c3988e77002a112c2bf817e870f0484092812319ce31e41c396db0d6d1cd63a3916f05090e1e32989ef0ce219d40ad812102460e147358c791a0a39c42ec80290046039c0748e5f017204341c383c107ce0fa418a8e6906121d6439693410e6927be67381210246049463c8d051ce217342f589ef1cdd341631383c098f3194c1c28e6b024a048c6738629249d27be2ec80290046056c32980e701d20e1473580c71cca048472f80b9021a13344f78e77017e286e041906f06da286a4f7c069010607040648731268117663298125024600c46738e790bb2204c73745d98052056c32980c71cca176473d92531cd25bf44f745d9824604943298ce7018e399473c85d90ce21a0c1288e6894db497473949ef84aa3752391ce7b09d6139492e46538ca6031c7328121024a3d2c2f98e731cf6136c26e84d91cde15bc39189ef1baa03cc73049ef9cbe3d2c73984d91ce2137473b855309b639ec73080f91cd227bc8c385fc93df398407c8e691cca))) (q (ReplayFast.packedGroup 6 0x71e737815780165c22095c2e1024104a67648e6a80270a6c182400f80fa4c5c86c400b9cf239846648e5d00ce06dc1178e731e96003c124827104d209bc7348e651cc607cc1fd837927961d2c3a4911d215e1cf43ad912106560c2400584f30e29003e1178e731e9639846648e5d036e019c1218e6903e604a473d800f1cde1784a32892d0e5639c473b934d0b2e5a62007c22f1ce639841838e7119923974006800f0a8a39dc00980831cbe06c44ab4013848639a40f98cc91cba019c73081b7045e39cc7a584c70f8e1cdc00785451cee04a473d83071ce213940ad968d0b2a1642007ce61199239741178e731e96090c73481f3098e06dc3bd800f288a453422c801306da39b422592190b9a03441228384801f090c73481f3199239741178e73098e39840db8f4b0ef639d40948e7b060e39c427280850016003c733815708960bac313914b0b9a19b439d842723aa39da094c2431cd20a7473a8e6f045e39cc0e38e6524a604a4095429d845e39cc26582431cd207cc7a58e61199239740db806707f61ca473b859706561cfc39b86f10f8e4c44042800b04a2399c3cf8e6506da503a121ce610e8608bc7398f4b199239740db8067020a090c73d84cb213201f4731802102e20a7473797031cca0de416d971f27950a761178e731992397422281c723da1d3a121c22f1ce639840ad871f050239bc1838e70845f08bc05c8e7b1992397473081071ca239dc26b92051cc606dc033806d02b646ec0f98243053a09a4732837927965c843a48e6b2506458a14ec10700fa0084843424383e646ec05c8e7b199239747308e511cee135c0db8e6f053a151400f80530ef639b42ef84091cca112c13485cd2e520db4121432ba3765a3214ec0b91cf64814731810700fa0924134874e8503139417296fc845f461c73441c7abea39841838e71088a28b4734952d00da0034029921925fe034c0f59137025739bc9ef8e791cc20c1c738808f0cee0b4403684c700d63d2c0ad95f502561bc40b48e5d036e0fec38a886110ce214a094ce6f02523992095ce6107f64c42094d0b50e4504960e281c72e21048673c826723625cd205fce5d0386367a05cc0b91cd239e434084df02b602fc06580cd01a2041c7308dd502423994092812b1cce04a411781bb2dd239da117c36d04ba0fec1178e6d007e51848d586ff0ec25c8a117c2cd23760db49348e6303da0974006805f25fe00d4738840f1cde13343b48002825339a47308dd51cca04a472e800d02b6058a095c0b91cd239e405f8e61020e375426f8681024239940948e5d001a056c90480b91cd20b3412e83fb2376445c3a4875b053a0c0a094c3790fcd0496b7180be8243034409040bf817e39d2090c5e30ce103062079464817f1a0426f85151cd2168473b8e610fca06ec1fd80c11cca02fc2e68606819338e46ea40c19cd246ec0ad807105de178c9de8f4504c619b412496ec817f46ec0ad8069059a09449e793031cce375404682eb00da039a05cce7909be339c05c91870bc23754737845b2b1639b205cce7909be1a04849402987061c62011c10922f50056006802b003600b40478e711cf2133473785e127ad00360ad8029004600c400a8e5d050239bc05f8e5f001a130c26a84d3099a131c73d8e771ce239cc2b184892372398419f82ef05ca0bc47328e691cd63944a198dd4801b0324732800d1cee0a04737815b1cea02e47a591bb018239cc73480e50b420f0c17282df0b1639ec73385cf1ea6180409040b9802a397405c81b71cc102e600a8e5d019239941bc8125002a397405c810d2286003473b80bf1cbe008c014815b010e39c4271856323d2039a092c00d1cee02fc72f815b01ca04940438e710ac6164a092c0150c4a3972064c00d1cee03241738e6705de39ec04280b905c239a48dd80151cba019c1768e6b03861c5c3c781210f8e1cdc072815b1cc20fd40e191e0824302fc72f82811cde15442b187fd1ce103260648dd5017e397c0948031003a008c014802f19ce57d411f82412322177473c40c9850239bc22e800d1cee030405f8e5f050239bc00a8e5d00ce02e40868031004600a4017815b1ce6137473080e7036e041c6ea8e750b42162c2a885631ce2021c206870f0e1a1e2401f803d08da39b4731849310d10306011802902b603a47a580e709ba39ca006c02f001a399406082ed01920db411f81212376479a090c0bf1cbe03041db8e67010a005472e81c5050239bc2a280b9021a451a064c00d1cca030417680151cba07141408e6f0a8a02fc72f80b9021a03248be80852a2d032601791bb0256032473440c1801a39940178e6b024203048dd8e6905c204ac064c5cd216d030673582811cde043400a8e5d024207142a280b922fa030436d400d870e032473482811cde08bc73d85cf024a005472e81c50a8a02e4086812b001a45f2092c2811cde005472e810d05be0b8c7338e6b06f6049479e422f819239a400a8e5d038a0a0473785450172043417285f3228e030605f8e5f006202140438e67018239c2064c0151cba07141408e6f0a8a02e408691bb1cc2451c0428e67017e397c1408e6f002a397408683b71cd60dec79e8771251503062728627031a124205fc2811cde005472e80b90106176473491bb017e39dc2698dee817f030473580290bb2008c2af832b045e) (q (ReplayFast.packedGroup 6 0x8be21194ca83e724440b641c7a5ae242499a95f282ff074c2c8415b8c720a3c3184157a75a10d4095c0350b820a54094c47f24bd049601a906d1555048631b863f022d032608180aa818f18fc60340c58d661aac1c640bf833e42b205ec553225102ee1728685066102e6205932e8053016497f40158cd219c42728630801b11e4005c637250d001e25693568007000c72e800b2e4d000e00380e90196002c6ea800d02b6058c0148e69000639941c18389070239ac12e96dd0df21dbc1b683d72e263982001c0151cde002c6ea8305005239a4166800b1baa094c006815b02c602ec1b6800701d208b4001878b017a39e437c96f11cc100a61218015800e034c0058dd5242a0054b7a810a802b00340ad8163000e03a406980cd001637546738109072639a4843923f23a60b3c2dd86d102523992003c0c51cde005400384e7045e39da003c0071ce60314737800b2dd6375200ac0071ce6002c6ea9439002a0314737812100523994166800b1baa46ec032840f0172458c04396e481730314737844f0e92002c6ea8065024246ec00a80291cca0b340628e6f09c239c4043870f0e5a094c2738e77269a1d5c0038e7309d239ec33b830907d2039405c8e6702b602fc73583e706da0edc1138e5f0022031c0bf40bf824200a473282cd2376002c6ea8065018a39bc2708e7109ce39dc9a68757000e39cc2748e7b0cee4f8205cc0071ce600540628e6f024200a473282cd0016375412991bb00ca07a4a1193530b9a1d5422f8e6d081e24b49338e711cf6185414240078172031473780070b9a48fa003c0bf1ce239ec0628e6f09b6056c039800701924ca47338615005239940f48121059a002c6ea82530e6a4582003c0bf1ce2021c00381210052399416691bb017e39c4043800b1baa019400a80c51cde094c2e6908f1cda00fc8884007802a04840148e65059a002c6ea82532376019400340c98efe39aa05fc0c5292900560628e6f002a39ec26896e4802b049473b81210052399416691bb0016375412980c9017e39ac0628e6f00e600549254125824200a473282cd2376002c6ea8253019202fc73580c51cde01cc0ad84c909ae133c7398e7b1ce20bc48a840c9801a056c09540c5801a056c09280c5019204ae05d8162824b055c73981251cea50f47304125805239940ab8e73024a0484166800b1baa094c8dd800d02b603240b1836d000504962e780b91cf5032609080291cca002c0644029801637540928e7324e60494739802901ca002c6ea8e791f3250e2092ce79024a4674737412580520b9c733808505da39ac1778e7b059204848dd800b1baa019426a81c7024a39c48e28411094e4224308843d1c9e017c38a8e630eaa4c62092c02905da39ac1738e6705de39ec09091bb05ea1854092824904c608ea092c02905ce399c1778e7b0c2a071c09582ed1cd604848dd82f5024a07cc11dc75107ea39820f9c1eb00be5454a4941c780160dec6ea412b80520bbc17380e501ae01c4090800b1baa179c2ee8237047604ac738837b06564d1c8e2412b9cf6399c17a800b1baa11a430a8633024a116c736812b1cc60afc14d8a1082570034673805f26460d0c10f4125801609746ea402980e204840058dd502b6049473991511ce204ac737825d005104ae0928e7300e2056c26d80e7005a39e42f4926e8053049473980710242056c23480291cee13747a280e71cce02e473d8615025613740058dd52df21452095c0b91cf2399c8dd86750d0e45dc3178e6304c6217a014c1251ce6048473c80b91cf608bc168840d099a021c8dd800b1baa0194006815b22c61de409587f908963974014964082570b448dd800b1baa019494c86f90b9a4d44ac98e62824b39e409281c680270b2c0094125824246ec0058dd500ca17a49ea922b1cc639dc01e8259099204ac73d91b105a2091c092892d1ce2021c888412b8bd2056c27481f2824339a473c82430256399417085e9024104ae0058dd504aa0e147398e69048601cc095800b1baa056c1c38e63084e399c8b0874722de11441e18e71011e039c17282e31cf639ac26582d487870e1c73184271cce39a409591610e8e45bc22883c3070a39cc12180731cf2002c6ea815b08d2131416a8e6b05c6039c42e85db0bc218cc73d861510bd11460f482d3010a0f0c1c28e731cd2090c0058dd500ca039426184e709c213a473b8e711cf60a0c84691ae884f0e147398e691cf2002c6ea91df28710e1e1c28e731cd2090c039812b001637540ad838687870e147398e69048601cc0958e79001637540ad824904da099c7318e65070f0e1c37c878b03ce4f6c7338e7b09d2473a1c3c00b1baa3d2c8da43859cd2056c73c824309b60e1c1c28e64870f099c17085e927790e1673c824309b602e473d815b00e6473c73382d72662124c0f48d7f095212c47388e6d09a21854205846f0f1a1d54142437b88b639b2195c4a70a250c1e16f93ee853b503c88582c4848739bc0058dd52e1e04ac12196791cf1090e73c800b1baa092413682671cc6399401e82431cf64f6c3c586f928c23982121c00b053a3752095c00b1baa04ac73282431cde0c162e78e7b053b02e4b8742438b9a090c91f8e728487002c6ea85cd08be1424736422f837639820f9c07301ce00b422b412b8b9a39e4133812b0c1639ca095c5cd0256) (ReplayFast.packedGroup 6 0x13f49fb4133a59e1acc35a852b0c5618e400586330bb2150477983b307724d5c80e8f631d6606fc0994a1780e6113c06c8a27214e139c96780d308a65684843854d088a285c5788a6d15e2294c54a8a2d14352a562bb84f5184d294e87688070f06294c2304a6d8d6a21741c285410692108c52b967b27ed295e27e84f7185d294e51683590aee10ac6134a2dacd6324a513c13b028a00d250bd2cf0a9a1ad40058a170a82109c2118c5f23ae286c2bb8baf18fa31d436595489437324c5788c732d9a325a50bc53b028a050425d8e0f09712846ae590d28ef345543bc49f38d92566a187c6c1061d271e31a89c693df1334a01474f82121d3a4f5c2ad2ba119b6170866c93370414acf492180a234ea140c08f050102ee08480ba92330994a0648b98c76573a45ac4e51c7521a6126950a90c301c47a2485f8c7a4b6a42ec6352b8d211e0408e8490831aec42346ed80ce1bb21a5c34b28d920ee31d95108e3b103c20c85408e2b429ca3384bc82fb5324420413382fa1c7409941c380ce070c38a481381de5082401c56321490cae356948c86430c841959024848b0bb412247fd8b5e534a3fdc4312c41166e9c787c10f861f2c4019551276914962928b6d16ae15dc5c1859b0a4a2db48c990ec8b372d5c2928b6d0aee166c5938b8307e620422aac5990aaa13b423484b88fcb146c968478d85ea13b433f477f8aee4fd23bcd07f022d166e2cd8b81170614945b68b570aee1b2487f476d864610122cdc52525821de20cbd1a3032e27ca1bdc51929ea0dea277d0ed10121f14408946905ba55b4277859b0eda3b423bec4fd224514960ee8b8288eb1934a97953087bf1e34a7c41dd8d7e1df42b881dd17020f7c5a486d50ffe2d5c3bf90750a362044593876f0a4a54c41e98d9b02a211d23bfd6b70ef91496593839f16261dbc0ee8b810efa15c457982a90c9a1dfa23ac38b04722dea1efc54d0efa149409d814507be05d40e887fb164e0e7c58986b90efa15c40ee8b81116a22e42d584ed09ba164c290893f069211d43f247fb8a9a22d445c892087bf14940a2854d116a22e43fd83df16260e7c4908b268ff7422c2d543df8ff614940b2854d0efa15c40ee88b5117201ec3fe86010b560f7c28947fd964e20441e983f3174e0e2c1338fa68ff715348c7877c8a4b15343be857103ba2e0445a88b91076150c29f817702e2104c292805303a24f1c01a8593220213acaa28b7b0c9a51a23fcc14102ed1e7e2a692c68f23429c8fe468b88b21a2a3becb5717061df468586c90f222e0c36a88070dea0774a518b808efb1e440ee8b8117061f9c40386f50efa528c59343df87c20f7c19f477d97061f9c3ff90750d921df459c879103ba0fa43cf857f16c6530c84088b68f3f0ea4370879f144d1f9e36486d48f3f1e7c5c047e5a18e2dea3cfd0c70eff0f4c3bf477da9661df23c8c4ed0b4d1deea79960883bb07745c1468788a640fa0eec68703ba2dd4a6f8b39126e1dea343c63b16ea2ce434381dd0b491e36a9c85c48eff51cc5bd477ba1fa2d220eec77b0a0e2ce40ee877d96922e0c49b8b7483bb1ae40ee86d88ef707743bd868f170643b440087cb0efa18145ba8b7b0b5e171421694ab16911df65c190ed0ffe41d42b890f507a610043b7477b8c865abc5c1468b8b5e17420eec57117062d5c31d8b3916ea0774343c9370a9a2d220eec6c916ea18f454a863b1672165433a85ab0d161a1c21583cf106a20448098fa7040603e40ee432b865640e23bcca95079e045c4cd4247848e41a41dd477380be21ac1104771887210fc02c84bc8edf1e4490e8a2707522c9a3b4cce90ed22e5c1d28bd08ed30e5c1cd8c208eab1d5465f865119811d56323864d19791d46040806522b91d3e26f8a168e4f09341bc92810e4e51da3a6c41513751d0e0dd81b9102114be323852f276d1cfe318862b05d619c239ad38d0cf10b5632682d48dcb0a540fe424785da091a30bc1cb07cd07a60f486e4826311ac09886168e6703fc0b6473182521ac483b40c5818a17ea397c4232d991cb65ae8b3308d62db2395d1ff24491ca676b8f6d1d263c547e18fc5092e3c720eec1dd10091c8e216842b18451c7e0e981ad09d606242c9471981da03ac703457b836e46aa277c4ef0af655b205cc4d101711b6e36d870d14ad1c5e20d844e8e1f06dc911449989361264805470d8852294a374c05d24691b6e2168a528d5745cc9db466d84ca0902329c0f528c20fecb48462984b249f2312c1ad00aa06aa311c05b00ae06ba305d051205e117c72b4601ae3a0e2a221c449088643da2f9c1470a7e1ad429185252a8e0da22f3c34112fa440a2efc11b031d176e4f58ece8bb313f427a8c308b2f5a845a8458b9f6e09541268e1c8abf06249f89349035915662c391ee89e718dca0344d38b8204a2267c639051e0b121c9c4f90cf105260a48392899318f41099556895b148c7c344918c6a571c9a3909127c511460b083492a4d112e32f9244884f10dc2a04415a6de4992205c34102860da21ebc14906d10f0e31f82c68727085c1b5438996022bd427c8aca870f31dc2bb8c94870b593464c437b8d5a1ad41c7432b8642117c72243058c7a18fc28942e788d64c1c2ac42d58b5e246215fc635082a18aa14dc2d328450a1621195488487191433c41c78692071a11dc51f15b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb408380d3019e426443f942718fa0df40fb8c0f1906309c536841d082612ec1db85930179320e130805103d631d411f4c7d85a20b7474d8f7b20024a440b58ee08187426406182dd05a231f4adc8169200131f6130805103d608fc84c8c779e4e31d60b595148187014413081eb047e42640618c771e55030e1308299018621fc1678c7502d205ac7848e831d8601040cf83fb247531d67a795b9203d0e0614c826100a207ac11f836d213221fc63e8c752b720e041dd4c7d98fa0b5c1688f771d2e3fc4948816b1db931f663d82cb1ff63a647bc816b25223b7a63dd0151d463e0c0b592911dd131d684c8c751e460b2c7954c7984c201440f5823f18ef0594a8a4c75a1320b7416b82d11e4256e47f74c73986207da619c08322a5107604786b7083a29b2618c08b20f6303c2ef40b98f1202e205ed009200a4044806900f1eae125405e4c2f8cee3e82385d0390cee402217cc2f905fe2c0204cc70b013130ae8368540984f3a7c7bf92911dc9290e6138c2b17fe0e845214c2b873e0e745354c2794662edc1d48b8a98471b441a0838e982f147c5f24c0f8d6e29262948527006928de5248bcb146e0ea45c84a49949229e41ce8c1894930e841cf8a4892d725ac60789a107422712607c39d075226c24b5c96912e20e7c4b5419980820662603c051043d25f620e897c97eb4a447714bbba2f22f825d8c6d103d617e410f85bb0e990bf65408a1305fa29425d7c25b28c12e5e0ad84e525752e0e5c183c5079a26ca5c1cb19079226325c0c07b02152dee286869296eb32ac2bb8c8896db57dc6fe81b71bcd2d8e31c85c1051a18b25abc5a10a1d2d26147915a848308441b5400f84d247742f48033001e03441204621811a188259cc0f500ca0b4426a9110964f16fc2e08a2696270de47d64af3a06a3fcc30a902895bf06ec0e28f0695bb019c0348f1e847f01f4068823e952b0de47974a6d80da013cb144a578b7e121c3194a55839e10048d44199822206649144a538076518208fc6b706ce047c9914539868243bc35b8539246928b608485149437141c34b84bd0202284250bc6af0d6617ea508c4bd28aa12e2493d0c1124e11824fcc28d0b824efa005c47f00151b3628f85730d99279632189f293ab13e433f49d3a862455c8b54959803656b2492c0310042053a491c05f22bd20be105821300691ec607593708f5b41d49a2472d93aa2cd2309ca7918320e8c5bc45d99a2a0e9467f44ef8a0e1a5a247c9f527350f5660b882f16ed0ee65bb94bf19750ecea5f8b76853b048cb5841bf849a489a058c34f0161066e28f829c826715dc9c740b1a14e113c06980d908a656842a686b30d6a11140398a270266066c315885d0c72002c31980b1077215040d683430692108c0df83b315ea0f3c4fc43b38766147c57385730a8e1ebc3e189030b3213d44e943b395c20f3c4f241bf837e0f5435f83b319120ecc41a8adf040e2d621eacbb107362d4214ec57f0a8d066e099854d00e6113c06c8a270e5a066c14e848f066e111428f86c30afe151c3d687b10f6a1fdc40d94090c26419214ec48f0d6a0a7435f8c7f07aa552214ec6bf089e139c07280d908a6568484390a700e615d435a90ff2bae13bca66950318522b145dd9469053a181452a44ef8a820a14644448f88a617342478c831246249435f857521fe13ba247c445037f1b0c28f857f142d066e22985cd089e130c222819b12ba323c4ac8cb30a3e15cc36485470f5a1ec43d787b510361f0c8d1918913e621f42cc82dd037e03ec27e937c8337429c22784e7259e03648438337088a01cc0cd851f091e2bc436485470f5a53ac656448f80e6429c843844f01b2139c0cd86c90ae6147c19b86b5088a01cc24785470f5a57143fb84270b6230ea0cdd2cf0d6a321c2ec819a8e5b113c06c86b500e61764853844f09ce4b3c8438337088a1cb45088a1b145a1b0c28f85730a8e1eb43d887b50fee206c8338613281128b635f8575145a2f541f7c81107de145a516c5752bad286e2228a1b185615d48614a1b8d86147c2b98a178a8e1ec49744a118336147c2b98a1118824e3c36494fa8337066c6168af12b6928462b9851f0d92123c2a38be10f62206c476834917451cb6853844f09ce4b3c222872d1966321c5788c370d92123a396d0a7089e139c96784451422320c607857f0d7e147c2a387ad0f6a41941cf83a50e5a0d045e14a1194222fd41d28b5106820e7c5d84a11866e1114361851f142215fc2a387ad0fee16c461a4a118d861114508448f8a3e123a508c51f0afe123e2479378826701cc22780d9144e429c27392cf08a656842a68445026631cc64d86bf142221740058c99145a295c9fb4a11a59e1ad464b8c932d9a0f562118540853b1acc35785fb0d2a412c30a8ffd052e4f241a495c50c7a132414e4133a14e113c2738073210e568406c8a27142e114c099885d07aa038c07292cf10ba153450840b1a6ae55940584a1186860d241a894c9299a045c0c793ff14210f5696780e50d6a329c63e86c91436294c2138c3309ea4fd482386151fee0a5c1a494cd07a9294e06c95c49437036435a905709ea30cc2ecc4272b8904ce853844f09ce4b3c06984532b42421c09985d9194e32a427e864720ad1766853844f09ce4b3c35a84450d7e150421183b3194a31ecb668c9e8767) (ReplayFast.packedGroup 6 0x17b648f89a91215172687b88010f961e8c2e445dd90b64b7c42c45c983fe4bcc48d92df120d15861e4882683bb0f2442141d5abe201bc038945f07160f4c467832b06e2565c1a483910d7a07540ee83a512a624a42a68449122a158496f87a120ea1eac3708d1f268a066c2b889610c861944498895b0c6a15a41db862c83bb22fc45788a121ee442440888010a9a190c328857f0f46227c0ee88a52c1213cc44b456180de01b49fe437191e6158444793c300de01c41c583d306e223c4a8c959711cd16a61288e168ac34bbc85588e303fe051c46d842d0b961f443d490c111b9154e31e92fc8a730ddc1ba8f1e86e72a547e8437186e6239c1b893c3111e42ac97790dd03fe04b446d88e3085a16bca5285c886e30dc446a437380e201bc1b9959711890dce1b888f300e601c403686c50742214430285ff04ee16e40ff837311c50dc647980df00e201b401386bd06e2239c36888c50742214430295e704ee238c32d81ff06e7420c475437186e20754037806d120a05d21b8c8dd11e61a8c038806f06e20e2c1e991090ca224d4475437188921af4039807100de23141b88fdb1e2e15341b9853886e31124039806f06f20dc479d854d0a73238c46d85af085a146c9c344ff89e61ac497144f18d6a292414a83c089c3554c43b8a90893326141e68a96883b1b0c3628aa1079e269a209cfcb04aa38c21a3c14706d634bc1a38405213243bc0b696b108010e3e35986af0d6a17fcb18948e87034b04307437d84c65a8a1b4c42b1069049e09381c1a04e4db472341279ca640b422d903a823f06ac0d8930f0e6502f632484f10cf102c60589087089e039406980bc823b2bc40fb83a52b6102f62fa800f0d2a09944cd868f27a61954a2d40b18bea02f4007806d023a01e413282330162022401a90a7089e421c26184e7023e1b5c35c84b9250a06442d3854f030a070208fc11d214e421c0368079046602c404480350bde17dc05e8a6d024e047a0e0c035021a40bc8098f6720a2417482d904901fa0b442a981c1092a1b9a08fc1ab250a47f48b440b1889e0474270823300f242a427384db01c608e405e80b102ca05a49e3930f02460b646898dbd1b92369c67e8dc123f234e2058c11d046601e406c85ef0bee003c03680b102d6372c53640b18466136c27380d902e202c408f4261968a10a459a411fad6a05c2058c6b9016241b416c411d823a047c47d891883ef5754aac8b5c823f07dc08e837d047a17bc2fb8051001e047c1b48260823f05ac6e5811e84c304740fb887f017a003c0289087070617d41b6838f04c20e047c08ee71e52401c85384991e390e3e85387288703095c1c783811e8e3d4479b90a7093619dc25d8a5a871f095c76a8fa9185e0d7c514438180ce0a9c12b808107f606dc9488ef51dfa132c88942619d42000c7478e931d020fec0db8257227d07de028811d089e034c03e840b09ce421c00785f707fe07dc0b4823f86920e3a0fbc5a92bde288208fc04f2e0229b208ec44f01ca034c9f240bd881e014c03680bd0a12047411c823d00fa032c0af8034823b014c20780bd0a12596422780e302c6048c9e382d8817b14240299659081e01b421f921501b2034c03e823320da0b6451380b102e1014602881eb04c2509c03e823f01a257fc05e86d1019601b4603834108361d3205ec1eb00a2098411f807d01a257fc36881070196509c03680bd0bc617b408e834125de047c0b581d7a05e40fc22c9050823b01440f58261043d026604c84fe817b02f4130805100fa041c074909910fe07dc033811d03ae104c0b58ea920123e5c8208081036e0fec38584cb07024502209c05104c207aca8a823e83af04740fb826100a201f40f5823f06da041c43f8ea720723e540b58eed07024a4208ec26100a201f406895ff00da032c0f5823f1762509c43f909901d2041c1b686d10bba02f420e81f708265454033816b201e414c7cf8eb114da047426a83fb036e02043e38c33229a1cdc7b0854503ae413c0c889570ac2108220ed42703d614e410f441388b2131c0fb8151017a0984028807d01a257fc03680cb03d608fc5d885dd0da20db40749427043e54541a090f3184605ac6398f911eb606dc61941f780a209840f5823f213231e463b806d00a2098403e80d12bfe032c0f5823f176202f40fb8c7518f201ac130805100fa0344aff85dd03d608fc368810701d2032c43f94271cfe3d3c7a18f050102135433b817114da0fec209837d22b2116479a441398463cb410c81b9053245020fbd09903ee3c940b4900883ef07dc1c0c299124107de05e826100a201f408380e910fe07dc79d8f411e0239f479c816b0cee3b0494683fb0ebe1c220fbc261213221fcadc816502d22e9c7778ea920363e5c0cf93a0817b098402881eb047e0db484c887f017a248414c838103ee56e40b4901b059e40221c0c38105a23ab48208f9d252205ac7784381a0123df474e816b17e907de7a082d11e49030e8f485a8817b2484036805104c201f406895ff019607ac11f8bb106da426443f8299018602f463d82cf04c221fc028807d020e07ac11f836d053207dc06895ff0bba1b44065942700da54540b5811d203e0df49918459206107de8298fa31d6e05ac9488ef6817b0b44061806d00a2098403e80d12bfe032c0f5823f17620e0414c85dd0da2)) (q (ReplayFast.packedGroup 6 0x32fa673c4010b4a21cc2d54cc982ca0caa660c0e1019e0cba65fc90b298d32f62c385a699531434282926098a7314c1c54ca79d723d940ca8fa498a74d6c629862c87cb05841f2838a994b0f846174c9f8a16140c0734c9b8d7205042a685430b56507c64ccd6f0361325e1e390ea992b0e945a341db83b6306a649d3dd1235320e1e2957e98fb0c6ca1b456f922615ba5aac3a516a931eea688c928307060c9d74c79868249949fc838c98ef50042fc4c75819e5722639c0cf2c59317e31a865b0d1d30c635c887111b930be0b0838a87c70f8c1f280e698571b5c34b4a1b8c76286a613cc230a7e14f421a890a9847148c438890b086e150a607c5bd181d30562c881cd0ad905be90c816e981f1ac42dd890b0a7d087e160821f0585301e0ae91a897eb18ecac84bd9abba14fa5d8c5fb0bfa16ec9104929828224a20f8c52103e12d760e980e6964f4f045fe4b1386460ff22c2c57f0a3e0e341c883d302a20aa2062c6d105c60b94062434d869a5122240c5850ace5b0c2d38481090a3b2a0f8c6b9034a07c256cd4e316a52b36ac3899695430f241e68b2288170854205480b868243bc4058364952b304c1d28b7294db141c0ee80c717b2501252dc48702b52926323839290b30d0c0a492fb030a2162513c47f1171283e32d92e68be715342f944ef8c7613ba4fbc4870c5526ee86785a6934f02a40d649858c8e1d32483d361120e16924b0c6650cce039a10fc057043d256e19490da85e708d417946e7a56a1ae4373495786460c4407347bd8f921ef4b234953828e34c24a4c14721dd2516185831901cd25060c0830c92630754319478d8f1a5012494c14b0249248638e925a923f01640d844ad8d6212b2278c1cb0355006600c84f09237006461546218032188248cc0191861245600c8c0e92270064524490d80322c9a417c019105d242e00c8a26920f006498249058032563a395c0190e5517ce00c85f291ef006456645e78032179a479c01921a1112e00c844a91e300648a84029803200a2475c0192645239e00c909c80470064011412580320492471c0192d95237600c919091b70064b6348d580325b62469c0192145233e00c95ec861b006418648cd803227da465c0191375231600c9382917f006497f48af8032283a452c0191d210cfe00c833e895f006425748a18032317a433c01910cd227e00c95c4912f0064ae6488f80324ca2444c019299d220e00c91cc90ef006492548738032493218ac0190629202e00c880a81cf00640734035803200d2438c01920d9218ea0f89350091216e9aa936a90b3075495d4857a0fe455402447fd88621ff2428c0190b4e008c202484d8dea528a424c13f25e9210e34e938a8ab70fec76241af8152543c0d784690ab5209e35d92428ebf1a4c0ae9242858b18fc05482c48e9b1bd4b15867a8e6710d421b812a8e531ae449a4709803241dc0c692e308fe18d41db872b0c5e492c28585ef813612f22f6c28f121a056a0abc01902ae10dc9d6448b891624222eec6b5121117260808330860b0c141db907686e313ac2c843058c6e11fc094862f0b7248c20f7d2e30d6207ba10cc1ff025a0daa0f7c47f02520edc2b541e18032292496580348257006421e9077031a04aa0edc3a50a49075600c91fe81bf149c2b340dd8272036e00c8ad8819b006410695470b7e303a039c01910e24b5c1458a4880e310d429e406f847a3052036c45b1fa9009e5898f0b1e190066036806f004e006442d86c30daa20043d181ef025a08642ee401980de00640ed826d0e5101be00c81db00de09b4855801900da43b40ed81d500de0c5c0f7812d06e201c444f83cb10e501c640386f510021e8c29b842d03aa0c9403886d903aa23dc4a286370b3a2502038c2f500e65af4a6c894480df009c03681ef025a0dc442d89a910b101b60ed802710c6075418b88830bde0f2c45f4025885a3c3a00cc06f03b607540138863062e01c40368277003200942f7822080df075420080cd0b9201bc03683d302da4374096807300e2036c46f85fc81b717b40ea86bb03b6009c87b951910021e8c06d83252486216442d960910ad036e48988d2819b075406680db2d6e169a066c1db03aa01c40368019004a552c0ed802701be03740668849073621340f086d924ae0c1419745618c6e4bf210cc14701b5076e20281d4804f07540ed8249004e0064012840504324b044418949043a1584101940b21fa1b6448a843f2b010866124807100da0064012860f0b161c2410f41db83aa0e8420081db07b223320edc733074201b4037816d025a1b0c0ed953f1195076e1d083a703b60924384926483b7075444481e10db2101410c863d03b51cce1b8806f00da036c0a3816c8e13075400c80250e124bf2394d0ab01b51c2e1258cce8e13101415c821c8433092406e80cd00e201b400c8025065e0864344858a8dcf24d408b46498c7218b20f0c07100de5bba0edc8cf0492037c06e807300e201b431c82b90cde162ca928608816f078405b81da8bef116c7ca456183aa01c40368019004a38cc9f6858a87bf10b42d783de86e31534af841dd81520f0a0a6c14d258a15020eac37103aa07742fb839f06864a842b045f783aa17be85592ef21ba07fc0968915129210b4b1a853683bb0dc40ea85c921e607722e4d2ef025a42ac9f590dd0b92) (q (ReplayFast.packedGroup 6 0x2ed45e1814102662e7c97a811682671b0c36a8133101108ce43f81f2845f08cc2bc8233067a08ba120c849009108ce11988ff2982054a119c2331906054c00b8233108615340a08d390e5e150a119c01707de09041198017103a260c1e4961b297225aa4c1d4c1172120765c483c907522694b678a30848308cc00b833d04820fbe08b89a084670fbc00b881d0fb61f2c1198af90b624edc9b5842303fe1874421433d8d860cf2421caa31da62c0a1f7c3ef002e210c86e89829343270c4d0498393060f244d189ab126e26924c1cb87172224dc5c44843ac360fba099c7c502650fbe42180170d7e0f145848b0d0aee0fba421c017170e2e44ae085f2802f0e7c00b45358f961e8c2e2869d0a69005e00b8a3f0742260c526436190860d8251fc0171939244627c83931d8a52c433f92f905a206ec89a48a58fca2fb243cc42316211d361d08a3e8c9753143fd8b82802f0e7c00b416f828e24440b7459f88464bda212c0cb01ae0cc200bc017084a15e64c18a36884b005c362822f845e4b4a19ec983148508be3e5885a817b21e445240178d8a005c698894b11fd005e698839b112622344488b1d045e262c1d080bd0a9a1b14b6690830daa108c215842f084a20043ff853d091e1f2c611857903c60cf41e780168af316c42e28ad30ddd0e562d89124817b08bc36280bd07420e5436a88010f9615e4a5c8ab9277226d22bcca37277229021cad0dd017909060a38241072a381c51b40bd845e1b141d0839b0bb6262c58e8d310daa20041e78a8510121f1440386f50f962234448949b1cbe123c3b4863f09fa43fc05e874d0cfe167c2bc864b2291397e36a88010f964ee41e788ff256a2a1272ec1a11d890a161e08bc10bbd08be117813f036206ac987816d130621fa117c22f0d8a34c44a588ff0282153414285428be710acaa4416fa6c215342a185f32b8605ba728c1b101464bd43cf854d16334eec2a14b1183fe1e32453c1410a9a57aa117c6c5045e1b5440087db0f96229c72e8e5126d62c440ff8bdf15f1229e362822f0daa2004453868b17ed229e1178e5f0d8a1b5440087a30ffe0e6c96f812d1ca2229c58c4e5fac3623fa72ec7a3025a04fc1cd8b1b25be2c72345cbd52a822f8a117c6c50daa20043ed87cb028239442d89083276e08bc0ff84230d161874a4d848e9ca3045c6988241146d08be11792aa9c9f501445f80c684074354b6b820315092c6658e8b1913ae2c6a3c6c78d03b92a8e1e483c513112a7e54f9377154534a61e38a829663191c25a94ef2a362cc433c4bfb9c9e27f25d7c4fd18692c4684185b12a9207fc211861c92f70f241e3897a8247048c1b349c387920f1c4ba468b8092270a322c8271365090e322868b04852be608b897692b7153448340dd86860372170c63b12b5031617080c490b322c442c47f98a9a1fe2039d39100e5066e364819a88eb1b1c23a406f8b7a01ba568c5072cfd234e01e8bae86ff034c469429d86fe0a72555c52315552af603291108bcf1aec2f34aaf81e645fa471c08911c5233645888cc90834d94420465384ba194a314c03d0c511c36249870c953703e4b794157a6e6055a46dd5cb11b5278e31c96b893c303d4ad149d996223f9a4e0d5cb2079234e06c88d2919f572c467461d858a1874a8745b3884a16cc2e2441d93065354b0d8983068e52e485592ef083a07fc09686d510021e8c4ec9083138127664ec89e125be0f3c56d49c18f4627044f183cf27622b424f1caf9079e27f24c1d4b9068642ac95081ff130634a455c49a193420f3c54d48a78b62229a4edcbed25be2fea4e0c9db25be278a453c51b114e594a4dacab1079e26d24d9c9c113660f3c55749c1878e0f244bc498393062af41e789c093070f1c1e489829c9f273c3fd89da861708dc18582729c8b18fc050962e9c77108435685fe9c7340cc821845b1cb1385e18582749c1f10b45cd48138102204a117c22f0299381e0ff90829907051c96294c68dd30d0c35d92350dd208541b54c179ff247ec7f448a5982e2f8a06dc8a501b5232e1d088ca941b574c1e583c51419159664185652afd31eeab98a89078e2c6a119cb91078a2c3a0fec23303f92b3e27c8c7a93b32b3c1e789d89bdf191c4f94183819e060a465d5611629036e465802f01b5037606e92ee9bcf10040e7d489039e05d26eac6c51465367e10a934a83fb0a2c0fe47778eee21c24f0c9d925be27824d7c3cd135d31ee32393f2937f54a41e683c5137d1dde1458d9e8cdf137c337435986b231ea089c1130eed132605184c88adf062c2b74c97831632042b586b5266932060c5856c972701142b5438f8d520e3a1c3c3870aea320255ccc97157226f2588cb1107364ea2588cb93074a2c424c0cdd513020f1c4df4dd587920f3c55d4dbd83a610026cfc23327b91a5634a910b0bf92e2e1d28b8a8c2f0d0c8558d9f0c2e42ea6cfc34321564acc1dd4d9b87ba4ada55fc63f21f92a5e55f83c7078a2a5a08fc141023d2ae61e78ab88dbf1afc36f4c99993216aa67fd45116c9126624c8cff079e26726bfd2b72176072c8744d3b879e0f245064d3997160e94584450181c20f7428049c3ac8a270a698c39b138534be47b85fa9a3f0f744334d1581fe06c2685c0a10979341602b805b036133fe1a983cb093133a65de85668b6f0d242db4cbf90e2) (ReplayFast.packedGroup 6 0x32c06b832e818b42ac9b480c481b7023c23e80da841b429cad08632818b42ac10890fb080a031420941138a26137c47880d912610316108831104be0c8c280820d1b3e0924062854f0ac2100414e84390272059c45880db07d2170408981272456169a089d1710a2648fc5ab958309be120c71c81e10bbe0d8c3718e291c8e37e47268e5b1c02173c08946e388b63e6c7af92331d5517062e08127089a22ba2e0c5132b061fc426f85fc8a03260c108c2112156140438b829d0272050c06286352582101420086e30cba1a1432d8455114e1d742e048a7811a347a2e0d2250b8208723aed6df024d1c5e0628501215618d4202829d25821a0c02d81390dc751c41c14501a15622c406292ef00b604e40ea8501214e0d0c35d963b0c6623349a1450191620314977805b0272075430783430d7658ec6cd83c10bbe04a421c86d90c72249c09343e1802a18b21dace0f17390e0e316862f011e07521a2d1971f9a100a19dc05d087d031606287170a02031435d829d0676050c9328365068a0fa496090fb080a10041949197076a02ac2c5924308721b6c1b1cf931eba3a949198e3c8677031414e90fb06750a7614e84008677140406283e92582100419d817507c20d4c1c1433b8d760314202854f0a024b0492b836300b6169c915833a86c7031428092c1080a153c371836300b61aec92b875d114e2336ad085f10835229e06284052582140402d86bb24ae0cea3aec5fd0b4e139c10e8033089d0cee19d81268e2f4da41b5804f21f62e42337c2d70961140620280c50d124bf2258c0ed225d11d623a837906ea3cb223acf1b1f9d0c2618491b300ed10561bc8b9c842b4d0c21040c589620312108d369172903168558211018a100414e840506221db49cc88b106c61aec28090bb119a19bcb5385de842342ac2a780c5042a10541088501291110561088d9f04920fa41a9836d07561d8437f8bf9015645c487c950d04f101b60368ad2842b42ac4c180c58eba031420a821524ca0f8220ac40508020b8c19780cb19cd08563ae80c507c208543ae90ef025a11d4307875d018a1b441a0841507d20d4c8f58c7907220e0e1c18e56818b1d7406292651bcd0316062875d0c1e4f1421c871688eb19a4307905d0eaa1afc36a88010f461c5c211853708ea31b2062c75d1bce183c06284048ebb1d74855433b867610fa443ca05079e2bfa3aec75d0a9e101420082e307a62a8c1978109110d1d760ff8215191e31bc2bc8cb88e2f40bc72b93d108be48fc8284215842a12c69b490aa89530de47a64215842a42aa1c1c36d21720e0c7f48255182d107635d88b1068624521f0c1cf147e0ff21d8c0f5059a0c0c3ad86fd0e92541a10ac413173e0844106821507621074124875d07d21aec1a9854f080a10048b8829d21720d8c1f08439246a5b7c28492fd0962169caec86d3134a0db41d587610dfe26aa1f0c401053a04e420283110eda1074124875d0d760f84254466f8db20cfc32044a98da619a438b81270db2190425489a515e6116c45343e18a9e100414e81670eba0fa41a9836d07c219a433781270756429c3b089a50dfe270a337c3ab0ec21bfc3b3873b0b2a168447888dd15be19ba5cfc3b10eba101420082e3053a016c551821d065e47ac0198109176a10fc229812695472ea4202475d8c0e107430743b1876242aa337caa313490ec65e38215041a084462584050802426412f829d21720d8c1d8841391f6379a1d8c3e908020a742ca835304920ec43b3873b173e059c20987550cd23ea47a88e5b01e6506a209c401053a04e4202876d01562e7c3378b9f082519be854844f0eba17f2209c3110b2a09241f486bb06a616ec62784130872103c97e85fd096257642d344138d5a00b41d887610dfe1d9c39d841318ba19bc85387f1134a06cc551c7b115463a3a625d369189531762dd85fd29da1082627c7170bfd312e2a78bc7173e05d4625827907fa54340e74c4b8a9e0fa41a98bc704920ec43b086ff173e45c45fcce570f623aea5e3d369080a1004171829d00b62e7c5d4821d065e00cc0698109087e113c0934bc3855658125dac21d065e00cc069931f2bcd2ea635d82b90db1104e09390a70be2104c4d240c5818a313c32a4a2d89b628b25cfd0ab1306183a5cac36b009e2e46a54807c94ab179438bc41b21521c5a51fc17514aa5222209c127214e104c51f89c2882709542098fed0c2a3f82588c2551fd92c0e12e825b04aa3eaa493c92708092b4e7128e2108b2388a14ec367053a05b2036c06d08be11747e9406d80da3f62551c0f303bd293622f845b1e7128fe37f87610761270e3d88eb508be3a924d5c7b1114e117475a49a59c9a38c430a8e5a930709b4202472f89fa1cba001c7b1247a000a493c10924ed237682f8ffd0c2a412a453d045206e18547fa481da0ba404c33b9050870b59341c2477b89ea310a1c2cc850afe0e12397d6250cfd11d662e8c4b14c631ac632857708e915e6216963529f11256214892681874d5c47e80c287df1f2c3ed93b72c46128a19ec1411ca1090699088f711b908be36086c317f104ce24a849b1d5d005e00b822f172a04cc1e489ac8267005c1178bc70266090419e4133845e005c5cf8133176a229c3bd8ba8867b08bc64e4133845e005c5da86c317861b54404813329ba2ea2099c22f002e)))) (q (q (ReplayFast.packedGroup 6 0x121c39540dd870602340ea89f70069033606690f301b9102e2d785d281bb03341a086bb081622c497780dd027215bc368823928e623dc20d83d311be180a2b7d0ab018a07fc35f86d510021f2c55c92f313011566358946a8a7f18dc87e4515a2662dea1b1caed06c62b02288c92d24564b3a1b1caed06c513fe7048f8d08be17da26cc0e1052e2f0225dc5710c8613fa258c55901cd12a61dd8bc107cd113626d95848843042493a960f0661107660f83c91409105e29f86ad24a910569a1923f0d1d104e01c8652876b32bca4442d99f0a0fec7ff40cdac360332164c1890a4e121c2b6429d81ca553a0f0c0d101a619c2099c2e50661037e21688a681b70c8413781d6819b031435d82491b3e22c41a194b901ba42ac01880cd01b604cc207841903c2455485d861701a2038416480ab149a12ec2b3930f0b42104c91f80df2912173416c909920ba41247a68fe91d763e9c809808709a206dc1bc80ef20dd0a4e99a859083c30314a5c80db019a22c406e813306861aec20d829d01c2185ca2e85f1268504ce06d80cd1162037401883431b3e031441381e1149a058c2938567026643e4209945d018a005c14986070eaa4172149c0c50ae222c406e8527215607fc01994b90b76107421086bd08460a4c40a86dd076a221a209c8810c420eea099c0cd0266036c45880dd018a00c41a181e1149a149c2b38571104e42ac0ff90dd2972367c35d85a122aa005c30b80d1015612ec21186e9110e1af414988150dba0ed632389c285271f2c20941e1818a0334a5c86bb01c22b4a099c0db019a22c406e803325de42ac86e94b90686367c062829d01c2033c0719335221e15bc0f0861728ba26ac84c826f00a2059432185bf00620d0c45886bb02661ab456f85152bde0a4a099d2ef025a0d0c35d86b70a32416c57886bf02662bc214ec0310686293429385670b220394275945d0c2d078686e854e82671b54a3488011d1a291a06dc0cd1162037401894b90686367c06280db08f6185c0708a4c819b52e445880dd21ba0d0c06286bb019a105c20c841b03c204cc36982d910ba005c5c88343215642ec98784391e6a3f5c1bc89a08267437406680df03c20d0c35d88b101ba106c20c94b91b3e031436982d9089a0a7403d8513087204ca14ec29d2b0a09e20f0c0cd01be0d0c35d88b101ba106c20c841725de4374a5c80c502d61b4c16c827903c22174189861683c310e40188aa3149a159c5ab81338fbe2ae44d989b515e6105206fc3430d7622c406e841b0bca1b4a066d0dd2972031406680df026607821b1c3c9130d078621c81e08527412456e8fa71e9a40fc7f490131d76021c26681b7059a0fec25841e18c8a25ec214902e8267037c06692ef215622c406e803321ba52e41a180c50d7605ac3ae893524ae28fc9ca8d7f048d037e06690dd087242ac0ff92ef2972031435d826f04c6037c90b832081bf10e40968167242e0a4a066d0dd087203349778d9f026622c406e8031006652e41a180c50d7607849e8807b03ae560c2898a4d09b2137406f41e182d6049c36c95830b4219040f08a4c826742ac131826f21ba10e4a5c8d9f11620374018803325de0d0c06286bb0c0e16ec09987252b065222099c439006200cc0b38363084204cc36c95830c82121c5264133887204ca1b1c43912262934ac18133876a2682066c133116203741a186bb095217041b190dd08724bbc2f5816b03ae01ec09984a91162037401890ab29720d0c6cf80c50d764c242888a4d0da6039406686168bd70d8c86e84390a9e4f421b1c8b101ba0d0c09984a921ba42ac35d826f06c61706369841a86c710e42a785c106410a4e4bd806d06c60a4c1bc85370f4e1ea43e7880921da172c5e544a9a15622c406e90dd29720314302854f095217ac20b844d10ba185c0688511285917ae2fe869500a2170698494888953196c3318616882b13dc81644138b962ae21dac41300d90a4e0368363085a10a420a41338a1e22c406e803306860a4c12390dd2972367c05992ef0b82153c14e81650872075c828902f1fd224b409984a90769170630382939162037406294b91b3e00c401990ab21ba0d0c35d84390a1e153c2e085270e4a182c84c805100f6295485385eb089a2074149801713850a4e2938a57052632040734a558b760d0c71d85fd090e22d46bf472584de295419045c1a1ba22c42a7850f0872031406e85bb215600c401994b90686367c35d8a4d0e4a162455186d9135609bc0288c4f0b8217c440e838520b526ae0e789aa973f191c6384483890609ea5ced6b305812e562ae87ea97232bcc6348429085a30ea579c42b085a30924dacab9136624dc4bdc97b13692bb61e78c0095bf075432d8aec95a7455430b4475974e11d45cc4aa381c2033c1984a4d831e254251fd5bb219609e24e1cb01079e281a4d5c343077a4c3c0ba49a588fa497a4c1d2a30ad124c6578905e924f146c5eb463389c618ca48ac4592069237631b936703a9233613d85e904e5229e35f88348ebb10e4093471781ca034c19741118222449a371cfa108ba3e6a14ed4252426182a062c0c5053a4da41b540c5827e031230fc09f0a290a76062813f0539177ea81843c8b8338ec30f85fc818b0d1c0624501ab06044a241c5e304e5107e31a865b2a6d104e1bc8363883e2934a1a8df08423) (q (ReplayFast.packedGroup 6 0x20b2418c5772ad920b635f8368891311a49d240f1a15603c217dc9a914c103c607882fb09122a841e2899689130bec0788aa113790fb6010848885f703c417d83ed24ca2e0a1f6c2fb24ca20b41e283c907da2642416c0f107da20a2415c6c30ff50fb6078897708565b34b0594c307da5312414cb1d079a26da410c81f074a2f4c4f18bd4903f2cb44f18b2e8fab526c3b742fba15603c400b82fb12ee0fb42f9c93729890bee5c182fb1365127624e839b1715127658e839f16110986ad48459285d03c607882610be61f5493284e1093a4b04b39881f074e2cd45bb8525159e2d4a40fca23079a25ba3eac2610be6031450c459b8aee166a2f9c8fb04c217cc85585368be703143ea826101e2232c49b85f3074e0e84b4b8989079e2a0c1f6898d0a4917ce130893712d228544b396970d8a0f3c50483ed0be614923eac261215614dc49b87d5074e0e844c483cf25822a0a3eac26112d2259cb4b83cf256a28222e9c5af0f9a1f54aa192f28a6f263c1d3839b145d0a7e31a80e105d2174a130c29f019a098459a83cd139512764f883cd16d1098614f80cd09c20c5c14c8261049203c41f490ed100e1ffc37a9075093a14dc4568b7711522cc4a1b85248a6f0f341f689fc893b0a7c06684e1256a098214fc261049203c41f490ed100e1ffc37a90750a6e0f341e5829f105a207c24e89d1105620a459883ed139d207e87688090f8a201c37a80cd0932207c410891112f120b629b83cd105a5664766482d81e209241f48537079a0a7c24ed0ed10121f14403878310021e4c3e5849c8a6f43b43ff9075100e1bd413080cd04920fa487d8537110e225444c8b3b05322cc41f685248a6f43b440080cd01e20fa429b8317286e29ea29bd0ed10121f14403878310021e4c3e580cd049212743fe4361819a2cec59b86350c0a283a130c36114ae03340788261079a13844e58317286e43b499989fc84c30d8452b80f1019a2da45bb8b35132e2d1487682610a6d0d864d280f114ae033412483e913020c5c1e6829f05321afc87688070ffe1bd483a836113a220ac414943716622fea1b0c8090f8a201c37a880106c22774418882d122126061e683cb130224dc4bc49a594ae033407885eb04920fa48768801100e1ffc4d287cb0fb61bd483a8299062e50dc2928a77255a22545984a5794ae5664960947494af033452b8997079e4b045484a57819a1afc36a880125822962078c8fb01e1278e216960a934b295c4c040f1934a278c0784ab994321a3e55c83a707361a3c51787fb146103c606280f115820e9c4b4c3cd073625a2560c0f114322ae6b4b8937131d2866ab392d8931f263c50c40f1934a03c44f1c54d295652cc26e89e30769208e9cc80cd10462222078c0cd273213844c08ab9126e1b1407889a2957329649694a8f8b3a1492543c54d127e441c1da4a57926e221a121c24329362cda4ffc4f72945278e0838512934b4b0485590fb14ae138448cd0ed14b220020fec5bd03f921462df89a480e3148c038437d8d6a24621a7c37d0c1d047608e8a2083fb0d3c0fe4709a6c22142182c70903df0c140f741bd837a30ca2ecc5d917751dfe364877e88871b0c22148e38202238a3fec7fd053d250604688ae8f9f15040308c928bd727fc59d44e58846246a258c639286e133ca538089014613944578b970d6607540c292fa89034d8424084b087db0a3c4f187cf0bd6007401092f709121acc1f692fa8913056c5cb848886c31f2c1b044e5851e17b41df953309ca25021f0c639051e4aec5e0896107c129ee3e5949b0a4929deb6289ff14922d0a4ffc937169527f64f889ff149227f224ed49d271e13d4215949b0aea15dc24e91d108c1260e00c898286c310c41b04a59a762260252bd4ab0d7222242029257042129568f49484818725dc061814127e1030e4bb8af9028215342a1891f018606c24f6c9ed168d29360519338923f04f448f4a4ba72658cc3218df690ab292c1d38b248b6f1b5440087ff0fb641d42db484b90aa0ea4425485591260e9c42a4a4792164bda372c2310dc91b06a7085248b6f530c2db89be845f1b0c3608b55045d28fe2758692947705ac68a49f784e654340b649c187b20a544e0838a931b2c144c68b0c93bf33fc5a549abad062c1a4c6c6bf0daa4ccc524453790121f1440087a31cba14da465c8cb131925d61e683cb12e9263e1d08b04931b28ec1cd8a28930f2d2c9bb8b649303263c1e69574910f03c44c647fd879e1ff240ec525079a55aa3fec3cd151d03c61e783cd150d026607880988fbf469c3d847cf93c60164267473f839a039a0f0c47f09e61cfc0f084df14211ef60d9942a85fb53941d483a117110be617c82fc8ebb1b0c7d745e79226179a17dc5eb06d50be617c8c2105f20bea392c47901cd1ba6066963a8da71ef49b546bd97c2307c2358c0a8d5b0e745e646959cae4cac75d42fb85f62b02347c6c31ba919c65318a7714b21ff453d464590e2531a316cc61086230da30bcbf10792277a305c33f097903361a192a1019917f614782848bef13dc5d740cd8686535c06680c506c517c60b2838a819b52e406645eb93c6015426745e58daa20043e585cb21064bcc61e45c18036170228ac3270a290c3e224830e8ba7112c31645c1805a10fca3f456fa3d2164c43b8c2e8ab31564b6a4487806a) (ReplayFast.packedGroup 6 0x40a095b321c21c0c98780a302da4e6403e4001813e0054960829907d21a3c18b83fd07a6044c35f85eb0d1e092405a819121da442440088071012193c3c986f50f8a207c3fd80011685044e00a809f25820fa41cd81130d7e2eac3fd8ba082270e6c0898157126e2e920abc0b5032224dc35f88c906c21b52089c39b17360d74089409f802a02d4b64809f02ad044e35f90ed25da20041ad869d2585027e05481ad062e18949534015802a02d408f809f21f61a3a04fc0b5013e00544838a3b080210141719361023e2ae43b681f3275e04dc09e81cb12ae0edc024811303aa169c43b8632813f02d400a811f08021ccc05a936107a60f7404f93f1031204f44c1409f8d7e1b543ff907510021b840fb835d0e49005605a81ef2a06256c0f780b5028256cc2be8aab272e06ac04f87330c6e1d6414e818103aa163c1db83db0a7e00520f7c49908020f4c0f7893b29bd07be24c80b508024d842be80490eb20f740f781d50b1e470c38445d1a1da201c37a87d310021f2c35f85af27f656a432684590ba1126605a8733093202d4399857d0eb24d843a981d506e11d660c2813703551d4e3a983fd07a602d49b0857d0e66075446f858e8ea702d49b0857d0e661d4c21182f50f5a06ac0c288dd0b1e190c35f90ed106a2004403875906be1e8c37a867b13bd1eb639980b50afa04dc0ea858f0c8604b417a90ed0eb3200440387a30e4a1bd433d89868ea702d43998499016a1ccc31b947f0afa1d4c0d881ab013e06140c081d50a7e163c23c8a0a8ea702d42be87330c6e51fc09b81d50b1e190c3a9829d07fa11f43a784b88ea70f4c88444798c6e11e426f84b88e67045c05a47258f460e6c1e58a9e8dd3522c01194ed018d18961db93a28b1f51749938295006914fe4b0853e8afb04f4b34456188fe242229fc637264e18ac7f18724896b18dc2c791852d550dc623f84f310ea325c1b844998c6e4334b6a849907ba12d40698866896b0f74b6a8637115e112cb554499926a1aa41ff83bd0652060431b90cd2daa112cb5588f288e75a7c6d9405d80ba11f421f43938066315a004c97f115d0006a588ec513aa4abc52483930aea15f407c82d1060644543ac800100121e24838847325490d8640487c5100e1bd44008793255e244200cc18925ae189400c429d92ce231211dc5eb13aa2cb20cbcb511686275c599412b8f961494a4d93b1165902d605a812b002e1eb405a812b29922a7400b836121da065c1cd839f1126262c1e78a85053a0a3c1098851113e08ec24e4197908604ae06284990ac20e6c29280b50a7e04ac1f4836121da12d440088090f6a1f14a818b6f133a2d940cb8b588ac304ac1b0950309320fa44ba882d096a1d4a29fc0c5093215841cd812b07d20d8429284b50a7e232c2a688bc8ac3031424c812b06c214fc3a994b30a9a22f42b894ff119514fe411812a89330d8429f812b893204ac2b080c507361afc47189788ac3031424c812b0d7e25e44a58752893304ac1b0856102af279c4bc412b819a4e6448c40b586c202d400b86e909324dcc290889920ee04ac399818d028a03240ab46e9802e2a7445890ab25de1ba40a1889909a6087224cc0b5019a005c1b09381113225da05ac0c506c202d429f84992a060fa44c088ca893302d406683610a7e26241cd85252a064dcc290889b07d243b425a87ff16de41d424c8b59062e21b48c4498986c202d429f950312e9226e3b696c3060b22bc20040b5816a0c1444d80c513111dd61288774931326144654981896a260429244b5a1da201c37a88010fb61afc8418647096a592433c82572da12616547859d13030e6c3a9497993560e6cb4b489b86c202d418281ef8c6e1b6420086a703dd0c161b086bf0c76209c36c95fd2d2a0c1444d839b11c7252c292489ba1da201c35f83610ea6420c0ff835b113656bc50a475394721492182c63b0db21a9c1828400816b43ec471897507360334292824907d21afc87690831002201c3ff87db0dea41d495689792cfa12d4b248b31016a1d4a4bcc0cd0a4a1afc4a58b4a92eb03341b090ed12ea201c31f882d130a14941e689ac91c70d8487d88e292eb03344ba8989079e2a0a471c47f192e18dc9c086d9112a1db435281e112c213ca467d4b3150e52aa25dd10909762042095caab0a424bdc213812a853b0a3ca1b84cf10a20224053889f119e0a74471496f8a0e558c5fa475f8a0e18dc32d875e92d70a3c2544713a6f61c4a4b4ca892c7a2a324b3c295119d1cce290873321910fbe32183ee91534c6c44c48958c7e4e0436c86a90d4a2252389c63f08fe455435386a50ace15b427981cd0cbe112c64f8d0a83b31c4c0ec489b8c7e4dfc18f885f22da028432194cd0a0622bc95e489988fe056c2f686b10609225614792b9172e4c74457482d935e2c521b0c361019a03c44168017112a085c31c834325724bec14792ef023612a4178838281bb112c06e474d91320e7c3a64899ac4e2e1a44ac96b13420e8469d482d818a0d823d6d2ef0dd20d0c1424537a5e61eb43e4436186c220b41cd83cd13450d8641689f5105a2c1436280f103fe226c41688951132173458285370d8a0d8459990ff0aee2cba44dd0830a49226659b85af160a1b1407881ff2aa922564168b050d8a226c07881ff111220dc5964887a4222722416c0f103fe))) (q (ReplayFast.packedGroup 6 0x1b5440087a3048753e4798423b80522884626822f0daa20043e5819701ba1ffc3d590750b6e06be31e823a81bb00a411781af01ba02a4b64828881bb08bc2db834901b908ee4f991890aee190c1e98b6328ba0dec4858427006a057ca008c52835f1b5440087cb0bb21f542ec86d5100e1bd440087930f9618e49da842b0a9652742d68a4b06b62df20cbc36101e100a611780290486065c18d81af015207740ff823b21da420c3608525074a229211dc31b01522d220d7c0290256153c21c838d205d065e1218029045e1b5440088070f961ed437a81970152156c11d855d084650143c684ed03fe19fc97985c707ee1a740d79083183506bea8780a9275a11f44178137035e301211dc8070dea20043e5823b074a14fa0cbc371032d090e11785b700520b142a788a906924bec2fe94bd02e1037695c83d3137e546445d4029845e15840a082430636132436a88010f9600a4187832b276e08c427240298ac2050497a85610486132431e82e9028200a497b8c47242252b406e40298992187411786d50ffe41d440387d3063618f40958275058e0894118891b295a00a415f864308160e1c36e461d8992082c48d94ad11ce06c4158872a8487050435c822f0daa200440387ff0f961f6c3e986f5253a0c3c2d8936b276e07fc211861d084610ac2e185410a321bbc1ab852504862cea2a5c6d510021f2c979836907010c3e87688070fa6152c3608525044a0e941878c1a8ac32afc2b0406180f201821b0c1ff06c10e065ee8b36861717643af876e82570c2c2a9812a847f1afc84192eb047d0c664be885c847f18cc5f683a914c504ae0958381047e04ac62686c30cce3cc418c830b12961dbc3af89370bb1199e0958c4d0d8608fc35c854d0c1e197664d865d117a03c232ec1ff210624d43b7423f847e154c1854633a6ee4b7c53383a917e517ae4ed83a90ce108fe095830b047e4b042f2cc4d0643278c798423f82560c2c19083190da2166c9608c4d14421b0c36a857728d21ffc40886430f560f4c1bd85d10ede5b3421185410a7a059c11f45d18b722d8ca2e8c311216109a2cdd2c10b271764626859b14410c869bf884a863304ac306430b8256183a144cc4d1e621b0c3f286d484df176449b8f30825704ac2e896c9053e09bc18d8a6c84df04ac2e8863f2d920a2414f92f5026e15f413780a90c0e1b4411c88f707ca18cc18c81dd06161ba4a9a860a8633082c1368e4f27460a1c19f429fad9209bc054849304920a642a7907f19fa1f7c66f426f84e209bc0ee412ba7321744066829f0da208e4095833d21da20043e587a307ca0e342e585c5276e1a7428683190cba0c82286c7cb019a0e342e581ff276e10e411c959704e650dc0b481650a4a0d7c77543218a4a0e941af853317d90abe27b88208257033414f860504721b4428782af0872153c8768801025618e4aa685e1064201ec286865c82571e8c3e5812b074a163c9db85ea8b1f10b42158bd28a1b0a7c11c83e4871b10ac41042af853e033411c86d10ba205049c282e9071a143432e856f04e643b487e8801055e0aec3e587cf0846172c9db835b0a4915be11c93850d721b441a6807906921ddc120450d82820584278838a871b07fc10582131236108c45342e982821c0a14fc5d10c0e18f418d856f259a0a7c13182c1058e027422888610a0a28fc2d3429f8c7a4b9496684c9019a209418d829f0a1a07fc13982c107220e340b482e9195216aa286c22f0bc90a7e31e92cd069a24d40ea86a9138e0e441c68161053e169c2c9818925f50a7e286829f195115be066858f0cce08bc410842b0add199e2c7854f0c0e31f4303831b0ba209bc1a48b4918a24bea195c0cd028208bc2a590832a9207fc21182732aca150c0b4832a8a9743b42a587fe8ccb1ad45ec465d8c72491c4b0954c8ba34e6406685d10c9f43b440093b1298918ce31f954d0cce199419f80e7128a02845c04625819a17ce2f988208adf1b54aa488010a4a1b043d183a521822fb228ac63d0ade145431286a3283d1896a4c887729bd15be389865d0ade537a2a5c54b0a4917ae29286c1074a53e45f645d18b1e2afc05341fd8a9a01c411c86d1069a1ae4607882f069207f461186b6886b039417894f6814f08240788213041608e4368834d0d7220bc43889b880c3029c0a2843700c1085621a945d08fa08522a5c7ab20ea0e9411794db0d82306c8c4857708920f4c896854a8b1f4ad4303456181e207fc11786d510021f2c1b0455b8ab60e945ac87e51695156e5f787e517f908ee40386f510021f2c5f5823b17dd14fe5a58b4704774bcc43c93fa832f08bc36a88090f8a1ffc83a88070dea20043d185eb032e08ec3fd8b2f2c2a2cda11dc5eb165a2c6c2ad823a8933250c5f54371819a08bc36a88010f460e94345837106ba4b7a1b8cbeb0ba22fba1b0d2f3137d0a7606680f103fe2e0ca6288bb137e20ac14e920e858b08bc325429d87d620a204fc5b90cb6027a144c08b005a0a24a3f405d8c6e12f4260805d03610a3611081ed24150a260d4843e830f1ac40ea818720ed046e0548637058a077497a81ad05120a34a8f811b066612f49e684c083df05ac97a41578ac21ac41b841138c6e42142b0409f8afa1d642c74015818a000605a801500024d8420292c1062e232c4448ab9112a2612000c015016a) (q (ReplayFast.packedGroup 6 0x1b5440087cb27f61592065c14115561b4411c8605095a3e1c1a685bd1251001e0a08029000e032c3fc887f0361032e62686c30daa201c37a88010f96183c10d81411442032c10185cb08464bdc2c4811d1f91032e1d283a9145256fc50440078052032c11786d510021f2c00380dda5e61592003c0cb0052016c003814101ba04ac21185c325ee076c5908b1d163e065c59441db840e0d5c55d8ab3156e1b348f840dd819608bc36a87ff0f56201c37a802900b6001c0a083a50256108cab292f70a320372065c02900b6001c36880cb03e2076c2c08a97079613f456b956c83b7160454b95e1121e065e27e90c4800f05042a6879f0ff2309c2a186b100f606c40038049052a497a06ec029032e07dc87880dc832f2c9c1d2859720d62a2a095c05b005207fc065822f0daa200440387cb0dea4fec06e8abb040e2c9206ec3a516d62a4cadf8b7c8197050455586d1019608e421b834d024a23dc45086e50091016e014805b01ba43cc4da40dd80b600a4410893718f5030e34e83a5040e0d7c2998ab080b700a402d854d018603344a9814707a2150a061c05b0052030c07880c30a9a221c29e8543127e1ad4291890b03da0a12061c1411a2a1fe202dc94900b6030c11780290daa20042b287cb25e652741ad95e2818700a436880dd043607c430284910185037635c802901e2037462685d908565b3449a88b681bb0504302823904ee28ec20b40cb84721b440a095650a861ac4291907d177a05a421a81b10b9209ca02dc02900b625dc06e812b1442313436180ca82571b4411c834d032e09cc095891f02821b4447b843d0e3a180c8ec8132832f050468a412b828255945de91d924e90376014897702821b4435c821b047206ac08b94732b2e16e41e983b7245a12b4291820d11be0d3a02dc029045e181c36a88010f96065c2a581ff00b6032c510405b8282016c03c8a3b16324b1a02dc27704f608d48ec8330805300a4062802901ba18fc31c88b100520334877814724ca083c09c81ff00b604b409585e7047d04ae01480cd24ca07fc87781470d7e04b484192eb0bd5037697e802991f600a206dc87f00fa014c26040a784b61f7a037c231041609d2014c0a70052313436180db00de0374798894b10560c2a06ec6b90a9a1972037c0a71096036c014812b189a1b0c51085770daa51a440888010ffe190c1e987cb0f5601bc1bd80dd1e621ae42cd85d10ede4edc21185411372242a06ec6c30daa1ffc3d586d10a3655c43ae844502a231da06dc0a7189a212c014812b01b6037419086d10a9a01c460795a5047a309a06ec6c30bb220ac1b48f3103fe0cf407840db814e313419080a7189a1b0c5108abf01971b5440487c5100e1bd440087930bb213d4622842b06d20d6c25281a307f20204594888d1221029e1048029014e18f418d812b0da208e41a6957b04ea07fc109827901961a4433186970a0a01ec1f280e6819743b440087ff0f9641d49b586c10a4a0e94a6d88ef13ca34ba053c0290da208e41a6812b0196029c9b0833d01b615f447b9389214e457ca8740db814e032c19e843901b6084c03c8a4c81b700a406580a726c20cf43688239069a04ac47b8d2f271213a41f290ed128a143440040a7819600a432780a7041207f2053c0a70c49032e01486d104720d3409580cb01b618fc054936701ba153c6e5907e81bb1b44256956512521c5490040db819600a4095850f01b6153c21c9051205e0abc39140db8da208e41a684ad270a0504ab2921101b615bc13b40db8d7220bc49088ea819700a43688239069a1734095829906da032c31f80db0a9e372c0ed936701b9076e7f4824904ee3f1c03c81e5029e08ac77c87470e82447a06ec2390da204ac109882f11ee4e241a4841a81b72afc065c029014e17ca014c0db0476313401480cb0c7a04ac20a8449207e15342f240db8052032c095831b09de036c64d941f087235346d58d8f07f6163a06dc0290256032c18d84ef045e192c014812b01960c6c27780f10426082c31e86970a0a1a443948673249e035cb2b82350be21912065c0290196036c626833d0641036e01480cb26c20644095829904920cf406d863f01524bd42be81ad026e43b440088070f961f4c37a81db03fe077406e8261048607bca3e9251117e060430542438afa09249b08191205e1a549288265117e0f9430540db8052032c19e822f071a43b440087cb27f60e043fd89ec819708bc014812b0196313436a88010f46036c11d8449048615340388686847721541d283a91449036e07881ff0a95032e117802902560a6412480cb092618fc06d8089011e1704a3f84bd0a9a108c2768ebb0daa1f7ca0840db8196036c8768801100e1f2c3e986f503b608ec130c5c3085a27b4130852c84774fec4df41db845e20dc9798c950931036e06d80618426018206dc12b005215340388453197e2284118820b13f209d413b866905ea036c211823b2d9a4cf40ed423b8d824edc3e587eb29422c9a06dc53d1992150a065c02901e2082c109829d0a9a08ec01680cb01b2256422b851301b508ee07881ff045e00a42a688710a7a06be211883481bb08d470b4029841200a411d80dd04de02a414440dd847603740148a21189a08bc36a87ff0f5641d48c4857707a60decab28593084606bcaa4876e847700a411d8c4d045e) (ReplayFast.packedGroup 6 0x8e436894732b2e0f4c0a88349000e27a40aa8b5b0a3654842c282a90a4a00645b3415586b60f142bc8bfe803315c400c41358d56255208ec60504722fd42778661120a05841c581d329bd043627b961081bb13f43bf40cb89fa16643f986788053143c21c802881930d2495c40c381520a7c04f903e817b015c06440b3814a3232037c82f00dd02962bb9654813f429c38a84be80df09d413b807911ee34bcad285ff0e9e103c3c84037983a0f145bf402b97e20f145a640299722032c2a7902a803723ec00380290036033419e89e880530294acc8029014a001c124836d07d20ebc3b086ff00560c5c01b94d5018619a43aa860700de309c0b5853b1cb640d47d4803f28c100deb3980dc805700a4003824906da02941f483af0ec61e2c3b28789005600dc04f94d50cd21d5424983e904920db430380b30aa2144482289ef209a11ec23b890b03c608c46528fed12ae089c1669018806f00a4052802b000e027c1f494d5006e02ce57880cd0492270c48187fd09fa448c501409f805600a40a280b3014a001c124836d07d20ebc3b086ff29aa092428780cb0c0e3ad43d88e5307b205943004029814a566401440618c76327c030913303b1018631d8c9f01ce20ec508402980520294003824906da0fa41d787630f161c843b28741017a0c5c06e8aab00c2027c30386690eaa01bc77e803502be3d440aa8fa8813f0184555829904920db42e686d104720d3404f882f006a162457881e304563b6488f8fb4817b001c052802904920db41f483af0eca1e2401580cd021a124c55594d50c0e19a43aa8453208a02f42a892f713de108c9d3881c821b00a4052800701bb535406e4029814a56640529673014a001c0868637155609241b683e9075e1d8437f87630f1600ac06694d50c0e114c08e858915e23bec0148fc9026a396403c826b00a20ff414690171fd648341668fdd045904d6a2c87b1202e45c475e411d8c6e1484971847f18e6426c508410d814a59cc052850f000e032c08694d50c0e2bc42c49054821b001c065850f04920db41f483af0eca1c6c29580cd25ee221ca6a86071dea3f14481835d008e04d2061c90d0186148c10a40dd8cd2143c303875520b2032e830877b1969030e09d8145121620bc45089f8817b162449840a58056033402dc00713d100a60ff835f00522a6201bc90d0c6e0782015c02b006e050435c82bd036100de01586b9000e016c2c48af1006e4ad4303929d0eaa19a482f403782821ae411c856f006d016e29081c6806f09cc36c82bb036100ae066801b2b6600ac01b811d10f500de0a0802b1556006cad980a51142001c124836d07d20ebc3b2871b21f60644b3b858915e2030c086815f0256181c7e492371df500ae00d95b30056015c06e402b80360504ad980ff000e09241b683e9075e1d9438d90fb032214ac4fb8323015e4d5c00f8021006e291c2c48af129aa181c7e48efb06be04d2014c58915e2181c7e48207170a2dc43be8b7e803703348a780078036001c045953c803700a4003801b0056016c10e884b12a602f202dc007011654f4066805b000e4e14065412b84725632092c1412c8656ca003c8fb000d047601780c281bb56cc05783d91625030e0a08aab0afa049411886551382045a02dc02913ce31ea003c00700b602f635f90f30daa200401493b112f5016e4a4800780b6001c2f2405b800e016c01480bd023a08bc36a88010f961e8c0ab80c302562c92061c0dd085a030a0abc3a5045e1b543ff87ab100e1bd43e988010f461f2c0ab842d277258f41e485cb27f614945b0916708fe12ec1e9848a82af08bc4f68b3f18124fec97995011682108c1308a270a49047605e800700b608e48768801023a055c9d88b1a82af00a487688010f461f2c061842d0d7e43b43ff90750da200a45588be3040e420c5f686372a9a190cad594090dbe2f942b883d308fe33a2061c0c30b950476876880104720e940ab80290da243b440386f521ae04720abc63b0a0e181462f8bf507de149208ec3a50a5a2a24b0986430c8e149431b954c817b001c02d8029017a0472095cb1b085a4fea08ec22f0daa2004404811d02562c8458e94dd163504ae3e593b101b9047611786d5100225dc1d287a3023a0f1c4b4411d82ae012206ec9ed2c6e2ac205ec0290da208e405e86052af62be205ec239005243b44008a5921da1ffc83a88010f4600a436880dd023a0e9405e86bf032e04ac5f1963d17e5065e5f38ab7040e20da095d1890aee0f4c896875c823b16242a781f71b921de206ed0ed10021f2c35f80dd0b96108c08e40dda1da20043d187cb023a108c06e80c38186171208ecaf90c6e553486493ad08f2187a06ec4232a92055c29240078052001c4bb40cb805225da04fc6b90a42027c4dc834b1215027e35c8521084e0d24120400780b600a40a08aab000e032c10d8c4d0d86037410190830ede027c11d860d08a611247e040dd87522832065c05b000e326c0a0802906da0924065822f0daa20043e5811d01ba08bc36a88070fa620043e5812b164a2c741d585af0892110c3b185d505b61e2c9e5412b840e2aec2d793fb0b3e076a08ec22f0daa20243e287ff0f56200408e83a519360504211956525ee14643da863b032e04ac2aa83c70ae62a2a095cb5102562daa0cbcb4f16c204ae0fb90f0823b))))) (q (q (q (ReplayFast.packedGroup 6 0x5940d54235987e54c4621423184363584100d5b7046208043758a98846329e41008afa83c307844b9422f8a3e15fc9364227967a0e645d14225800e2a72110c007107d08760038162842b481484c86928427005400b420f95e200541ac420d800e2542105c007002d082600389d883db07b411080cd28e1081e08989b111b20f3c44c8aac84070f245cc415ba5f61acc0ad41fd8b6241e4abb87b683ef10ac9c9939d0b9507c60c4883283b7031458b41a3a14e48fc28484b8833b0504af2414787322f120a1c5e1268504e607080cf0665047615c832c823703948e0411589520b8c95b40a589b2063cabc406fad1203ac8de874680bb1fc4301405b89d6478a003c20900b643cc02d805d019a001c877812d028e01bc05283a917ee26a45f440a5800e28041e48c1880df29a417d8a7880bb031402dc05b000e23ec08d861280b7016c0378115000e04e40ed80a50e5a43b440087a32c124ad402e40a5822a001c037813903b6016c05286c30c7a04744b781f70c86112487688070fa6175c112851482734e6402d40a5822a001c09c81db03461b0c36a88090f8a1ffc83a956f29fa15dc8c480a525f20b74ab688e511c203ec550876a827301bc960805a822b01bc0038b7900b6001c9608a6e80df016c9cc811500de001c0ed819d03c643b437b872c822b045402d9399067a001c061411580de001c1b68139028632ac6448947187232ec63386bf0daa146c5ba956f10222004ab685170eba0b7426587a309f61d0c08a9142828704e40378142833b01746344143800e143c014854f028610e463f8c4915c630a20a1d0ed10021e8c0a18c352c12316a0a1c5f7106104e6037805b000e04e46558c8918720f5465d84f5062e100c3618b7507a64fd209cc06f00b6143c003939903b6068c2fb814303b6181c0fb8449207624b491592cf20aa15cc09c406f833a016c03792f5025a001c9cc81db067a07c44d4805c83e3001c9cc81e394de2de20cec00700b64e64061c9e915422b32037c05b033a078c31f80a9013e0a7c0f8854f01861b4411c85ff069a16ec03740c3800e076c31f80c3089207de54a8cb683e35b2402d4139827232820f1c3171819067600388fb0346076c1ea84fd03c6153c0ce814389fa050c3bf419d8c0e06748288449247e40fa0f1c6b920fe016a0edcad91915068e6848cac833b318c60989fb289e2dca0cbc10524310556915892d08a610642b3414387a651ca09ccc03074a2d7a08dc19d07520e9c59140b3993e12f202ed67117d1016e00388fb2c9500ae64f967e803322fc25e400780b622c402d90f300560d0435d800700ba1b440d190ef101604e40a19265006616ec0ff85e7018a006431e831913720a14228837d04fa2f0c14383bd095e1a4c32186d30839006600c805b00ba068c06290f3000e43bc0a381390286202c01985e724ca1b441a086bb0166078c142880f12fa2f0c3078b91200e40a41fb86bc816743cc87781470272050c40580330bce499436883410d760a14407897d056241ca02ec05b0346154c003805b003201740aa81a3016643cc33487550c1207740cb805126b2396c12e811a832f19a43aa8fed1622094472d9099023502ce877880b21e60d040f1402b80b6068c932820f042e07fc877812d032e0174003802b21e6202c09c81470632179c0ed8433025a4dac30b87d10f5214c2015c05b034649940ff90ef025a01741a0800721e6202c0a381e303b64dac3e487d120ea1f140158c1d016632c20f1c5bf03e1076e6378c8f183e076c65941dd94a20f244b841a380ba001c02d90f306c5065e02d90f300b60d040cb90ef24ca085c10781a30272179c14282b325f9068e02d819724ca085c0ff90ef025a01741a08019000e182409c880b028e078c0ee81f726ba0adc15582b907061d547d48ebf28f6185c20e93c5034610c401589cc83ef046c0ea81f194b617f208dc6690235078e0ee83f714a2058460e41dd984232d463881db1921065e02e800706c50556932805a82371d5480c405d818a016e00381550032065c0f1805b067a2d3421681dd165601740f8843907f23514a0f405d96562d34216860f170a2aa402e843907f23e4a02ec0a900ba1fac3e585cb276e07fc08d852480bb19ec33f864709da017429241dd82aa001c0f1819700b60cf45a6842d032200642ca836d07d2100496083ad07a6183c5c2876716b61cec36480b7026a353494e852482ab065c02d88fb03ba326c003801902a907c631e8c9b0152141c2be96e115a107760cb805b003223ec00381dd067a05560aa8aea83bb1bac10d81dc83df2e4421c8fbe832f23ec0f780191442001c595819716b507be00c88fb1442016c0f7876f03ee07c479941f78f920d6c9b541f18692006400390750f6646241e983bd11f205e48d1919a83df016c47d801903c6001c1a492fb257205e40c483d323362ad4799405b91f6016a0f1c00711f6453a0f0c9032b11077619682f90c1e3ee20edd2b107e6438a0e3c2050af1065e1f592be82c31b1c32685d30fda19ec12b877482bf4fa42a44157885a4ec427e87812c3a119a051c0a1021500de01b8b030b52385201bc257049a096c70f402b8ca214dc98586d2803716fc0c281d5105e028c2674019841223ec00380cd003200dc00d802b02aa0f7c5ad4019a9aa001c066801b0056) (q (ReplayFast.packedGroup 6 0x15442498a1109720344080809b0d261a5c06080b30c22217414a8035080e1834124827905f20bec5298d1108ba343a17dccdd19a6335466d8cd9010e1314035826a85f31be438087870de211c46c388051b2d09e666588a31a9102ce35c886b052d00ae31d82fb0056325c9e286d9104a057405982c7058202841438621193e1a4a059c02b0c761b649e288251132325c17d8279050e0ac4059427982ba1aa441285710c760b0c1dd80a107a621dc349869109da141c28183e3115e09e4302883e84f3005c0f486c727ea3b3a015c2fb0c76158c23b802b0db21aa40ae9335077a0f0444780a10a160be2015c2fb08f611dc2b1808f0c7600bc00e835111b64cd41e0888f11060a1c05082c70056007413c42fba7220bec2b386a724850bee44c93c500890be631d82c3058e59fc14588e6840717741e041db800e2c5cb0d89b10406001c0ed413f827e2f7c682927885d30b0c1db81ac85b7081c5df42c592c224ba15fc00706890ace07680ef1f010abe14383db077d0aa600388ca853f2ddc11fc23f053b001c3b44187830e13ca146c30702290a1614292b6851302d451b4285a21a42aa13cc5df107909de6308007174a0e6c1d08b43019a297a0a3cb71028e29d213ac0d105ca5a3a137c4eb249d09ae4028a9b0ead098660a858884870a9c3ef42419a2e1b62000c0070002286211fc007000108f600388ff019a0bf2111c56d27ba244a038c071077a199444b41e983d2001c4ec8223019a29f2111c1e90446307211cc18d090d07a60f48239000e2f349cc839914f908e657e83cb03d108ae003811e8447001c35641e9818a2dfa0ebc96b25720bc442c41c1800e28da0dfc6c90c8e556a08ac3430229056600388fe808300e40208de482a7001c0a94127874e2c22079c39907422d6a04bca6b07362872037c007093a2d6cb038bb6808f13745ae4011923a00ccb7f400d800e0ee2002c323080202240e98275000e4d8411f800d04e2099c1368005048600447ca8f9d1c163dbc7b48f0101ee0b6c1bc92688023003413883170802074c003824302da0504192832304ea4d8411f80892d7a001427f826704da0644008845d1e063e8c7b58f7106f210e401e85cf092601bca0a8e8a80230034138840103a6001c121816d02824d844ab84c3064a0c8c13a823f01125af400284ff0482099c13681910492384c7068e031c0a37a421c840d03ca4f6416d85cf09261d1c0df86d90f121c146fe84b708de37641db86150e325132006c275000a4d8411f800d0dc638447d38265213205a40b580111ee63db47838ed50e4e3e2a006c32301121002002c005001a09bc200400d84ea0014138800d062e011c0eb809701fe56cc21c4097800a09c413a8047120e025c6e28778812f0c9413a827104ca00347f490991f8e075c4838317019a372c00386d9047a12dc1bc81b102ca3d32023c00508020046192827504e2003484c8317048244c41328011147605ac0d881690ae209241e983b7012e1b646db8d171b7e34ac6b08d711afa374c20685cf021e011c0f44097896e18dc04b9045122a416204bc8110ea901b629c8372802308e4008816b035500460b881d7028210e40d684b71b961b62006c4e70802074c1354005800a139c11f802d089d001620081d3000e090c20081d3000e4d844ab84c3064621dc13a824103220c5c12483e902da03cc0db800d0af6001401e8039007e46841bc801100da025c13b910b1fbd025e13682671f6101b67538db1282a408a008c45d0022442c1368fe480231174124827904ce3eca006c3e904820c8c13a840126c221dc0e98957098605b407981b7028257e40ba83170492003472a8e431c96337404380111c3601b47128267024e153c2ca9415035a0edc6ef866f1c5d01b60db81e505b6173c111922701da09846ff401184da394a006c3e904820c8c13a8401000e4d8443b81d312ae130c0b680f3036e57e40c8824901f6446439d873722961d24006806d0022025c12f82671c3900461bc815922421124008822a812f38541368e2880db39247208e1925320b6c8858e22801b0fa40c88241064609d4200800726c221dc0e98957098605b407981b722321cdc07d81412bf20c5c0368e491c824a6416d82d71c4638ac13390692196049c006843880db0fa40c88241064609d4200936110ee074c4ab84c302da03cc0db91190e76452c39b80fb027a57e403681c1012e06b20e0c005008644846f08379050901b6192828d08b20c5c19180af0512021c3e386d9096e070471f826705b601b2146d6bd19c50a2666d91451c6d0a161338dda812f064488c873701f6069c04b8ddd1bc2378c133929905b6376a04bd1190e721c1407d80972476125c15083b71c5903ce0c8824901e637ec6f98df51be2021c07d8df904da099c6f58ded03ca0b6c9ec85cf04461d1c3a58b6d0e0a1cf40d380b71bae13d4a2640f383220924079828908ba0a1401e88d323562abc37d81b509ea1c1477f8097034e39f2144c2491e923ce47a3826d04ce3c4c78c88d303ca1d149ec428588ba3c441368f3e84f346ac01e8fc484ef446439d86fd11a63f0213ac40126c221ca137d0a10e3d09ae9b08956811321dc044871e84c3069c6ef423f89ce08fa121d24103e5090604784e3047f36f44ab423d954a13f45e88001179108ee2a885888473) (ReplayFast.packedGroup 6 0x1c5df800700560e9c0628b0a8057001c0a68b8d075200aa0a6c3a1073a302a0a5c007074e0e6c51a412994e202ce00380b3177d011e003804681e70a040f68228812f04a407980968253001c0938a3281f7078c2168158813b033430283250411024e26e873e811316e40944083967a267c0498a9880af001c044808300ae0e941d4888b019a213a044c057073e020e04180c5000e015c00a88d1073622b2041c057000e020c463889107420334429408380ae001c1cd88c680af061c02b88f501062304066802b10c9020e02b839711e9020625588fc80ff001c83440578102015c42283cd25fa230202bc07f0802020c02b895d253a1a94043cb970011021627880e6801318e4147800880af020c20083d300ae021c04283dd07b20f6c46b86cb296a258ca0f863d063e1aa417484af013a169c0448692810722141e580fa80af24ac49e8057029a021c04189330296245c94d87b70f5e1e9486087bf08b2066a0a6c057127a15d4499414b868e23040a583cd1089052e02b893d068e23044998083010e4b543dd881b0f721f5c2ba80850dce24ac4b18a73079654c430d8643110a127c497895c81030314250405780ae2574062814b108a24f40418087022e0624b3b82af15d2235c365808112c6507c5c986a91a6e4cd427188d48103062404180870102021433a8647029a52d448083d30152122c1df88b51d11015e06288c10296211403f82c903120f2c442828f09624bec4238057113d061e00388d6829b021c0408085254a4b8430d414b879a03ee06288c081bf0d0c0eb40ad800e005406f86bf015a12340ac40df800e02d45ef81ff015a005406680df055102b600386bf016a02b4955814d03fe06ba056c007016a00541098611015a01bc2bb956f21da190c40487c501f64e3c149814b034205f498d8186834343b440487c50aee4e3c3ff87ab2ade204416e86bf03360a8c60490ff088e196207dd0ed10121f143ff87ab10021ed4ab7857710220b7435f85190a4206843ae854702fa13548d190c501f621f21a5c36f0729035e31d918a811b023404780d701b249220f1c15303c50d068d682c6818727a405a80c2806b00d444f961e86570574615432795c2005456d4321887210fc02c83c28637129c315431982ee21fc18ac171261e3a1a122c245292e0ffa189c3b5220e150c0a2908a861f033414a430b96a60e6c0038bb2860f0c5c57b42fd83d2001c00a820885f72a9c00a8aac840706241014127800e049c5db41bd80665174add40fb81f606f2086c42b02190be6321885884331f2c29a82190b950bce99584a480570e8c0154289800e0a22151c6c305450b86003874c8553001c17e429f8d86252a0b7d0f302dd0a560038a428527001c4fa4225800e2e3a000c00104490a4600395fa85030a7c5c24279800e57f20bec00702f9092e12983b08473001c1d94229950208a4527800720c508a606282a91501089e71a82551fa1088e00385da841b092410d41f183e22dc20fdc6470a4907e62158e93273e3efa0f8cb69015b001c00a85da80e3015403880ac83db001c1cc8bd0834b308414e8353019a00ac54041a18eba0ddc408418daa3a19ea0bfd2392155053e67180e19b6e116c6d540d1892603c205ed40f221a0b02059c39916cd026e00b86bd02fa123c23594e680c3001cb584047844e2972022d1c323921a4a017c007091d00ae1ce81da804f00ac013863b005e0624089809a805f009c31d92fd0056011423f806103da42540d2802e808b009c31d92fd0056425402280471006026e36c86a92175011e01580270c764bf484a90fd005f18ec017883d0971011631d92fd008a026a017c63b107a02f425f40278c76009c030802f25fa011423d8803106500be01396d3016600bc28580e1031607e4023856a805f02cc64f802700c200bc31d92fd2a260f6c11040b38c7612f425c8059004e00ac03081f114220404349869701a2178c111818d0b9a0304074842322d200bc97e86750db259b44b280b32a06053a059c0b31a92068468840b381664bc422e8cd2816702cc6b4845d199d02ce12581e5059a08a43a4875b0026334422e8d7680c318ec23f85590e62134c31782390316197c2258c9f0bdd00be017802b0c76009c0f8806114364c6c05983270626284464f8503031607e40bf856a816700ac31d802703e200bc0308a1b26361a4434b80b303f24a3c64f41f98316565464040b38a1621dc178856b0316327a030c63b0056009c0f8802f0c0a02cca8186d9064a325c2e086a907760f6c03040b3804e00bc0fc8017016507e6302863b005607c406885070a06142c346868126360f8caae818b05e6327a068c63b097a316450840b380562bba04dd0850acd00be013863b25fa01142b18832804f18ec97e809b08fe00bc36c94f108ee009c3549335077a223c05982e1041902ce04691e50c0a219c110402f8ac61b6435d8044804f18ec015809b08fe02cc14881fb005e432c23b808d29e203444138bf50a0e161c27791e50c420a0418a8905020259fc90a938907ce058c00b82010b16009c51e40d18056026c23f863b29e202cc23b81f9052502ce14b95bb2975026e31d86d90c761a9c6408567013602cc25e409b8d4e159c640809b0167141c996409b8d4e242435c86bb0ada0634a0c802b22d20edc046863b0cea))) (q (ReplayFast.packedGroup 6 0x4100416188be36aa0afcd6b1b8e173c6d84157999e33642e78ce482a3085c1eb414d8c8e1f7440b886e801300242dc8b9681df03bc1538302828f0b6c5e74145801629e209dc83d064104d686f82fa824f4e640004005800a1012092c2d907e20fcc7be40d581aa03642c8412385a60b5c7ba411590321bd4b284111819a0562074c159019a002c52040dd8d4a5a8a02bc05704d5033e02b921a817b015c68140b380ae2ce204bc0570385022602b8a9a8107015c55e407180ae5072036c0570de5018602b9174809f015c406404780ae452201bc5b9083d002e003803700160924a078284805758fc0f4400b808e00dc1248007232e07d4038800b050200ac0f8940f07760f4c06e8096808f0924020c405044100ae0208249000e0884467802a808301041248007006e0914038800b050201040678071005609240038037281e0e845a680970166146c02380890a4a2de4365842d069604d2020c071019e0e741d08b2a806f00dc00582490c1d00de00580cf009e09441268375006e01b402082272132400a020c00b009e09340678375006e01b41bc8251049201047198f2902ca0184091929680c301040278251019e0de40308f288083002c02780cf006e0de412a8249000e0b8c660871704220cbcb7e80e9020237e46f09241009e095470880cf073a01c46f28041033e020c70081b50221020e0278255019e0de40928df880db0924675858b1f760b8c8824037819e013c1bc824d074201c412480370b163c540b28f6d06d621fc76b8e93033e06c44cf40378532033c027837906ea0944038803705560ac471990031e523a840b282b31dce06641db8f58806f092404182210106033c027837904a20924003806d006e4bbc71981651e5101b604180cf009e0dd4128800b07420924036822720060594a41836705ca1acc8108649142e1d52041c4050572013c12a909919c61b62027c04f080202f2027c0bd018a013c03a8e33017a3dcc1e98fb704ba002c06783a1073a01c414088c30d96045414c831d056e020c74a8039024e0b1429289550c8e1fba093c1b3039648ec0ca8f54822b013c03a820d1f6d02f602780751f6e38cc124800b065a0aac06783a1073a01c400381151655013e124804f017a0882092c007261d02f671480bd02ca4bba05ec04f1c52033c124800700da1e540bf404f818a38a4a5482491c5221fc74a80cf00e20e8403e804f1ee606c476d819f133d020e06783a103d2002c038828102c22de2005c00b018a002c86e80cf07420e7460c800b0d7609245f882950a3624d49218c1f17ae2f8201bc7950519002e067807107420e74595808304921834124800b2582086a005c0cf074209240388b79118600ac01b8a99017a196c42e800b08d21214023842b11661f443cc957d133e060c43340bd80e2033c1d08037049208045bc802b0106001c01380470856049420288cf0d1210e4ace40378492001c95e831f0c7a217c05e887f006d049603880cf07422a6408b83cf133d020e067807107420924003822116f24b0410d82010056009c02381ef119e1b9c04181f8819f033c124800700e2000458b40cf84920d4c0ed80c52c360a22065c0c5000101c61d383530492001c14880cb0732001c124829107962ab41a98071175a033c18f80f302ae2f2a067c249080a0a42065c1470732001c06583cd1361032e003839906a6241c4ad84050802049c5d682e307a6032c57380cf17a20ca45e584810d4e218a067c00701662e8c1038bcf179610b409a40718732092400383cd136256cc0a08232805700ac124815f07320e8404b8071169a033c0f8857329ba206c8ca90e6819f0924065809702be0e641d08071169a00ac092899f0d9e147c0038319025a4ddc3d087ab0afe15240a88175080a013c52a807c80e3032c1248007034200ac065815f07420e640928249012e07c42b9899f000e01c443f831510fe051409d807d019e31d40c78ca680e3267c00383b5039e52240ba817707fa07240388ca6824b057c12480cb07420e64483814d024a2d320a6c249012e07c40158573030e2de48df814d0501057e12480970492032c00081db000e057c5d6819b034352cc18994aa8337032c12480010056001c0a385730336162482d419b849206820afc2490002076c003819a819709240af80cb0343183c003839907964b0417d419b838e2f2a0afc249000209240af80970a9a032c5a681878c1e2de496082010af1057e065802b049207c404b854f0a3e15cc000860f02be13d4b45415f83b6025c36781f127ea16641bb815e8197092400080cb258208040cd8b79029a15340c38b4c8337092400080cb2582080400383991796066c065814d800e092400081472582080410d802b012e15cc2c48fc8819700ac1248001000e03cc0a6839916f206840a384fd16b6147c2b986cf25ba4c342cc872f01961f043e1825705ee0c0426887cb0f5e16cc2e385cb0a9216d421786ec8343092400080f3029a0e645bc88c3000e15345a68b5b085a4ec4a9083df0af21e0429282fd0402096c2dc84630802101422282e3063a0e3c1f0414d849200040038bcb03b608140a68147033715345d681878af2025a0a6c2490002001c5e581db09fa055c5d6809725ba0f340bc90e1136102ceb0484f7109a1e9a015c14d074200ac06280b2829b) (q (ReplayFast.packedGroup 6 0x1f7c2ca805311d21dc404081631a4a01d435c86bb1a9205b4034870e8103165435d800700ea1ae40d98d490b4e505c86780698322249202ec45b08ba092402d826d003a5a5417a86b90d761a34b5e86430046560c24987df009a0c5c0f1829d02b22e5433e405b80ea007435c80e10872124c85984b30fbe3402025c4b30fbe33e200ec6a50d461ae435d8299003a425410d9099107a09b412f95a508a6053a00ec29900b60174124801d0096013484390a728ce48fc01085cd00aa330c6668cd719b623f42498ce304ce050c6678ce5037a4f6c66880b90e8d01560269087004248fca33810904921ae403480551b96153c2d08d011b9e353405592a90376064409c83e92355015691f85cd210e008426d81090dae099c3468143266228b40de809f015606442ca810904925a5404080af062210044ab926103960152057c6a9084102063548aaf07d21082034c03f007a355202acd411a7e048c68c92271a59013602581092d2a013434696bd0176137c182404d9a0235bc0a7404b84e2099402a804b1a020134040404b8d721b5c6b08d011ae236dc6df8d6f00d207942068dab0096033a02ac26504e20424b4a86a50d46136c91f81710bf5007602e8055003a09c46e2401d80aa01746e28dc104ce007202ac05b00ba014c14c80ff00aa42cc02e829900b6014c07f8267015e007635c854f00ba0a6402d80530202001c0bf8999015600744dd417f80ba0a6402d805300aa040435286a30d721aec2d38571000a49fc0ac81e300de180c28d842d129e0bf2057c6bb000e379c2d583b528ae088a02ac1010dae429cb7384b9015e008402a92210d72169cb5f40ff8dae45a407f817f214e061eb7384b882ff099413886a50d4617fc6db82710d721b5c35d8dcb0a9e05ac2d38241000a018c069c4490411014e35c86d719f6034c67b8439013e12f467c841108ba10fc0298cc281a7117c68082711985017602d82990d720174069817f020a49ac43f80db19ee2e440788a3b19f905fe14c805b00ba043c35d815f82ea3332087c6b90dae038c67d845d08be33e467b809f0871038e35d81990d76117422f80e302ea355a071c1010d721b5c85396e70972369c057854f004248842d340d39b8a340443f90b319c60296b73816080bb0a64b3c80e280b70a6435d805d00b659e4069405b80ba029435c810f0c1e183402d829900ba1aec072811a80b7153c35286a30d76001c110940f0b4e1004194805b1281043e14c805d01c71aec069c001030d01760528299021e0244069815f1b6e038c211805c82bf0b7cb4a86d7013e421c85387f1247e00ccac1885d052d017616f86d704ce1a34303805d2b06027c25f88b52d79034e08780910d721b5c0698dc51b6e027c21c8dab08be2e4467180f11476372a069c10f01221ae436b86bb04ce09c40af84c101a6337466b849b1722337c01780f102ef153c00285a681a70b7c35286b90dae1a9ca1490a7028618acadd803308a6488422786050ace034c19885a7000e153c1078dc882bf024435c86d70872124c04f84bd19b2355c6b4841101d646d419d86fb1a1e1c144a68d46821f092416f80910d721b5c222810f00ea03ac22d845d01c642cc6d28d5b04ce10e46b584bd236a104437c843f0f16007cade815e81c70b7cb4a810902fe038c6d5410f80d6111404886b90dae05dc0e18043035e338c07182651b5635c420481e5019f372c2a7816b0b4205a41208dcf1a9a34ac0dd810f0a8a033a0d7c10905be5a540bfc68d06625af4a91802282ef111416f86b90dae00641388cdd08b2335c21c84bd08220cec21f8cc5003e018c14b84490c4e0274b5e40198d721b5c6e28ce308b236ac21c91f524a2014c00c40e382120b7cb4a86a50d721b5c21c9251094e0a5c31580e302e30c1405d40a58dae024435c817f0872027c0d780a5032e05c422e817705423584b3c8d5a82ef35f4b3c8d7882e333441508ccc814b02440bf81770d761a6c0038177036a1ae421c91f505325a5435486bb0d4e02940248e2717820eec0b18ca302e2226c2a740a58d7247d414c81c70066012414c86a90149071e35c800723ea0a64354833b087e007c02993ab014906d635c843905321aec428833b036207820bbc0070d7210e414c86bb02ee214419d81b1016a13820bbc0070d721afc21c842305ea1aa436b86bb002e084c19282390daa200440387a30dea19fc27684fd097a05dc20885a710060f020bfc0910dae05fc0da809f038e06ba0dac09105321a9435c86d70d761a9c5c881b501e206bc85386310392001c00b8213000a0c2c2b381ad080205e41e98ab515c9072635c80e51721071e0bf80910dae116c0da84c103860a846be918719a1070e6b09187199906d622d82990d722e4407881b50542357451d8ccc836b35ec51d8cd0835f355c1508d7682ff35541508d7482bf35ac0af93db1b8d046e1008d5c81b3036435286a3030e0574199811b05ca09d40bf41778d7209dc8608c7e81cb1aec00040e381c6034c07286a50dae008c0bb419b8d76066a0d0c3771731066e11186bb0aee01ba0ccc0010402356a06dc6d701b5063e35d964e82732a8c21286a50d460424011918106610366603813880bb1ae436b810900ba03642e0851280bb1a94351802300b9061e35d8230830719a40bfc7551ba505de478862a82eb) (ReplayFast.packedGroup 6 0x46340b383ff119a120c04080532cea18ac00b808308b6364c6c18dad1a8a06e4059408380320ffc35d81251a1e0d7c59540538032014c00187010de2020c22d8d851b2a049467c82cf01dd020e00c8d931b0634346a280bf19ed020600c83ff0d721aec21c84b30362030a034c04d006e006435c8d511ac2354c30782cf049201a46ab845b1aaa10e425384b31ab233bc2668751037234f2034c0191199016e02d803700321ae46ae8cdf1b1636cc12c805d88b6369c21c84b30926090c67e405b8032013401b8dcb119a183a02acb9f18dd01363038d9d00aa1b5c0d18ce3006e01346b04055806e181c6718d611b3a00646c784031a9a0fd402a804d9b6e013407040558d7203a48478dab0852163c5ed4053803203d40758cf2809b338c01e80191b1e096416786b90dae35340dc804d099a36fc4748411094e340421d80bf0481013667180191b1e03d4041404b843e086a01bc1ff09da00c401b804b19ae013422280210d76078c2e587d10f0a1182026c0191b0603d435d800b0d4a1a8c35c80e104c6181c1a78d670b9a190c6d382cd2a1210146a2873d053a078c0ac83fb2c72088c0ef85a1037636a2025c6b90d76017cb2c804d19b2014c84a82990872002c249804a809b015402f804d19b61034266801919a6596401b81ff0d4a1a8c35c86d70d7610e441e84930b8212cc84a82c3198609f46718263069e333c321802105d60a740f181592c721b4c111846f067e1e3c3de40558d7210e435d803700a6425414c800b0032124c25987df19e63404131860719e2173467683fb0495014e02f8f8e809b1ae420884a70881010602f80190d721b5c35d821b07264a2422084b3068100de35d8019008100c635c86bb004203ea011c6b90d7603ea010c0190809007635c86bb03c60564218802e8033013400c801d04ce5a6a00ec019004601a46714019809a007435d801900424d0c0188db7000e00dc18b832708920bf457b40378d76034c0374031809a1a0c303402180320134011801d2d2a1ae4010826d04e218146668ccf000e00c418b832305f60de41ba8cc719aa480c0e788772d6900c6003804d0c86008c17a86b90d760a740f1815900de146c2168cd7260247d43f38031162e0d7c0c685328063001c011837906ea331cb588cd48043006435286a30d721aec2ff95a51ae200c42078dab004200dc18b80fa806f001c0118ce3020a013400e813305f60de420096b11a550086003801d0d4605741928037002e063a00cc0230d4a1a8c00c80532b4a338c01091f280a75a6c0264019809a008c9a1860d1b6e338c43f80190d0a137c849404d80461aec02680530c1a338c6e9810500fa007c010866d08a635c46db85cf000207a2029c02300a6099c02a4053809a1a9436b805304e2016c85384150c5601740c1405b80a609c4026801d0d7636dc6e98d710b9e082417e830680a7013401186a50dae014c02e862b214e055c671809d0c0d014e02680230dae07a402981a302ad0136011801d0d461b5c2e6805b009a0924136826704e2181406e954d19ca333466790a703ca4f6c66d874722de0a0c668805d00a6027cb7382ad097206f4843405d800e007435d801704260c5c09a404d80b6008c35186d70d7659e4307815d04360174aa6815f0d76086c082819710fe036c026405d80b6183c0ae805d00d3001c4cd405d8d76086c011815e80b7008c35286a30bf63b1c02d805d19c5014e01186b900a50176082807d004202c202dc02300ab0994671405388722e4466b402380461b5c02d809f2dce429c02a80532d2a12e426d89450d520ab45e0405580461b5c853805b013e5b9c25c90870122014c35d909500a9016e02982490046429c35286b90dae1aec21c805b04da099c0a193310c5601a46d1800700ba1734303815503b2026a034c6b90046016c99890a70dae1a940a1862b00a609b422f8b911b8203c40038177002d01766d28d551ace36b407b8dc280b71ae421c802300ba113402d405d80a6008c85386d70d760574192841510ba082c8a7405380461a943518053021259e4843923f09b600cc02e85130d0a17ec003919680bb1ae4011805328ce59e46e5854f09b648fc08490a72d2a1a9435188b900ba0cbc660827480bb008c02990872cf2429c35c94671b96153c45c86d7013e27ac35286310066136c91f81092d2a1a8c07280d9000e0c341a2948b0bf5014e01190a70dae014c0c3809e80a7014c35c843900b705846e240538046429c35c86d70d76183c306815d10ba086c071809f0872013602681750325013600e86b915862b2c5638ac9053e2b12011c01d0d721aec011804d00a636c4a1484391b6e36cc249860f0a9e19d40ae86830b2a086c6dc8d57021e132c01e809880a70134011801d0d721aec22e845b1b8a3694307843902ba124c10d810f014e356a026c0232cf2002c02d4023803a5a54124805b04da099c0298d571ad2017434686072d7a173401195830926351c3ef88d3009a33e437c82ad0f16079c6bb405d8492016c13680531aae099c6b481e50d76001c01e801d0d721b5c6d8942901ee10e48fa807709261be437d87df0e421e2c3a08cf910d2447c4748d951a1e1dc4b588925034e348c90f8d3480a7092402d826704da007435c86d708ba116c02e8d5b1b4a35ac6e0803d087247d4003854f0926)))) (q (q (ReplayFast.packedGroup 6 0x1b5c2e080650006006422e803b0a0e035c01e87711b7600cc20384cd009a012c6ad404d8066352400c8d890022000c33a86bb0726272412480a300ae21dc6cc404b9a9200646c496930926019400880030cea0964b9780570df21c046cc87870de221dc178846f0026028c30882971af100f66a480191b12004435c841111d20cec41e8cfb021634446ad8877033e18a46cc403b8d7211742a7801100061a9c6e084dd0a0e129c130401d84b2012c2f48d608023006420286b9003a0044018803d087200646c18da91a8a06ec1fd803b1a1a059c6d3403b8d76078c00580070d7200ec8d58191009900f6001803d00321ae4283805d0a9e362a02ec6b90d7600f400e80110062002c02e811902ce369c6e48d4b0966389c0dd83fb19fa064489e405d807a000c28396c080a703d41844011803a00f400180111b92014c6da86b90a9e116c28384391b51014e00380190d72136ca3384550a9e429c6d4885d0a0e101400b8b908023004400e803d00061ae40298d2700ba153c22d850708723482008c01d007a000c00c86d7038a014c2a2800700ba362c6d991b71ada00448ce869080bb1ae42a784ed00321ae435d8507080a00bc24a815880a7006420286bb00dd007666f803d0006006435c854f0a0e10e466b84050039013e2d2819a809b02d4097403d8006006436b869318561ae40a1803d2d6a337a01ec6b92d6a1c1a01bcda11b4a117466b400d80325a4c07e8cd2800700f4006801904e61ae4026804f19ae47d421c8003006e337407e800d199e00f412486d70d7620f402f8033081e104484a8cd9097a393c15884c7283233446718cc50c0e17340038063053606cc0b190cf198e1514670404f806e013466e800300321aec22c8cd919c6181c2f08068809b000c01e8249001a00dc0278d6b059a01346d2845b1b62371430385cd0bc2369401f80192d261a9436b86bb0d4e001c03b86f90f1608b41bc8d25214e4c3c6dd84b90c5615b4202809a809b00dc006804f1ad60064b49803d04921ae436b86bb087247d46e286070b9a013441e805f0066104484a84bd1c9e0ac47138d791a2245843a2923c809f000c01e8249001a1ae422f845d009e35c46b38d6908725b9c49180c1092633c46a78d7305a219dc4e9404f88ba117c001803d049200dc00c86bb009a59bc30385cd009e50a42f080531b59013e35c86d70d7610e48fa883d00be248c0198411212a12f472782b1124a35dc68791610e8a44e2026c03d001a0132001c03d0492003401b80190d7236246698d652d26000c37c878b08be11746c18d851b1e248c06086071aa2598ca3c40038032117c6c186b908ba361420796e70676000a01ec037007a013c02e860f1b890176307966e807b00f4027c60f19c500f601b805d0c1e3714052803c8097012c0278ccd04a6353a027c2590e15012e00c8cd31aa2093c6b2400d80321b5c35d800d009e18249ad804b1ac20b040ba404b80321b5c35d81eb0095013e00c804f001a181c13d404f800e07ac00686a9048d003601b80190d76013c0068ce319ba178c034cce500a719dc202829c801b003414c8053009e00dc03485e90bc6098cb3280811b8e0b441fb89e081031aec22e8db905a219dc4f083e9053901a601b8053009e37140348dd30bea42ca034c2490d4a1a8c32180810bf100360298249009e00dc034800d0bd217d46e28dd301030204b378d60810319dc16886b908be36ac21c96e70926274c680400d806e01a4029804f2166178c1319665001a36e422e8dc6801b1a9435c86d7001a36c426a845b1b4a5cbc21c86f90df6124c3c38705286233ec474862b1b76432c206846f0c2a35e2006c6bb001901a6029804f006e1aec6718cdd0bc6098c6728ccd001b19dc006823f0aad017601b860f2165014e02e804f006e17a42fa8dc500a6374a02ec03700ba178c859405d8d4a1a8c35040538cee002c114404f806e00646c78d8919a617a422e8d84808f189c865403d9ac2006436b86bb058e05d201bc03d19be00dc01e8dcb0c1e006430388cd0492006435c8d5d1b1601746d9403d808e00dc00c86b90dae013c03280530c1e363c6b08d4d04b203d401e806901c236ac36d870d247e1704a3085cd09b600646c786f90df61e2c3829661286235c468082ed0bea040cb3a8dd301ce36fc16881b3253101a600c8d8f04b21ae421c84b30926090c6804053808e013c124803700321ae435d800704f610141398607053a078c0ac85e30bd20bb402991bf044616846af8d8d1b6a374401e83e7036602ca029c0070d761a9c2b883e7039601bc2b4857f02f9013e0238ce30c0e511c2d08ce1009e5aa42f482ed19b2006435d840500de19ac2a28cc6809f338c3078037009b00641394047809e338c3078037199a006402682730032332c66a81b919a609241678ce30bc617a46728cd909aa01ac1528046809f006435d804f07fe0882027c04f006e006413d404f80d2013401b860f00a605b400c88cd0032100c12486b90d76120c07d8019009e36140408da0809f00640418d811a86364468e84d505ba013a041c0652e5e1be40408d931a8a36b426a808881031ae435d843923ea12cc71381912e5e1bec382803d23ee33d493e8cec80a7014c307405b803236146ca8d47215a33e2029c24900d200f402d804d006e006435286a90dae) (q (ReplayFast.packedGroup 6 0x363c6e28db705a2132c033867701fa11646d58439092635340db817300d9008608385a12135004e000801d0022006435c86d7001e00f4349400f8022004a000c01d0022000c00c86a50d461aa435c86d70d76511c917922b214e139c2d0862b097248843498033005a101401d8001001e0e4400b8b911b4a36b433b829c8003007400880030d462ec4028802110fe0002010c019080a1b5c25c80110d4a18ac00186a90d721aec03d812b041608dc5c880e71b4632f404d401d8042007400880190dae1a4427680030d4a1a8c35c86bb080a0a74110802303c601e416a8dab05fa457c2fc4021800600740839205003e09a40088019004a00846a88d631a36357c6a78d0705a20de40e284d7004e34f2012c003003205ac202804f1b91008600e8003020e481400f802523060084134801100321aec202803b0412008c6d68d671a4236a46868d450cae0b441bc81c5004f03e405e4025803a000c0839205003e0084303867504d2092400880190d72009420281b1004e011c21c40278076009c0118cf6807700640118d82804f004400c802705a2598c6b9402793a6124c0688026804b00740018107240a007c01086070cea092400880191b9a362c6938dc919fa0b4426b8067038a204a00fc00310fe01f490c801f00031b5c00c82c70d76001c0058001044209e451e8a7904020afc01240218006007408380110d4a1a8c3548269025618143018445001a4cfc010800300ea007427684650f06201c3c087cb0d721aec01181e302b24ee46b38d212c0243b41bc8146803b510c00e801100321b5c34986a71b9a362c2d18dc91b8236cc33b8385214e159a00ec01d2886372a00ec4450022006436b86930027000c351860f04d20372008c643000601d400c8011080a008c00990ed28d2201c2b8878326be169a009c0030d7600640088405044201ec35c81590046001c00e803b007e05ac0b285ab0b4a21dc0099183035a024c1778474807f004401d86bb0d7200642028159003a000c110807b004606c401f81690082169c26f918300260bc40424041800600ec0d586bb0d7200642028159003a088403d86d710ee07343109512807f00ec0d580072bd100ee35d8019080a00de00380c2804f000c35c802308724a1467b8d450032360c00186bb044201e435c83fb025e27146868195296e34ca00ec6b90dae17049b089591081004635c854f0021004e00380191b0635146908d9307f60682008c6bb002202b401081e28023190c35d80130042453c001801100f21ae435d80230446078c0ac8da72c7210e421f96e7053a02a42598db3124a0cac68987f500c611240f440138032000c008807b0dae33f400e8013058d007600c8d8b000e00746ae82a7080a063a00ec0030027425c6e540118006006436b86bb10fe5a0400082c70235003600186b92cb5000e00886b9003a337c01f8cd90006335c22c803d19b9000e00e80110d7247d40018cc703a20872001c6b90872007466f803f19b201ac00c8cd300061b5c01b803b00820114259805911d21a4c66e843f001a012c00982cd0596333c03f8cd08027333466d84c5049200646698011000619d435286d7009a009c6688631002609bc378809719a9009e01980110926000c33a86a50d520bac0139335052e12d46658595036e01b2026c2490022000c33a80190dae0a6472282c100c206cc310404b8d72016421f800300321b5c21c84b30d2600ec12485c123ea004435d909504c6028405482b1199e21dc7138cd119aa49c466240458082007401b803b04921ae421c8cdf0032000c022804781ae153a022ccc30d7210e4249801919a6000c33a86d70d0212f4208883d027633344e982cd0596333c0238cd080830074671403b8c1a338a01bc01d0076002c01b403b8b9a1ae421c801919a6000c36b86bb096601644748c2b0d26337421f8cdb0c0a178c00684c50726333c6668071036e332a01bc6b90872124c00e801100061aec01b803b107a0e4c302837e80771ae436b843909260074008800300321aa435d8037107a0e4c2088605097a1a44277850b0cc64cd446a40379986006466980030cea1b5c66682c713a60b3416582d1199e3344672865b2195007600880190d7200dc273803b007e362c6d384392dce103c2c6849319fa20f400e82431ab900fe008800300321b5ca2385a1007d00ee01b801100321ae4020803b007a362a01dc0370076010600180190dae00fe61581430d2500ee01f8011006e000c33a803b1b96352c34080411b9900ee27386a7214e16841304037800619d400c86b9007610e4070803708be00fc22d8db11b0a1a046a38db900830b4432940378d7210e423980e10022000c33a8019006e360c2d08c550d0235140818dad19ee0b44209403b8076010400c845b1b0a000c070845f1b621a046dc82d10cea002c00c845b1b0a00fc02983e90045010623986b9002200dc01ec5a10a9d00ee24980190d721aec01d8db31b0a00f42598cf900821f7c14c82a70ee6355a020c0191b0a092412c80411aad00f635c854f0006006436b86931b0a1ae42e080111a8e00f46d7841111d20cec41e810b19f2343cb328877033e096402d403d8022351c2ca8db10006006436b8d8501ea1ae424980650cea11a4262909f0ee21e743cd84070f1202242368d950aa2074c022403b8d72) (ReplayFast.packedGroup 6 0x4e1128009803205e40158007007600e400480270b62007c0138013067200f49d9864714e601ea01ec07708d6019c0494009807600e40038575030205e431c828f001217b4a9984690c864b543dd83c510361b7436386cb014e01944bf803c8013006400f803b00720f1400480b500f100261e9808b005612c4004808703fe029c00d920f015500ee0038019030a05e40458343029202cc06f803b257102ce0068027002602dc40a87b5234602cc03d40b78aea23b4b0680c5010502d614e80012766009a059c46b25aa54ac04840b195d2025400184e3035a22bca7483be80e3191c03840a587820efc0e9833480e701dc03c82ff00ad013603780a4805b00b40264005a7320012016d399019a00ac05188fb00590136058800b002e01cc1e680c5009902c6062800b009e0f2c02640af8c8e01da038c281053a0f3400b8070815b016c8338092800715a400140a58ad6000a04ac56d000501be0c4800280db149c00140698a52000a033c6c9045d00269238008807b491c162401b8116006a01cc0670072003403e4039892600f403e802b014e193401c403d80fa19d401580390c8624bc01e406780320a0201cc4f712da4e4c3f49075085614bc01381f703fe16b40338493012a01a40378639051e50dc5cb84b100720fb45ce406987a6557c064806c80cf13dc4b686990e69014603b857713e637bc0528643125e009a024c00b00e5008e0118050805f01e4aaf8080804f001c033802700d2002c1cb8049019a1492009c013005d015600980548043004c01040238026008a015c0130055003e009800e8157004c07940a980260692053c01303d1029600982348053004c01440a380260782050c01303b9027e009969c813b004c316409b80260e2204cc013229d025e0098992812b004c461409380263242048c013190d02260098b5a810b004c608408380263082040c013174501fe0098aca80fb004c59e407b802630b203cc01317c101de0098c4280eb004c61b4073802625c2038c013140d01be0098b2a80db004c58b406b80262d32034c013183d019e0098bce80cb004c5cc4063802629d2030c01315a9017e0098b0080bb004c57a405b802632d202cc01317a1015e0098a5c80a7004c570405180262a62027c013142501360098a2a8097004c5284049802629fa023c0131361010e0098a648083004c63840278026009c00180430082005c6598f89008e310427a961918de323c1aa92dc808f003402140418026010444e8524804f004c0138a05018a0f3429240278026010c4af8189008e009c8b281a91499009e009804312be009c10189090516244a013c013008606240398ae912be138c45789a7004e0ff2023c18915d2188c85e80731226242427188af035a0ac41df4043818a010a022c013009200aa021c01315fe0f2c2924041802603340058a7e807f004c5e7864717a100f60fd8280807707540434039863a0c34457818b077d004e0038012806351bc001402f97a22f3c9d98ba2802f256c9cc800d002e002c36d401792b6003421c93990b2a0a640c883e90032183c7c980b7002a1cec39c86fd0e0a005c75280ed012a010c01c8fbf26d238f200bc87f002e0aec71e8fbf2e5e401a010c02b00160084017895b001a00049cc8a5d14fe29944938a6a805f00841a9802f067a0562017c3530042006414e802b0532002c0c8806f085a003401789d709ee55043d387810f2e0bcc2334023800e3ef2010c02b00424a54015800700161014016802305ea1bac52e810d045100b60118004805700ac57d802d0d3500ae0158031183100ce28f89f314e620540bc87b50912056a018c00b273229e2016c0cd028900ae1f481c1019a078a013c1890abe0efa012c30f00dd0006000929c8047000442b40218002218a00fc0010ef10076000893480330004a0f401780020af200ac0010db1004e00a80170032033400e80ad016a004c005839f05c205bc49b8a308033033405a8849027d005e00c801d002a004c00f812d016a005c11e80212a76044c001401f816a007c97a823d004324dc149401f873e0e94694401d802a02b405a801d26c6005400e80b50026005c0748937022600bc06682e0803b00540098003003205ec0744019802a02d40a08015015a02d42a6819d067a326200ac01302a603340e04013802600541e5839b05f5001600090fb120e1014200876d000a28ec17185a7275e07cc1db813d026e1b642808640802b03140934013800203140098015161e1b145bb86d5100e1bd42ce852522aa27fc59a4013a1f6032a008c1152abd000e00180070022004c00a8bb88027004c0668007002a20e2009c00b0296031450f40118016001c001817d019a2912001c003002205f49cc81288023000cb42400f8c861934015400d800241fa001c0cd001629c2000c003000205a400880190dae003434880030d26000435c8165240a1a9435d8d8b1aba344c003835f1a9610141fd802303c62cac6d38213063610e2006c00100060064009800f001a05a420280231b4d004e00096bb000500060008dcb003a0004007800d0025007600880011b9a00646c582d11a4e000c36b86750d221a4c10a81071aba007c12482691ada52443a4875b22d633f48c180138062369a000c01d0022000c00c86d70002004c34880210022006435c8dd31a56))) (q (ReplayFast.packedGroup 5 0x3400480030455002600680030012045c015961b0112027c035807d21821e8c3e0801d03e20a0427c9198801b007c004c0032c3600b404c4005800a000c00680cd0045001600780130006001c00a8637000a0022009c0030089003e00a8013000601742ba8003001e004c090807f022e18d404d802b00c210c4872805c8027003c001806100ba045c00a801d0242017c03f809b005610c402989d70fc61e8c23487c10e220132007c003000e007c08f400d80060026005804e800700940078003002e00241db83d300de060400c802b000e328c9d1800d15ce004c235864712aa446c25140138b62006c040807b00f202bc40b80110a3e599c02b80cd00710036007800900320f4c0378179156a024a004c0030012003428c879e801b000c00b800f00de05e400c802b00260eec19b834915ce003401080258002009a010c5b10fb21edc40b90790035004e007806f02f20064015827d051e009c2d8800d00261f843eb87bb103241e403d81bf00ed0026007806f02f2000c00c80170056002495c83bb004e09f414385b100420094066884900261f843ed87bb0fd641e40398077015e19ea012c02b0b62003c037818102f2000c00b933b003200e40ac83c500e204c4b0b807908d20cfc0634021804e1474074804100aa59243ed87eb2ca2044402140098012000a00dc0af005d004e30c9375015d003e0d68003001e00261a18008801f000c1e082b106ca002601080388007007c00c802b0002009c2d8800900de000ca9e8ae7001e0f4c009804d012a15c406a85190d6a01b40348995078200d413e8151115600e419c803e8027003c004806f00062ba404788af09c600c4014400f8006002403795cb077a1ad40584003801201bc00a8003001e0efa001c001001201bc001800f856a06b2001c3d3004e01bc1e086b50d5e1acc1a48095000611a449c80a5110209fc1768603014d0026004800f00260a3c0ad92fb077e023c35983430032021c14e4013803200ac013801f001e002402d807708d6004c02c8349078209f494f87e10f7602b2009c07708d600ac2d8803d0d3e0cdc9d283bd0f760f4c40d94ae801f007c004800f004e004c03a95690121004e013802b0b624ecc03d93b30cea147c3648051102a1f6c3fb85832bb5003e33a80090c720a3c97d808d077e003c35983430692021c01c8b8f00660092004c08b02f20064004805b0026002c0318317003e01d401d80270036021c1fe403b812e0b9a009c0190012016c0bc8085001a004c01c80cd0686018c17f803b21fa4b2411d80970c1e047480b403b805603340318075013a09dc28e821903fa1fac01382f92ca1) (q (ReplayFast.packedGroup 2 0xc1e680488007000c0024007818a0006003800100720262000c001000b00140074007819a002c0258001078e013a000c019000202a40138003000e00dc0668647014200341e48011008d00360158003006e0d0c013800d0f9a216a006c083001a0192007c35301450036365814c8013028c002c0050796) (ReplayFast.packedGroup 0 0x70012000400180c50071000e00080052732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38584 : (runProg 6 (evenMask 217) (s38584,get4 s38584 0) p38584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h107 h110 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R Z7701 u44 44),(R u1 Z3 1)⟩,⟨Z875,(R (R Z5045 u114 114) u124 124),Z875,Z875⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5625,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2664,(R Z6777 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4243,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5190 u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1908,(R Z5797 u107 107),Z1908,Z1908⟩,⟨Z2910,(R Z6915 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z363 71),(R Z4547 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1201,(R Z5310 u124 124),Z1201,Z1201⟩,⟨Z2058,(R Z6094 u52 52),Z2058,Z2058⟩,⟨Z3357,(R Z7195 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z628 93),Z4932,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1381,Z5412,Z1381,Z1381⟩,⟨(R u63 Z2415 63),Z6498,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3653,(R (R Z7442 u52 52) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4055,(R Z7796 u52 52),(R u65 Z23 65)⟩,⟨(R Z915 u114 114),Z5081,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1706,(R Z5650 u124 124),Z1706,Z1706⟩,⟨Z2755,Z6810,Z2755,Z2755⟩⟩,⟨⟨Z289,(R Z4278 u107 107),Z289,Z289⟩,⟨Z1082,(R Z5213 u107 107),Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5826 u114 114) u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6990 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4603 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,Z5345,Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z6202,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,Z7227,Z3422,Z3422⟩⟩,⟨⟨(R u30 Z664 30),Z4953,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u28 Z1403 28),Z5461,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2485,Z6602,Z2485,Z2485⟩,⟨Z3707,(R (R Z7481 u52 52) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4110,(R Z7829 u44 44),(R u1 Z40 1)⟩,⟨Z966,Z5117,Z966,Z966⟩,⟨(R Z1763 u114 114),(R Z5748 u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2821 u114 114),Z6863,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4307 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1124 u94 94),(R Z5245 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1976 u110 110),(R Z5869 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3020 57),Z7046,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4678 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1265 121),Z5374,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2187 u110 110),(R Z6302 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3489,Z7277,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),Z4987,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5488 u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2551 121),(R Z6674 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3759,(R Z7550 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z87,Z4179,Z87,Z87⟩,⟨Z999,(R Z5151 u114 114),Z999,Z999⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5772 u124 124),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2857,(R Z6886 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z330 71),(R Z4445 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z5283 u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z6018,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7119,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4722 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u30 Z1305 30),Z5392,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2334,(R Z6394 u52 52),Z2334,Z2334⟩,⟨Z3560,(R Z7388 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5023 u107 107) u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1585,(R Z5606 u124 124),Z1585,Z1585⟩,⟨Z2645,(R Z6729 u52 52),Z2645,Z2645⟩,⟨Z3808,(R Z7621 u52 52),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R Z7714 u44 44),(R u1 Z11 1)⟩,⟨Z885,Z5057,Z885,Z885⟩,⟨(R u1 Z1663 1),Z5629,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6785 u80 80),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4254,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,Z5198,Z1053,Z1053⟩,⟨Z1919,(R (R Z5804 u107 107) u114 114),Z1919,Z1919⟩,⟨Z2917,Z6931,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z370 71),(R Z4567 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1207,(R Z5318 u107 107),Z1207,Z1207⟩,⟨Z2071,Z6118,Z2071,Z2071⟩,⟨Z3378,(R Z7201 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u93 Z635 93),Z4937,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1387,Z5433,Z1387,Z1387⟩,⟨(R (R Z2448 u107 107) u127 127),Z6514,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3663,(R Z7458 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4077,(R Z7806 u52 52),(R u65 Z28 65)⟩,⟨Z940,Z5085,Z940,Z940⟩,⟨(R u36 Z1723 36),(R (R Z5719 u107 107) u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2764,(R Z6816 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z293,(R Z4289 u114 114),Z293,Z293⟩,⟨(R u30 Z1093 30),Z5218,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1953,(R Z5835 u124 124),Z1953,Z1953⟩,⟨(R u121 Z2953 121),(R Z7018 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4614 u107 107) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z5349,Z1228,Z1228⟩,⟨(R u121 Z2128 121),Z6222,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,(R Z7246 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4959,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u28 Z1412 28),Z5469,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6618,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3713,(R (R Z7488 u52 52) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4126,(R (R Z7838 u44 44) u52 52),(R u1 Z44 1)⟩,⟨Z970,(R Z5121 u114 114),Z970,Z970⟩,⟨(R u36 Z1773 36),(R (R Z5755 u107 107) u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2828,Z6868,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z317 7),Z4329,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5264,Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5966,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7073 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z483,(R (R Z4686 u114 114) u124 124),Z483,Z483⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5378,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2212 u44 44),(R Z6330 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3501,Z7286,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z5005,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5496 u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6690 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,(R Z7564 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4191,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1006,(R (R Z5159 u107 107) u114 114),Z1006,Z1006⟩,⟨Z1871,(R (R Z5777 u114 114) u124 124),Z1871,Z1871⟩,⟨(R Z2872 u127 127),Z6890,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z334,Z4451,Z334,Z334⟩,⟨(R u71 Z1169 71),Z5288,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z6034,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7127,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z581 76),Z4906,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1339 u94 94),(R Z5397 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6422,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3585,(R Z7404 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u1 Z823 1),(R Z5030 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,(R Z5611 u114 114),Z1606,Z1606⟩,⟨Z2649,(R Z6749 u80 80),Z2649,Z2649⟩,⟨Z3826,(R (R Z7628 u44 44) u52 52),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R Z7727 u44 44),(R u1 Z15 1)⟩,⟨Z901,Z5069,Z901,Z901⟩,⟨(R u65 Z1692 65),(R Z5636 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,(R (R Z6791 u52 52) u80 80),Z2719,Z2719⟩⟩,⟨⟨Z247,Z4263,Z247,Z247⟩,⟨(R u93 Z1060 93),(R Z5202 u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1923,(R (R Z5814 u107 107) u124 124),Z1923,Z1923⟩,⟨(R Z2926 u128 128),Z6951,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4575,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1213,Z5322,Z1213,Z1213⟩,⟨(R Z2078 u100 100),Z6150,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3385,Z7208,Z3385,Z3385⟩⟩,⟨⟨Z652,(R Z4943 u107 107),Z652,Z652⟩,⟨(R Z1391 u92 92),(R Z5437 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6530,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3671,(R (R Z7464 u44 44) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4083,(R Z7814 u44 44),(R u65 Z32 65)⟩,⟨Z945,Z5092,Z945,Z945⟩,⟨Z1729,Z5729,Z1729,Z1729⟩,⟨(R Z2770 u125 125),(R Z6827 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z297,Z4295,Z297,Z297⟩,⟨Z1108,Z5237,Z1108,Z1108⟩,⟨Z1962,(R Z5845 u124 124),Z1962,Z1962⟩,⟨(R u121 Z2961 121),(R Z7027 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4642 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1232,Z5365,Z1232,Z1232⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6258,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3446,Z7265,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4964 u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5474 u107 107),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u57 Z2512 57),Z6634,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3722,Z7494,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4138,(R (R Z7844 u44 44) u52 52),(R u65 Z64 65)⟩,⟨(R u28 Z975 28),(R Z5125 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1814 u100 100),Z5761,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2836 63),Z6875,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4347 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5273,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5982,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R (R Z7078 u44 44) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4699,Z493,Z493⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5383 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3517,(R Z7292 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),Z5009,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u30 (R Z1521 u29 29) 30),(R Z5506 u124 124),(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨(R Z2634 u52 52),Z6706,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3782,(R Z7603 u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1015,(R Z5170 u124 124),Z1015,Z1015⟩,⟨Z1896,(R Z5786 u124 124),Z1896,Z1896⟩,⟨(R Z2876 u127 127),Z6895,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4458,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z5293,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2036 36),Z6050,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3326,Z7157,Z3326,Z3326⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4919 u124 124),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u28 Z1343 28),(R Z5401 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2401,(R Z6442 u52 52),Z2401,Z2401⟩,⟨Z3609,(R Z7418 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),(R Z5036 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u28 Z1611 28),(R Z5615 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2656,Z6757,Z2656,Z2656⟩,⟨Z3830,(R Z7639 u44 44),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R Z7732 u52 52),(R u65 Z19 65)⟩,⟨Z911,Z5077,Z911,Z911⟩,⟨(R u65 Z1700 65),(R (R Z5641 u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6799,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4271,Z270,Z270⟩,⟨Z1076,(R Z5206 u124 124),Z1076,Z1076⟩,⟨Z1931,Z5820,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6981,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4594 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1220,Z5341,Z1220,Z1220⟩,⟨Z2083,(R Z6174 u80 80),Z2083,Z2083⟩,⟨Z3412,Z7222,Z3412,Z3412⟩⟩,⟨⟨Z657,Z4947,Z657,Z657⟩,⟨(R u28 Z1396 28),(R Z5441 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6582,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3677,(R Z7471 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4098 u114 114),(R Z7823 u44 44),(R u1 Z36 1)⟩,⟨Z952,Z5098,Z952,Z952⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5740 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z2807 126),(R Z6859 u44 44),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4300,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,(R Z5241 u114 114),Z1115,Z1115⟩,⟨(R Z1971 u110 110),(R (R Z5858 u114 114) u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7031 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4659,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1239 57),Z5369,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,(R Z6278 u44 44),Z2171,Z2171⟩,⟨Z3470,Z7273,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),Z4983,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1490 93),(R Z5482 u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2544 121),Z6650,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3738,(R Z7520 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4150,(R Z7848 u52 52),(R u65 Z68 65)⟩,⟨Z982,Z5144,Z982,Z982⟩,⟨(R u36 Z1819 36),(R Z5766 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2848,(R Z6881 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),(R Z4364 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5278 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z6002,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7104,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4713 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u30 Z1293 30),(R Z5387 u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6378,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,(R Z7351 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R Z780 u12 12),(R Z5015 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u93 Z1580 93),Z5601,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2640,(R Z6716 u80 80),Z2640,Z2640⟩,⟨Z3801,Z7613,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4227,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1021 u92 92),(R (R Z5181 u114 114) u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1900,(R Z5792 u107 107),Z1900,Z1900⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6899 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4530 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z5299 u114 114),Z1193,Z1193⟩,⟨Z2044,Z6074,Z2044,Z2044⟩,⟨Z3351,(R (R Z7168 u44 44) u52 52),Z3351,Z3351⟩⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨(R u28 Z1349 28),(R (R Z5406 u114 114) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2408,Z6474,Z2408,Z2408⟩,⟨Z3645,(R Z7433 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z854 65),(R Z5040 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u30 (R u28 Z1618 28) 30),(R Z5620 u107 107),(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨Z2660,(R Z6762 u52 52),Z2660,Z2660⟩,⟨Z3837,(R (R Z7683 u44 44) u52 52),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R Z7703 u52 52),(R u1 Z4 1)⟩,⟨Z877,(R Z5049 u124 124),Z877,Z877⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5626 u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2665,(R Z6779 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4246 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5193,Z1046,Z1046⟩,⟨Z1909,(R Z5798 u107 107),Z1909,Z1909⟩,⟨Z2911,Z6916,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z364 71),(R Z4548 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1203,Z5314,Z1203,Z1203⟩,⟨Z2059,Z6098,Z2059,Z2059⟩,⟨Z3372,(R Z7197 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z629,Z4933,Z629,Z629⟩,⟨Z1384,(R Z5413 u124 124),Z1384,Z1384⟩,⟨(R u63 Z2417 63),Z6502,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3656,(R Z7443 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,Z7798,(R u65 Z25 65)⟩,⟨(R Z916 u114 114),(R Z5082 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1712,Z5714,Z1712,Z1712⟩,⟨Z2757,Z6811,Z2757,Z2757⟩⟩,⟨⟨Z290,(R Z4280 u107 107),Z290,Z290⟩,⟨(R u30 Z1084 30),Z5214,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5828,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6991,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4605 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1225,(R Z5346 u114 114),Z1225,Z1225⟩,⟨(R u121 Z2117 121),Z6206,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,Z7237,Z3424,Z3424⟩⟩,⟨⟨(R u30 Z666 30),Z4955,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u28 Z1405 28),(R Z5462 u124 124),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6606,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3708,(R Z7482 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4114 u124 124),(R Z7830 u52 52),(R u1 Z41 1)⟩,⟨Z967,(R Z5118 u107 107),Z967,Z967⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5750 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2825,Z6864,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R Z4308 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),Z5258,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7052,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4679 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5375,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2188 u110 110),(R Z6306 u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3495,(R Z7283 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z722 7),Z4988,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5490,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2570,Z6678,Z2570,Z2570⟩,⟨Z3760,(R Z7555 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,(R Z4182 u124 124),Z88,Z88⟩,⟨Z1000,Z5153,Z1000,Z1000⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5774 u114 114),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2858,Z6887,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),(R Z4446 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5285,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z6022 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7121,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4723 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1322,Z5393,Z1322,Z1322⟩,⟨Z2336,Z6398,Z2336,Z2336⟩,⟨Z3581,Z7389,Z3581,Z3581⟩⟩,⟨⟨Z811,(R Z5025 u107 107),Z811,Z811⟩,⟨(R u93 Z1590 93),(R Z5608 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2646,Z6730,Z2646,Z2646⟩,⟨Z3823,Z7624,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z7718,(R u1 Z12 1)⟩,⟨Z891,Z5058,Z891,Z891⟩,⟨(R u1 Z1666 1),(R Z5630 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6786 u80 80),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4255,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1054 93),(R Z5199 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1920,(R (R (R Z5805 u107 107) u114 114) u124 124),Z1920,Z1920⟩,⟨Z2920,(R Z6941 u80 80),Z2920,Z2920⟩⟩,⟨⟨(R Z386 u80 80),Z4570,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1209,Z5319,Z1209,Z1209⟩,⟨Z2072,Z6134,Z2072,Z2072⟩,⟨Z3380,Z7202,Z3380,Z3380⟩⟩,⟨⟨(R u93 Z641 93),Z4939,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1388 u92 92),(R Z5434 u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2449 u107 107),(R Z6518 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3666,(R (R Z7459 u52 52) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4079,(R Z7808 u44 44),(R u65 Z29 65)⟩,⟨Z941,(R Z5086 u124 124),Z941,Z941⟩,⟨(R u36 Z1724 36),(R Z5721 u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2766 u125 125),Z6822,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z294,(R Z4290 u114 114),Z294,Z294⟩,⟨Z1103,Z5219,Z1103,Z1103⟩,⟨Z1954,(R Z5840 u114 114),Z1954,Z1954⟩,⟨(R u121 Z2955 121),(R Z7020 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R (R Z4615 u107 107) u124 124),Z436,Z436⟩,⟨Z1229,(R Z5350 u124 124),Z1229,Z1229⟩,⟨Z2136,(R Z6226 u52 52),Z2136,Z2136⟩,⟨Z3441,Z7247,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4960 u114 114),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5470,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z6622 u52 52),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3716,Z7490,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R Z7840 u52 52),(R u1 Z45 1)⟩,⟨Z971,Z5122,Z971,Z971⟩,⟨Z1791,(R Z5757 u107 107),Z1791,Z1791⟩,⟨Z2829,Z6869,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z318 71),Z4330,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5266 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5970 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7074 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z484,(R (R Z4688 u114 114) u124 124),Z484,Z484⟩,⟨(R u121 Z1276 121),Z5379,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2214 u44 44),(R (R Z6334 u44 44) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3503,(R Z7287 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R Z5006 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5497 u114 114) u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6694 u44 44) u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3776,(R Z7576 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4192,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,(R (R Z5163 u107 107) u124 124),Z1008,Z1008⟩,⟨Z1879,Z5779,Z1879,Z1879⟩,⟨(R Z2873 u127 127),Z6892,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4454,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5289,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6038,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R Z7148 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z587 76),Z4908,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5398,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6430,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3586,(R Z7406 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z840 65),Z5032,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5612,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2651,Z6750,Z2651,Z2651⟩,⟨Z3827,(R Z7630 u52 52),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R (R Z7728 u44 44) u52 52),(R u1 Z16 1)⟩,⟨Z902,(R Z5071 u124 124),Z902,Z902⟩,⟨(R u65 Z1694 65),(R Z5638 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,(R Z6792 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z267,Z4264,Z267,Z267⟩,⟨(R u93 Z1064 93),Z5203,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1924,(R Z5817 u114 114),Z1924,Z1924⟩,⟨(R Z2928 u128 128),(R Z6957 u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4578,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1215,Z5323,Z1215,Z1215⟩,⟨(R Z2079 u100 100),(R Z6154 u44 44),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3386,Z7210,Z3386,Z3386⟩⟩,⟨⟨Z653,Z4944,Z653,Z653⟩,⟨(R Z1392 u92 92),Z5438,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6570,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3672,(R (R Z7466 u52 52) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4086 u107 107),(R Z7815 u52 52),(R u65 Z33 65)⟩,⟨Z947,(R Z5093 u107 107),Z947,Z947⟩,⟨Z1732,(R Z5730 u124 124),Z1732,Z1732⟩,⟨(R Z2771 u125 125),(R Z6837 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z298,Z4297,Z298,Z298⟩,⟨Z1109,(R Z5238 u107 107),Z1109,Z1109⟩,⟨Z1963,(R Z5848 u124 124),Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z7028,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4643 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1233,Z5366,Z1233,Z1233⟩,⟨(R (R Z2160 u44 44) u58 58),Z6262,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3447,Z7267,Z3447,Z3447⟩⟩,⟨⟨Z705,Z4980,Z705,Z705⟩,⟨(R u93 Z1484 93),(R (R Z5475 u107 107) u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2515 57),(R Z6638 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3733,Z7496,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R Z7845 u44 44),(R u65 Z65 65)⟩,⟨Z976,Z5138,Z976,Z976⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5762 u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2838,(R Z6876 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),Z4358,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5274,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5986,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7079 u80 80),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z509,(R Z4702 u124 124),Z509,Z509⟩,⟨Z1288,(R (R Z5384 u107 107) u114 114),Z1288,Z1288⟩,⟨Z2310,Z6366,Z2310,Z2310⟩,⟨Z3519,(R (R Z7303 u44 44) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),(R Z5010 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,Z5598,Z1553,Z1553⟩,⟨(R Z2635 u52 52),(R Z6710 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3784,Z7605,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4214,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1017 u92 92),Z5174,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1897,(R Z5789 u107 107),Z1897,Z1897⟩,⟨(R Z2877 u127 127),Z6896,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4462 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,Z5294,Z1177,Z1177⟩,⟨Z2038,Z6058,Z2038,Z2038⟩,⟨Z3328,Z7164,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4921,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1344 28),(R Z5403 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2402,Z6446,Z2402,Z2402⟩,⟨Z3611,(R (R Z7421 u52 52) u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z849 65),Z5037,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u28 Z1612 28),(R Z5617 u107 107),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2657,Z6758,Z2657,Z2657⟩,⟨Z3831,(R Z7665 u52 52),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R Z7778 u44 44),(R u65 Z20 65)⟩,⟨(R Z912 u114 114),Z5078,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1701 65),Z5643,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6801,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z286,Z4272,Z286,Z286⟩,⟨Z1077,Z5209,Z1077,Z1077⟩,⟨Z1937,(R Z5821 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z6983,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4598 u107 107) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,Z5342,Z1221,Z1221⟩,⟨(R u57 Z2086 57),Z6178,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R Z7223 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u30 Z658 30),Z4948,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u28 Z1398 28),Z5454,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6586 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3689,(R (R Z7472 u52 52) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4103,(R Z7825 u52 52),(R u1 Z37 1)⟩,⟨Z956,Z5099,Z956,Z956⟩,⟨(R Z1760 u100 100),(R (R Z5741 u114 114) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2812 126),Z6860,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4303,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,Z5242,Z1118,Z1118⟩,⟨(R Z1972 u110 110),(R (R Z5860 u114 114) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7032 u44 44) u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4666 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1250 57),Z5370,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2177,(R Z6286 u52 52),Z2177,Z2177⟩,⟨Z3471,(R Z7274 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z4984,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5484,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6654,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,(R Z7537 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4154 u107 107),(R (R Z7849 u44 44) u52 52),(R u65 Z69 65)⟩,⟨(R u28 Z984 28),Z5145,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1822 36),(R Z5768 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2852,(R Z6883 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z327 71),Z4430,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z5279 u107 107) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z6006,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z3231 63),(R Z7105 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z519,(R Z4714 u124 124),Z519,Z519⟩,⟨(R u30 (R u28 Z1299 28) 30),(R (R Z5388 u107 107) u124 124),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6382,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,(R Z7373 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R Z781 u12 12),Z5017,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u93 Z1581 93),(R Z5602 u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2642,Z6718,Z2642,Z2642⟩,⟨Z3803,(R Z7614 u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4231 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1022 u92 92),Z5183,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1902,(R Z5793 u107 107),Z1902,Z1902⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6900,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4531 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,(R (R Z5301 u114 114) u124 124),Z1195,Z1195⟩,⟨Z2045,Z6082,Z2045,Z2045⟩,⟨Z3352,(R Z7170 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z620 u29 29),Z4927,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1358,Z5408,Z1358,Z1358⟩,⟨(R u63 Z2409 63),(R Z6478 u44 44),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3647,(R Z7435 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z856 65),(R Z5042 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u28 Z1623 28),(R Z5621 u107 107),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2661,Z6763,Z2661,Z2661⟩,⟨Z3840,(R Z7684 u44 44),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R Z7708 u44 44),(R u1 Z5 1)⟩,⟨Z879,(R Z5052 u124 124),Z879,Z879⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5627,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2699,(R Z6780 u80 80),Z2699,Z2699⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4247 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u29 29),Z5195,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1911,(R Z5799 u107 107),Z1911,Z1911⟩,⟨Z2914,Z6920,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,Z5316,Z1205,Z1205⟩,⟨Z2064,(R Z6110 u80 80),Z2064,Z2064⟩,⟨Z3373,(R (R Z7198 u44 44) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z631 93),Z4934,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1385,(R Z5415 u124 124),Z1385,Z1385⟩,⟨Z2429,Z6506,Z2429,Z2429⟩,⟨Z3658,(R Z7454 u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4060,(R Z7799 u44 44),(R u65 Z26 65)⟩,⟨Z917,Z5083,Z917,Z917⟩,⟨(R u36 Z1715 36),(R Z5715 u124 124),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2758,Z6813,Z2758,Z2758⟩⟩,⟨⟨Z291,Z4282,Z291,Z291⟩,⟨(R u30 Z1087 30),Z5215,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5832,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z7014 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4607 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1226,Z5347,Z1226,Z1226⟩,⟨(R u121 Z2119 121),Z6214,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,Z7241,Z3425,Z3425⟩⟩,⟨⟨(R u30 Z669 30),Z4956,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u28 Z1407 28),Z5466,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6610,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3710,(R (R Z7483 u44 44) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4115 u124 124),(R Z7832 u52 52),(R u1 Z42 1)⟩,⟨Z968,Z5119,Z968,Z968⟩,⟨Z1765,(R Z5753 u107 107),Z1765,Z1765⟩,⟨Z2826,(R Z6865 u44 44),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),Z4318,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R Z5259 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),Z5958,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z7064 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4682 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1270 121),(R Z5376 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R Z6318 u80 80),Z2207,Z2207⟩,⟨Z3498,Z7284,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R Z4989 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5492 u124 124),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6682 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3762,(R Z7559 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4183 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,(R Z5155 u124 124),Z1002,Z1002⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5775 u114 114),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2863,Z6888,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),(R Z4447 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5286 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6026,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R Z7124 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z574 76),Z4904,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5394,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3582,(R Z7392 u44 44),Z3582,Z3582⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5027 u107 107) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1591 93),Z5609,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2647,(R Z6746 u52 52),Z2647,Z2647⟩,⟨Z3824,(R Z7625 u52 52),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R Z7719 u44 44),(R u1 Z13 1)⟩,⟨Z892,Z5060,Z892,Z892⟩,⟨(R u1 Z1672 1),(R Z5632 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z6787 u80 80),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4261,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,Z5200,Z1056,Z1056⟩,⟨Z1921,(R (R Z5809 u107 107) u124 124),Z1921,Z1921⟩,⟨Z2923,(R (R Z6942 u44 44) u80 80),Z2923,Z2923⟩⟩,⟨⟨Z387,Z4571,Z387,Z387⟩,⟨Z1210,Z5320,Z1210,Z1210⟩,⟨Z2076,Z6138,Z2076,Z2076⟩,⟨Z3382,Z7206,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z644 93),Z4941,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1389 u92 92),Z5435,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6522,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3668,(R Z7461 u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4081,(R Z7810 u52 52),(R u65 Z30 65)⟩,⟨Z942,Z5089,Z942,Z942⟩,⟨(R u36 Z1726 36),(R (R Z5723 u107 107) u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2767 u125 125),Z6823,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z295,(R Z4291 u114 114),Z295,Z295⟩,⟨Z1105,(R Z5220 u124 124),Z1105,Z1105⟩,⟨Z1957,(R (R Z5841 u114 114) u124 124),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z7021,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,Z4631,Z440,Z440⟩,⟨Z1230,Z5363,Z1230,Z1230⟩,⟨Z2145,(R Z6234 u80 80),Z2145,Z2145⟩,⟨Z3443,(R Z7261 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4962,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5471 u124 124),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2507,Z6626,Z2507,Z2507⟩,⟨Z3718,Z7492,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R Z7842 u52 52),(R u65 Z62 65)⟩,⟨(R u28 Z972 28),Z5123,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1803,(R Z5758 u107 107),Z1803,Z1803⟩,⟨(R u63 Z2830 63),(R Z6872 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4334 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5270,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7075 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z485,Z4695,Z485,Z485⟩,⟨(R u121 Z1277 121),(R Z5380 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2281 76),(R (R Z6342 u52 52) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3505,(R (R Z7288 u44 44) u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),Z5007,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5501 u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2613,(R Z6698 u44 44),Z2613,Z2613⟩,⟨Z3778,(R Z7586 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4195,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1009,Z5167,Z1009,Z1009⟩,⟨Z1893,Z5783,Z1893,Z1893⟩,⟨Z2874,Z6893,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z336 7),Z4455,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5290 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z6042 u80 80),Z2030,Z2030⟩,⟨Z3324,Z7153,Z3324,Z3324⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4914,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1341,Z5399,Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6434 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3603,(R (R Z7409 u52 52) u80 80),Z3603,Z3603⟩⟩,⟨⟨(R u65 Z843 65),Z5033,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u30 Z1608 30),Z5613,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2652,Z6751,Z2652,Z2652⟩,⟨Z3828,(R Z7632 u52 52),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R Z7729 u44 44),(R u1 Z17 1)⟩,⟨Z904,Z5073,Z904,Z904⟩,⟨(R u65 Z1695 65),(R Z5639 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z6793,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4269,Z268,Z268⟩,⟨(R u93 Z1067 93),Z5204,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1925,Z5818,Z1925,Z1925⟩,⟨(R Z2929 u128 128),(R Z6969 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4582 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1217,Z5324,Z1217,Z1217⟩,⟨(R Z2081 u100 100),Z6158,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3388,(R Z7213 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z654,Z4945,Z654,Z654⟩,⟨Z1393,Z5439,Z1393,Z1393⟩,⟨Z2454,Z6574,Z2454,Z2454⟩,⟨Z3674,(R Z7469 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4094,(R Z7817 u52 52),(R u65 Z34 65)⟩,⟨Z948,Z5094,Z948,Z948⟩,⟨Z1743,(R Z5732 u114 114),Z1743,Z1743⟩,⟨(R u126 Z2800 126),(R Z6854 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4298,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1112,Z5239,Z1112,Z1112⟩,⟨Z1966,(R Z5850 u124 124),Z1966,Z1966⟩,⟨(R u121 Z2963 121),(R Z7029 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z466 u12 12),Z4655,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1234,(R Z5367 u114 114),Z1234,Z1234⟩,⟨(R (R Z2161 u46 46) u58 58),Z6266,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3449,(R Z7268 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),Z4981,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1485 93),(R Z5477 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2516 57),Z6642,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3735,Z7498,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R Z7846 u52 52),(R u65 Z66 65)⟩,⟨(R u28 Z978 28),(R Z5139 u107 107),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5764,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u63 Z2839 63),Z6877,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4362 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5275 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5994,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7080 u52 52) u80 80),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4703 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 (R u28 Z1289 28) 30),(R Z5385 u107 107),(R u30 (R u28 Z1289 28) 30),(R u30 (R u28 Z1289 28) 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6370,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,(R Z7330 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z774,Z5013,Z774,Z774⟩,⟨(R u63 Z1560 63),(R Z5599 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2637 u52 52),Z6713,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3787,Z7607,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,Z4215,Z141,Z141⟩,⟨(R Z1018 u92 92),(R Z5176 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1898,(R (R Z5790 u107 107) u114 114),Z1898,Z1898⟩,⟨Z2878,(R Z6897 u44 44),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),(R Z4463 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z5296 u124 124),Z1182,Z1182⟩,⟨(R u36 Z2041 36),Z6066,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3335,(R Z7165 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4922,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u28 Z1346 28),(R Z5404 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2404 63),Z6462,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3613,(R Z7422 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),Z5038,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1614,(R Z5618 u107 107),Z1614,Z1614⟩,⟨Z2658,Z6759,Z2658,Z2658⟩,⟨Z3833,(R Z7671 u52 52),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,Z7788,(R u65 Z21 65)⟩,⟨(R Z913 u114 114),(R Z5079 u107 107),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1703 65),(R Z5645 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6804 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4273,Z287,Z287⟩,⟨(R u30 Z1078 30),Z5211,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5824 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6985,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4599 u107 107) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,(R Z5343 u107 107),Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z6190,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,Z7224,Z3415,Z3415⟩⟩,⟨⟨(R u30 Z660 30),Z4949,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u28 Z1399 28),(R Z5458 u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6594 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3690,(R Z7473 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4106,(R Z7827 u44 44),(R u1 Z38 1)⟩,⟨Z958,(R Z5100 u124 124),Z958,Z958⟩,⟨(R (R Z1761 u100 100) u114 114),Z5743,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z2813 126),(R Z6861 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4305 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1121,Z5243,Z1121,Z1121⟩,⟨(R Z1974 u110 110),(R Z5864 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3018,(R Z7034 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z477 76),(R Z4667 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1251 57),(R Z5371 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2183 u110 110),(R Z6294 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3472,Z7275,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R Z4985 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5485,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R Z6658 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z7543,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4172,(R (R Z7851 u44 44) u52 52),(R u65 Z70 65)⟩,⟨(R u28 Z987 28),(R Z5146 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1825 36),Z5770,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2854,Z6884,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),(R Z4434 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5281 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z6010,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7107,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4715 u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5390,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R Z2321 u61 61),(R Z6386 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3548,(R Z7375 u52 52),Z3548,Z3548⟩⟩,⟨⟨Z782,Z5018,Z782,Z782⟩,⟨(R u93 Z1582 93),Z5603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2643,Z6725,Z2643,Z2643⟩,⟨Z3805,Z7615,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4235,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1023,(R Z5185 u124 124),Z1023,Z1023⟩,⟨Z1903,(R (R Z5794 u107 107) u124 124),Z1903,Z1903⟩,⟨(R (R Z2903 u52 52) u64 64),Z6910,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4535,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R Z5305 u124 124),Z1197,Z1197⟩,⟨(R u36 Z2047 36),(R Z6086 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3353,(R Z7172 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z621,Z4930,Z621,Z621⟩,⟨Z1378,Z5409,Z1378,Z1378⟩,⟨(R u63 Z2411 63),(R Z6486 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3649,(R Z7437 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z859,(R Z5043 u114 114),Z859,Z859⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5622 u107 107),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2662,(R Z6764 u80 80),Z2662,Z2662⟩,⟨Z3854,(R Z7685 u52 52),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R Z7710 u52 52),(R u1 Z6 1)⟩,⟨Z882,(R Z5054 u124 124),Z882,Z882⟩,⟨Z1659,Z5628,Z1659,Z1659⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z6781 u80 80),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4253,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1051 93),Z5197,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1914,(R (R Z5800 u107 107) u124 124),Z1914,Z1914⟩,⟨Z2916,(R Z6928 u44 44),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z367 71),(R Z4566 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1206,Z5317,Z1206,Z1206⟩,⟨Z2070,Z6114,Z2070,Z2070⟩,⟨Z3375,(R (R Z7200 u52 52) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z632,(R Z4935 u124 124),Z632,Z632⟩,⟨Z1386,Z5432,Z1386,Z1386⟩,⟨Z2431,Z6510,Z2431,Z2431⟩,⟨Z3661,(R (R Z7457 u44 44) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4062,(R Z7801 u52 52),(R u65 Z27 65)⟩,⟨Z938,Z5084,Z938,Z938⟩,⟨Z1720,(R Z5717 u107 107),Z1720,Z1720⟩,⟨Z2761,Z6815,Z2761,Z2761⟩⟩,⟨⟨Z292,Z4286,Z292,Z292⟩,⟨Z1088,(R Z5216 u114 114),Z1088,Z1088⟩,⟨Z1951,(R Z5833 u124 124),Z1951,Z1951⟩,⟨(R u121 Z2952 121),Z7017,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4610 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1227,Z5348,Z1227,Z1227⟩,⟨(R u121 Z2126 121),(R Z6218 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z7244 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z683,(R Z4957 u107 107),Z683,Z683⟩,⟨(R u28 Z1409 28),(R Z5467 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z6614 u44 44),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3712,(R (R (R Z7484 u44 44) u52 52) u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4116 u124 124),Z7834,(R u1 Z43 1)⟩,⟨Z969,Z5120,Z969,Z969⟩,⟨(R u36 Z1767 36),(R Z5754 u107 107),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u63 Z2827 63),(R Z6867 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4319,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R Z5262 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),Z5962,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7071 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4683 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1271 121),Z5377,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),(R Z6322 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3500,(R Z7285 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),Z5002,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5495 u114 114),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6686,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3763,(R (R Z7562 u44 44) u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4190,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,(R Z5157 u107 107),Z1003,Z1003⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5776 u114 114),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2864,Z6889,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z333 71),Z4450,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z5287,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z6030,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3320,(R Z7126 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z576 76),Z4905,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5395 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6418,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3583,(R (R Z7393 u44 44) u52 52),Z3583,Z3583⟩⟩,⟨⟨(R u1 Z817 1),Z5029,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u127 127),Z5610,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2648,Z6748,Z2648,Z2648⟩,⟨Z3825,(R Z7627 u44 44),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R Z7723 u44 44),(R u1 Z14 1)⟩,⟨Z895,Z5063,Z895,Z895⟩,⟨(R u65 Z1689 65),Z5634,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z6788 u80 80),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4262,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1058 93),Z5201,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1922,(R (R Z5812 u107 107) u124 124),Z1922,Z1922⟩,⟨(R Z2925 u128 128),(R (R Z6944 u52 52) u80 80),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4574,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R Z5321 u114 114),Z1212,Z1212⟩,⟨(R Z2077 u100 100),Z6142,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3384,Z7207,Z3384,Z3384⟩⟩,⟨⟨Z647,Z4942,Z647,Z647⟩,⟨(R Z1390 u92 92),Z5436,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2451 u127 127),(R Z6526 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3670,(R Z7463 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,(R (R Z7813 u44 44) u52 52),(R u65 Z31 65)⟩,⟨Z943,Z5091,Z943,Z943⟩,⟨(R u36 Z1728 36),Z5725,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R Z2769 u125 125),Z6824,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z296,Z4294,Z296,Z296⟩,⟨Z1106,Z5236,Z1106,Z1106⟩,⟨Z1960,Z5844,Z1960,Z1960⟩,⟨(R u121 Z2957 121),(R Z7023 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z4635,Z459,Z459⟩,⟨Z1231,(R Z5364 u107 107),Z1231,Z1231⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6246,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3445,(R Z7263 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4963,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5473 u107 107),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u57 Z2509 57),Z6630,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3719,Z7493,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4131,(R Z7843 u44 44),(R u65 Z63 65)⟩,⟨Z973,Z5124,Z973,Z973⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5759 u107 107) u124 124),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u63 Z2833 63),(R Z6874 u44 44),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4342,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5271 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z7077 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,Z4698,Z491,Z491⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5382 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6350,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3506,(R Z7289 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),Z5008,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5504 u124 124),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2632,(R Z6702 u52 52),Z2632,Z2632⟩,⟨Z3780,(R Z7601 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4203,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1012,Z5168,Z1012,Z1012⟩,⟨Z1894,(R Z5784 u124 124),Z1894,Z1894⟩,⟨(R Z2875 u127 127),Z6894,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4456,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5292 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2035 36),Z6046,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3325,(R Z7154 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4915 u114 114),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u28 Z1342 28),Z5400,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2347 u125 125),Z6438,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3606,(R Z7416 u80 80),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z845 65),(R Z5034 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u30 Z1609 30),Z5614,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2655,Z6756,Z2655,Z2655⟩,⟨Z3829,Z7634,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R Z7730 u52 52),(R u1 Z18 1)⟩,⟨Z907,Z5075,Z907,Z907⟩,⟨(R u65 Z1698 65),(R Z5640 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6795,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4270,Z269,Z269⟩,⟨Z1072,Z5205,Z1072,Z1072⟩,⟨Z1928,Z5819,Z1928,Z1928⟩,⟨(R Z2930 u128 128),Z6971,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4583 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1219,(R Z5325 u124 124),Z1219,Z1219⟩,⟨(R Z2082 u100 100),(R Z6162 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩,⟨⟨(R u30 Z655 30),(R Z4946 u114 114),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u28 Z1395 28),Z5440,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2463,Z6578,Z2463,Z2463⟩,⟨Z3675,(R (R Z7470 u44 44) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,Z4096,(R Z7821 u52 52),Z35⟩,⟨Z950,(R Z5096 u114 114),Z950,Z950⟩,⟨Z1756,(R Z5736 u124 124),Z1756,Z1756⟩,⟨(R u126 Z2806 126),Z6857,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4299,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨Z1969,(R (R Z5855 u114 114) u124 124),Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),Z7030,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),Z4658,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1235,Z5368,Z1235,Z1235⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6270,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3469,(R Z7270 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R Z4982 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1487 93),(R (R Z5479 u107 107) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2518 57),(R Z6646 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,(R Z7499 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,Z7847,(R u65 Z67 65)⟩,⟨(R u28 Z981 28),(R Z5142 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1817 u107 107),Z5765,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2842 63),(R (R Z6879 u44 44) u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4363 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5277 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5998,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),(R Z7093 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4711,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1290 28),(R Z5386 u107 107),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6374,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,(R Z7349 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R Z779 u12 12),Z5014,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1574 u29 29),Z5600,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2638 u52 52),Z6714,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3789,(R Z7608 u44 44),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4223,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1020 u92 92),(R Z5179 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1899,(R Z5791 u107 107),Z1899,Z1899⟩,⟨Z2888,Z6898,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),Z4514,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1189,(R Z5298 u114 114),Z1189,Z1189⟩,⟨(R u36 Z2042 36),Z6070,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3337,Z7166,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4924,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u28 Z1347 28),(R Z5405 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2407 63),Z6466,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3644,(R Z7423 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z853 65),Z5039,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u30 (R u28 Z1617 28) 30),(R (R Z5619 u107 107) u114 114),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2659,Z6761,Z2659,Z2659⟩,⟨Z3835,Z7679,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R Z7793 u44 44),(R u65 Z22 65)⟩,⟨(R Z914 u114 114),Z5080,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1704 65),(R Z5648 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2748,Z6807,Z2748,Z2748⟩⟩,⟨⟨Z288,Z4274,Z288,Z288⟩,⟨(R u30 Z1081 30),Z5212,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z1947 u54 54),(R Z5825 u114 114),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2947 57),(R Z6988 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4602 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,Z5344,Z1223,Z1223⟩,⟨(R u57 Z2095 57),Z6198,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3417,(R Z7225 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z663,(R Z4950 u124 124),Z663,Z663⟩,⟨(R u28 Z1401 28),Z5460,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6598,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3696,(R (R Z7479 u44 44) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4107,(R (R Z7828 u44 44) u52 52),(R u1 Z39 1)⟩,⟨Z964,Z5116,Z964,Z964⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5745 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z2818 126),Z6862,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4306 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),Z5244,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1975 u110 110),(R Z5866 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7036 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4675 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1256 u29 29),(R Z5373 u107 107),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R Z2185 u110 110),(R Z6298 u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3473,(R Z7276 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),Z4986,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5486 u124 124),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2550 121),(R Z6666 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3758,(R Z7544 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4176,(R Z7852 u52 52),(R u65 Z71 65)⟩,⟨Z997,Z5150,Z997,Z997⟩,⟨(R u36 Z1831 36),Z5771,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2855,Z6885,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),Z4442,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5282 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z6014 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7117,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4716 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1302 28),(R Z5391 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2332,Z6390,Z2332,Z2332⟩,⟨Z3550,(R Z7381 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R Z783 u12 12),(R Z5019 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1584,Z5604,Z1584,Z1584⟩,⟨Z2644,Z6726,Z2644,Z2644⟩,⟨Z3806,(R Z7616 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z194,Z4239,Z194,Z194⟩,⟨Z1027,(R Z5188 u124 124),Z1027,Z1027⟩,⟨Z1905,(R (R Z5796 u107 107) u114 114),Z1905,Z1905⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6913 u44 44),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4539,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1200,(R Z5308 u124 124),Z1200,Z1200⟩,⟨Z2054,Z6090,Z2054,Z2054⟩,⟨Z3355,Z7181,Z3355,Z3355⟩⟩,⟨⟨(R Z625 u29 29),(R Z4931 u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1379,(R Z5410 u124 124),Z1379,Z1379⟩,⟨(R u63 Z2413 63),Z6490,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3651,(R (R Z7440 u44 44) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z864,(R Z5044 u114 114),Z864,Z864⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5623 u107 107) u124 124),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2663,Z6774,Z2663,Z2663⟩,⟨Z3858,Z7698,Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38584 ok38584)
