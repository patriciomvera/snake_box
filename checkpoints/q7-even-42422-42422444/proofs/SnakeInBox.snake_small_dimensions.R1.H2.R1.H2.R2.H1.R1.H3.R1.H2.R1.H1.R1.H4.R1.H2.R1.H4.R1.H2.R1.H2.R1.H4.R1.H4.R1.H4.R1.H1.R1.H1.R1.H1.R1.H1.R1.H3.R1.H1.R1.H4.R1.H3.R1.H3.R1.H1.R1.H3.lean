import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s24746 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 819749693805658152) (lf 286725) (lf 286725)) (node (lf 12886417590) (lf 1008911876090413120) (lf 12886417590) (lf 12886417590)) (node (lf 15369543845) (lf 882782497342062600) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 936857580453101638) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 1117015860944044072) (lf 1812127763) (lf 1812127763)) (node (lf 1630402) (lf 9372062998708729348180) (lf 1630402) (lf 1630402)) (node (lf 1007735) (lf 6493920523659648335884) (lf 1007735) (lf 1007735)) (lf 589835)) (node (node (lf 12013838499) (lf 9150593961442522431532) (lf 12013838499) (lf 12013838499)) (node (lf 14698569923) (lf 1103472078054785036) (lf 14698569923) (lf 14698569923)) (node (lf 1007709) (lf 7453367392674450538516) (lf 1007709) (lf 1007709)) (lf 15435874328)) (node (node (lf 11068532859376786243596) (lf 119859653066816) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232909840411) (lf 1103496269055787046) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 7969786164642314584102) (lf 3195173) (lf 3195173)) (lf 8633850931400998748188))) (node (node (node (lf 872488965) (lf 981884780365135912) (lf 872488965) (lf 872488965)) (node (lf 175926223028272) (lf 1144030862041055304) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 747687700647411720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391851)) (node (node (lf 85771907383428) (lf 8264961094718503436332) (lf 85771907383428) (lf 85771907383428)) (node (lf 12101460469257547055112) (lf 1144042956669141078) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023651) (lf 765688905285713932) (lf 2023651) (lf 2023651)) (lf 1144034160575987723)) (node (node (lf 88255274378863047984037892) (lf 125356540198966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121510599237829) (lf 137998642167828) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902529118) (lf 972868784883023894) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 136347495497752)) (node (node (lf 8707709974640019669132) (lf 14227783764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 794717) (lf 1130534360165761072) (lf 794717) (lf 794717)) (node (lf 3457325) (lf 972878685991010346) (lf 3457325) (lf 3457325)) (lf 10469687324))) (node (node (node (lf 319495) (lf 954868679756480552) (lf 319495) (lf 319495)) (node (lf 13624713411) (lf 1117018059967332424) (lf 13624713411) (lf 13624713411)) (node (lf 9224435015574619766954) (lf 891809487940616200) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506553)) (node (node (lf 10330573011789929414664) (lf 954857684640268332) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5436432397) (lf 9150612004428334268512) (lf 5436432397) (lf 5436432397)) (node (lf 8121147479) (lf 891813890684928012) (lf 8121147479) (lf 8121147479)) (lf 327704)) (node (node (lf 12215181474) (lf 8043735279319965663286) (lf 12215181474) (lf 12215181474)) (node (lf 53332287348821) (lf 137999715434522) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 936859778536783894) (lf 3211529) (lf 3211529)) (lf 1026940568519524376)) (node (node (lf 11215908654132681342992) (lf 125358956118106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843297) (lf 138003205521470) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 936856486981271620) (lf 3440961) (lf 3440961)) (lf 1116978477548503068))) (node (node (node (lf 94568470126724) (lf 1035944469373550632) (lf 94568470126724) (lf 94568470126724)) (node (lf 6778691653) (lf 8634058127770183745620) (lf 6778691653) (lf 6778691653)) (node (lf 69826438291535) (lf 936856480001851400) (lf 69826438291535) (lf 69826438291535)) (lf 119852807421959)) (node (node (lf 103914386137229) (lf 9371900847131911159852) (lf 103914386137229) (lf 103914386137229)) (node (lf 7449731143) (lf 137999849668616) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 6494001592850987663380) (lf 206716307161176) (lf 206716307161176)) (lf 1116987273641295896)) (node (node (lf 10994736874783047434250) (lf 8634058111277509328950) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526963769417) (lf 138001058660388) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 7674638258362913259556) (lf 3162391) (lf 3162391)) (lf 10469310492)) (node (node (lf 34638307680279) (lf 136355146301546) (lf 34638307680279) (lf 34638307680279)) (node (lf 15504023779) (lf 1130517869235929162) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 130854232637534) (lf 3342673) (lf 3342673)) (lf 8265123215508996046876)))) (node (node (node (node (lf 286739) (lf 954857684640038952) (lf 286739) (lf 286739)) (node (lf 136352328261814) (lf 8412697187890150195264) (lf 136352328261814) (lf 136352328261814)) (node (lf 61029808136231) (lf 738671705165299720) (lf 61029808136231) (lf 61029808136231)) (lf 3490145)) (node (node (lf 1220629) (lf 1117018059967332392) (lf 1220629) (lf 1220629)) (node (lf 15436669122) (lf 1053962166686400598) (lf 15436669122) (lf 15436669122)) (node (lf 1007715) (lf 7305577262904345001996) (lf 1007715) (lf 1007715)) (lf 15033171975)) (node (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 51132995625029) (lf 134702523580428) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056413) (lf 7969885233938512265236) (lf 2056413) (lf 2056413)) (lf 105558888153112)) (node (node (lf 103915460059301) (lf 128655746220096) (lf 103915460059301) (lf 103915460059301)) (node (lf 104576584816600607743361050) (lf 134702523826218) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227943) (lf 909828290939273254) (lf 3227943) (lf 3227943)) (lf 819740898920677404))) (node (node (node (lf 2483200005) (lf 1116992771199516712) (lf 2483200005) (lf 2483200005)) (node (lf 106115557171377) (lf 126450683002952) (lf 106115557171377) (lf 106115557171377)) (node (lf 2040037) (lf 90164114522120) (lf 2040037) (lf 2040037)) (lf 3342703)) (node (node (lf 954848892909928580) (lf 11543314476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7181393995) (lf 9150593986731289870426) (lf 7181393995) (lf 7181393995)) (node (lf 2056403) (lf 76972122390540) (lf 2056403) (lf 2056403)) (lf 819740897712504856)) (node (node (lf 125355869642914) (lf 139650191573046) (lf 125355869642914) (lf 125355869642914)) (node (lf 9003002018649834406036) (lf 137999849668630) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204511772910) (lf 12348538902) (lf 140204511772910) (lf 140204511772910)) (lf 1026937269984591896)) (node (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (node (lf 761885) (lf 134703463465030) (lf 761885) (lf 761885)) (node (lf 3375413) (lf 7305793455477668479024) (lf 3375413) (lf 3375413)) (lf 126454307012636))) (node (node (node (lf 40134926082057) (lf 1053947873035026472) (lf 40134926082057) (lf 40134926082057)) (node (lf 14161600707) (lf 1117021358502264904) (lf 14161600707) (lf 14161600707)) (node (lf 7315742765) (lf 107764488110088) (lf 7315742765) (lf 7315742765)) (lf 3375485)) (node (node (lf 1270064574753816586) (lf 1026915279751938092) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 5436383245) (lf 9371999954911015813216) (lf 5436383245) (lf 5436383245)) (node (lf 8523800631) (lf 7969876222341210996748) (lf 8523800631) (lf 8523800631)) (lf 5771690008)) (node (node (lf 126456052375714) (lf 8634031089679745056822) (lf 126456052375714) (lf 126456052375714)) (node (lf 53332287348809) (lf 16443179034) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 107764488110106) (lf 3195149) (lf 3195149)) (lf 1026943867054456856)) (node (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (node (lf 1585320401457348688) (lf 891820486613844036) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227975) (lf 936857586492899398) (lf 3227975) (lf 3227975)) (lf 8265096193911231774748))) (node (node (node (lf 94568470126724) (lf 119852807929896) (lf 94568470126724) (lf 94568470126724)) (node (lf 116561454579844) (lf 8486511196778003169364) (lf 116561454579844) (lf 116561454579844)) (node (lf 17114718443) (lf 972886377069330440) (lf 17114718443) (lf 17114718443)) (lf 85767678558219)) (node (node (lf 1843357) (lf 1035922479141011500) (lf 1843357) (lf 1843357)) (node (lf 6510223433) (lf 16443179016) (lf 6510223433) (lf 6510223433)) (node (lf 16712130777) (lf 7969759133148945661972) (lf 16712130777) (lf 16712130777)) (lf 100061329932312)) (node (node (lf 15704883371) (lf 8486511180285328752694) (lf 15704883371) (lf 15704883371)) (node (lf 103972048106303450790821912) (lf 1130512369127571492) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293463) (lf 936849888569327652) (lf 3293463) (lf 3293463)) (lf 981870486713860124)) (node (node (lf 65424633159703) (lf 105558888218688) (lf 65424633159703) (lf 65424633159703)) (node (lf 15772475619) (lf 1130522267685158992) (lf 15772475619) (lf 15772475619)) (node (lf 3473749) (lf 108857959956542) (lf 3473749) (lf 3473749)) (lf 9150566931048665137180)))) (node (node (node (node (lf 1204357) (lf 1026915279751708712) (lf 1204357) (lf 1204357)) (node (lf 12684992669) (lf 8634103152771341254720) (lf 12684992669) (lf 12684992669)) (node (lf 13208400242012120989734) (lf 882786895388639240) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391845)) (node (node (lf 46731190542357) (lf 1117021358502264872) (lf 46731190542357) (lf 46731190542357)) (node (lf 48933703852103) (lf 1053965465221333078) (lf 48933703852103) (lf 48933703852103)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059)) (lf 15435874315)) (node (node (lf 1351717) (lf 9371999926323713490988) (lf 1351717) (lf 1351717)) (node (lf 12544200349672429731908) (lf 1130514566540247052) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007229) (lf 765702099425329174) (lf 2007229) (lf 2007229)) (lf 1116998268757737496)) (node (node (lf 97318390243469) (lf 704584) (lf 97318390243469) (lf 97318390243469)) (node (lf 137453719216330) (lf 138000118562858) (lf 137453719216330) (lf 137453719216330)) (node (lf 3457321) (lf 1071957877524906022) (lf 3457321) (lf 3457321)) (lf 8264961085922410414108))) (node (node (node (lf 11074117765) (lf 704552) (lf 11074117765) (lf 11074117765)) (node (lf 106115490054320) (lf 1008926169741606984) (lf 106115490054320) (lf 106115490054320)) (node (lf 61030076604459) (lf 90166262005768) (lf 61030076604459) (lf 61030076604459)) (lf 3424627)) (node (node (lf 10256777027746147745798) (lf 123156845821996) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14631395522) (lf 9371972930014716657754) (lf 14631395522) (lf 14631395522)) (node (lf 1728691) (lf 7969732107153134878732) (lf 1728691) (lf 1728691)) (lf 85767678558232)) (node (node (lf 1368103) (lf 8633941017687197483062) (lf 1368103) (lf 1368103)) (node (lf 52232775721031) (lf 12349038614) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 118759604551702) (lf 3195139) (lf 3195139)) (lf 1144030862041055256)) (node (node (lf 7449468971) (lf 14630469718) (lf 7449468971) (lf 7449468971)) (node (lf 15101305045) (lf 134704671424600) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 107764488110142) (lf 3506485) (lf 3506485)) (lf 7822284264148849655836))) (node (node (node (lf 106507) (lf 125351037042728) (lf 106507) (lf 106507)) (node (lf 8338874188302428700867) (lf 1008922871206690900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941739) (lf 118759604551688) (lf 1941739) (lf 1941739)) (lf 3473789)) (node (node (lf 1279072873654468620) (lf 1144008871808401452) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5436465227) (lf 9371999957110039068772) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 882786895388655636) (lf 17114800375) (lf 17114800375)) (lf 11543085080)) (node (node (lf 26940786647049) (lf 1008906378532274230) (lf 26940786647049) (lf 26940786647049)) (node (lf 48934106505241) (lf 138001997414426) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211535) (lf 972886377069330458) (lf 3211535) (lf 3211535)) (lf 1035953265466703896)) (node (node (lf 12282388643) (lf 136354475212896) (lf 12282388643) (lf 12282388643)) (node (lf 15101305041) (lf 138001863393348) (lf 15101305041) (lf 15101305041)) (node (lf 3408201) (lf 936859785516154954) (lf 3408201) (lf 3408201)) (lf 9150539909450900865052))) (node (node (node (lf 3288473613) (lf 136347495612456) (lf 3288473613) (lf 3288473613)) (node (lf 125358554259588) (lf 8486529211176512684116) (lf 125358554259588) (lf 125358554259588)) (node (lf 1958097) (lf 114355518177288) (lf 1958097) (lf 1958097)) (lf 11543085067)) (node (node (lf 1335331) (lf 8412697176895033917484) (lf 1335331) (lf 1335331)) (node (lf 1728595) (lf 138001997414408) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 101165002375188) (lf 2056315) (lf 2056315)) (lf 1053942375476805656)) (node (node (lf 26941055131685) (lf 8634103147273783115830) (lf 26941055131685) (lf 26941055131685)) (node (lf 136354476007636) (lf 1130534359360454692) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162395) (lf 7305793448880598712356) (lf 3162395) (lf 3162395)) (lf 1144000075715117084)) (node (node (lf 101717107957927) (lf 1116998268757803072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1603340847750594628) (lf 138003205570648) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3424599) (lf 891820484667686980) (lf 3424599) (lf 3424599)) (lf 9150593952646429409308)))) (node (node (node (node (lf 1597587) (lf 1144008871808172072) (lf 1597587) (lf 1597587)) (node (lf 1432179870104207406) (lf 1026937269984591944) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 16040911047) (lf 96760244649992) (lf 16040911047) (lf 16040911047)) (lf 3539301)) (node (node (lf 5704425477) (lf 819749695013699628) (lf 5704425477) (lf 5704425477)) (node (lf 44535120437257) (lf 1144039658134208598) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 792710503452557324) (lf 2007267) (lf 2007267)) (lf 119852807929863)) (node (node (lf 55528357437477) (lf 116560447045686) (lf 55528357437477) (lf 55528357437477)) (node (lf 12544200349672429617172) (lf 137998641578004) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1126034063100707004) (lf 792724797103849494) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 123151745351704)) (node (node (lf 6936768500368374268044) (lf 15435874376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6241869909) (lf 1130512369932877872) (lf 6241869909) (lf 6241869909)) (node (lf 3244331) (lf 7969885243834116915238) (lf 3244331) (lf 3244331)) (lf 9150404801462079504412))) (node (node (node (lf 13221798021) (lf 15435874344) (lf 13221798021) (lf 13221798021)) (node (lf 5033746499) (lf 1026943867054456904) (lf 5033746499) (lf 5033746499)) (node (lf 131407411765419) (lf 936839987327189000) (lf 131407411765419) (lf 131407411765419)) (lf 3408249)) (node (node (lf 48929945346069) (lf 136350985551916) (lf 48929945346069) (lf 48929945346069)) (node (lf 128657491845314) (lf 9371999951612480929882) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007253) (lf 7305703363693911605260) (lf 2007253) (lf 2007253)) (lf 1053928081825431576)) (node (node (lf 88858040197222780681601030) (lf 1035927976699035702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 103367511432038939215151174) (lf 138002265882646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 118753161887766) (lf 3318163) (lf 3318163)) (lf 128649974693912)) (node (node (lf 1450033) (lf 15704342614) (lf 1450033) (lf 1450033)) (node (lf 53332690034775) (lf 138001863180350) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 118759604551742) (lf 3277119) (lf 3277119)) (lf 1008892084880998428))) (node (node (node (lf 1155085) (lf 116554004594728) (lf 1155085) (lf 1155085)) (node (lf 5704851525) (lf 1144030862041071700) (lf 5704851525) (lf 5704851525)) (node (lf 1941677) (lf 108856349278216) (lf 1941677) (lf 1941677)) (lf 3383707)) (node (node (lf 12684861589) (lf 8412670155297269645356) (lf 12684861589) (lf 12684861589)) (node (lf 5302214727) (lf 16844505096) (lf 5302214727) (lf 5302214727)) (node (lf 17114783927) (lf 828752501322055700) (lf 17114783927) (lf 17114783927)) (lf 981879282806915096)) (node (node (lf 1400875) (lf 1116992771199778870) (lf 1400875) (lf 1400875)) (node (lf 53332287332377) (lf 138004682096666) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326223) (lf 7969759141945038684196) (lf 3326223) (lf 3326223)) (lf 1144042956669141016)) (node (node (lf 20669939732) (lf 136354743648356) (lf 20669939732) (lf 20669939732)) (node (lf 6913040483) (lf 1130517868967493702) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 114361558089808) (lf 3195211) (lf 3195211)) (lf 1026906483659030556))) (node (node (node (lf 5436219409) (lf 1053962166686400552) (lf 5436219409) (lf 5436219409)) (node (lf 98530627489893313900199942) (lf 9150621005030519259220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941681) (lf 666609712409772044) (lf 1941681) (lf 1941681)) (lf 12214255627)) (node (node (lf 3422904355) (lf 9371927868729675431980) (lf 3422904355) (lf 3422904355)) (node (lf 6107619411) (lf 138003205521416) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 972878684514615316) (lf 2089211) (lf 2089211)) (lf 704536)) (node (node (lf 26941055082509) (lf 9371999931821271629878) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 138001058676774) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 7969930278730879074340) (lf 3391773) (lf 3391773)) (lf 774704903586414620)) (node (node (lf 1107986675685277862) (lf 8634031095177303195712) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1603340847750348836) (lf 738667307118723080) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440987) (lf 936856480941473860) (lf 3440987) (lf 3440987)) (lf 9371972895929856196636))))) (node (node (node (node (node (lf 548869) (lf 11543085096) (lf 548869) (lf 548869)) (node (lf 136352328261814) (lf 1026926274868330560) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003074083391570215076) (lf 909804095508938760) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375457) (lf 972886377472131142) (lf 3375457) (lf 3375457))) (node (node (lf 12013707411) (lf 1144037459110920232) (lf 12013707411) (lf 12013707411)) (node (lf 15436669122) (lf 1008926169741606998) (lf 15436669122) (lf 15436669122)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947)) (lf 14227767307)) (node (node (lf 15235063971) (lf 9371954890327439704108) (lf 15235063971) (lf 15235063971)) (node (lf 14698569875) (lf 738667312957390860) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 7674728321559367811092) (lf 893021) (lf 893021)) (lf 15704342552)) (node (node (lf 97318390292645) (lf 123158187999296) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033349713947) (lf 1103500667102363686) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309861) (lf 101166210334758) (lf 3309861) (lf 3309861)) (lf 9150359765465805717532))) (node (node (node (lf 1409359877) (lf 1026920777309929512) (lf 1409359877) (lf 1409359877)) (node (lf 175926223028272) (lf 119852807929928) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 765702099425329160) (lf 1892581) (lf 1892581)) (lf 3441003)) (node (node (lf 954848892909928580) (lf 8412535047308448284716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12101460473106039095304) (lf 1144050653250650198) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2023635) (lf 101164465209356) (lf 2023635) (lf 2023635)) (lf 1144037459110920203)) (node (node (lf 125905692565667) (lf 126456051843126) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510599237781) (lf 1130534358286712852) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544902529086) (lf 792726996127137814) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 116554004594712)) (node (node (lf 8707709976289488437388) (lf 119860995244116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510321693) (lf 16443179070) (lf 6510321693) (lf 6510321693)) (node (lf 3178801) (lf 7969885246033140170794) (lf 3178801) (lf 3178801)) (lf 119857237147676))) (node (node (node (lf 581639) (lf 105558888153128) (lf 581639) (lf 581639)) (node (lf 14161584323) (lf 1144039658134208584) (lf 14161584323) (lf 14161584323)) (node (lf 1941613) (lf 936845484885409800) (lf 1941613) (lf 1941613)) (lf 3539321)) (node (node (lf 1261056275853246472) (lf 94563771940908) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 6241738821) (lf 9371972933313251541088) (lf 6241738821) (lf 6241738821)) (node (lf 8121147447) (lf 909828289194442764) (lf 8121147447) (lf 8121147447)) (lf 105557411561496)) (node (node (lf 15436406946) (lf 8265096208204882935862) (lf 15436406946) (lf 15436406946)) (node (lf 48934106603593) (lf 137999849668634) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 909817289648668698) (lf 3227913) (lf 3227913)) (lf 1035947767908483096)) (node (node (lf 11215908654132681310224) (lf 126458467762266) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332690018385) (lf 16845094974) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522881) (lf 972885284000301124) (lf 3522881) (lf 3522881)) (lf 1144000075715379228))) (node (node (node (lf 10470137988) (lf 1053958868151468072) (lf 10470137988) (lf 10470137988)) (node (lf 125908377182403) (lf 9150566961834990714964) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291503) (lf 972885277557686280) (lf 69826438291503) (lf 69826438291503)) (lf 136347495104523)) (node (node (lf 121506572181645) (lf 981879282807259180) (lf 121506572181645) (lf 121506572181645)) (node (lf 7449862223) (lf 138000118136840) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 828753600833699860) (lf 25233924214) (lf 25233924214)) (lf 12214255640)) (node (node (lf 129204227498147) (lf 9150566945342316298294) (lf 129204227498147) (lf 129204227498147)) (node (lf 53332287234073) (lf 137999715647524) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211543) (lf 7969786163542802956324) (lf 3211543) (lf 3211543)) (lf 85766739132444)) (node (node (lf 30239992635415) (lf 139653681234026) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772459235) (lf 1130522267282505802) (lf 15772459235) (lf 15772459235)) (node (lf 3375445) (lf 891820483057057854) (lf 3375445) (lf 3375445)) (lf 8412697168098940895260)))) (node (node (node (node (lf 548883) (lf 94563771711528) (lf 548883) (lf 548883)) (node (lf 16644571321) (lf 8486484164185122619456) (lf 16644571321) (lf 16644571321)) (node (lf 13208400242012121219142) (lf 747678904554258440) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3514795)) (node (node (lf 1946329107) (lf 1144039658134208552) (lf 1946329107) (lf 1946329107)) (node (lf 44535120453701) (lf 1117012562409111638) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007699) (lf 7453151215494289850380) (lf 1007699) (lf 1007699)) (lf 15033171979)) (node (node (lf 12013887651) (lf 9371972904725949218860) (lf 12013887651) (lf 12013887651)) (node (lf 51132995624981) (lf 101164466003980) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056381) (lf 7674755343157132083220) (lf 2056381) (lf 2056381)) (lf 981890277923356696)) (node (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584825607806998102042) (lf 138000118300714) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863)) (lf 7822239228152575868956))) (node (node (node (lf 4630683653) (lf 12885426216) (lf 4630683653) (lf 4630683653)) (node (lf 12953559225) (lf 128649974693960) (lf 12953559225) (lf 12953559225)) (node (lf 16644882660) (lf 891802890870751240) (lf 16644882660) (lf 16644882660)) (lf 3482023)) (node (node (lf 116558702747780) (lf 116559775957036) (lf 116558702747780) (lf 116558702747780)) (node (lf 58829979607107) (lf 9371954915616207143002) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 1071933684510310412) (lf 2056371) (lf 2056371)) (lf 10469212184)) (node (node (lf 1026915284114751620) (lf 864791188845625398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9002984002601856041108) (lf 138000118136854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114808566) (lf 108863999754262) (lf 17114808566) (lf 17114808566)) (lf 1035944469373550616)) (node (node (lf 7449485359) (lf 128657088397396) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 134703731900490) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 7969876242132420296752) (lf 3391797) (lf 3391797)) (lf 128653330300956))) (node (node (node (lf 79790579942186610048679940) (lf 116553870278696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15235342531) (lf 1144042956669141064) (lf 15235342531) (lf 15235342531)) (node (lf 893029) (lf 108863999754248) (lf 893029) (lf 893029)) (lf 3391869)) (node (node (lf 1286173) (lf 1035922479140896812) (lf 1286173) (lf 1286173)) (node (lf 7315529741) (lf 9372063005305799114848) (lf 7315529741) (lf 7315529741)) (node (lf 7986798679) (lf 7969885229540465754124) (lf 7986798679) (lf 7986798679)) (lf 125351036780568)) (node (node (lf 26940786663461) (lf 9150539923744552026166) (lf 26940786663461) (lf 26940786663461)) (node (lf 66526963769431) (lf 16845832218) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 108863999754266) (lf 3244301) (lf 3244301)) (lf 1035951066443415576)) (node (node (lf 450611) (lf 125359358771296) (lf 450611) (lf 450611)) (node (lf 1585320401457315920) (lf 1103496271069052996) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 972886383511928902) (lf 3260743) (lf 3260743)) (lf 8412670146501176623132))) (node (node (node (lf 385041) (lf 125351037157416) (lf 385041) (lf 385041)) (node (lf 125357547602052) (lf 8634085149367948017748) (lf 125357547602052) (lf 125357547602052)) (node (lf 17114718439) (lf 108857959956488) (lf 17114718439) (lf 17114718439)) (lf 94560953106443)) (node (node (lf 1843393) (lf 1116987273641639980) (lf 1843393) (lf 1843393)) (node (lf 6510223377) (lf 16845832200) (lf 6510223377) (lf 6510223377)) (node (lf 16712130745) (lf 828759098391920660) (lf 16712130745) (lf 16712130745)) (lf 981884780365135896)) (node (node (lf 128654404575394) (lf 8634085132875273601078) (lf 128654404575394) (lf 128654404575394)) (node (lf 136904298930389) (lf 1130514568150859812) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 972878685588357156) (lf 3326231) (lf 3326231)) (lf 1008892084880736284)) (node (node (lf 11437512784544503578662) (lf 1008911876090298432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772442819) (lf 138002668699728) (lf 15772442819) (lf 15772442819)) (node (lf 3490133) (lf 118753564753982) (lf 3490133) (lf 3490133)) (lf 9371927859933582409756)))) (node (node (node (node (lf 1335429) (lf 1035922479140667432) (lf 1335429) (lf 1335429)) (node (lf 105565801250972) (lf 9372062987713613070400) (lf 105565801250972) (lf 105565801250972)) (node (lf 16040911075) (lf 972858889278226440) (lf 16040911075) (lf 16040911075)) (lf 3424613)) (node (node (lf 5704458261) (lf 1144042956669141032) (lf 5704458261) (lf 5704458261)) (node (lf 44535120453641) (lf 1117015860944044118) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 738667307118805004) (lf 679987) (lf 679987)) (lf 15704342539)) (node (node (lf 2751766563) (lf 9372062976718496792620) (lf 2751766563) (lf 2751766563)) (node (lf 12544200349672429731860) (lf 1103496267310956556) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1941725) (lf 792723697592205334) (lf 1941725) (lf 1941725)) (lf 116553870278680)) (node (node (lf 103915728511117) (lf 14630469704) (lf 103915728511117) (lf 103915728511117)) (node (lf 137453652033738) (lf 1130534359763107882) (lf 137453652033738) (lf 137453652033738)) (node (lf 3522857) (lf 7305793449980110340134) (lf 3522857) (lf 3522857)) (lf 8412535038512355262492))) (node (node (node (lf 13221601413) (lf 14630469672) (lf 13221601413) (lf 13221601413)) (node (lf 1597507) (lf 1053962166686400584) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609034) (lf 101166210138120) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506547)) (node (node (lf 10256777044238889312262) (lf 125355869110316) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 15705137346) (lf 8634112174264247173210) (lf 15705137346) (lf 15705137346)) (node (lf 9224480056518695862450) (lf 828753600296828940) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981870486713761816)) (node (node (lf 56627600613411) (lf 954863182198407222) (lf 56627600613411) (lf 56627600613411)) (node (lf 52232775720983) (lf 16844832790) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 12348801046) (lf 3227907) (lf 3227907)) (lf 119852807929880)) (node (node (lf 4228243495) (lf 15033172054) (lf 4228243495) (lf 4228243495)) (node (lf 15101304989) (lf 16443179102) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 108863999754302) (lf 3522869) (lf 3522869)) (lf 8412580074508629049372))) (node (node (node (lf 221195) (lf 128649974579240) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 1026937269984608340) (lf 1613893) (lf 1613893)) (node (lf 15906726117) (lf 12348801032) (lf 15906726117) (lf 15906726117)) (lf 3506557)) (node (node (lf 10478164980977407000588) (lf 954857684774584364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5436465223) (lf 9372063008604333998182) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 6125057704176870785044) (lf 16712130791) (lf 16712130791)) (lf 94562832187416)) (node (node (lf 1333091880732508196) (lf 1026920777310191670) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 66526426882073) (lf 138002265882650) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303)) (lf 1053967664244621336)) (node (node (lf 12282388627) (lf 139653010145376) (lf 12282388627) (lf 12282388627)) (node (lf 15101272273) (lf 1130534361507938372) (lf 15101272273) (lf 15101272273)) (node (lf 3424585) (lf 972888582535184458) (lf 3424585) (lf 3424585)) (lf 9371900838335818137628))) (node (node (node (lf 5435957261) (lf 139646433148968) (lf 5435957261) (lf 5435957261)) (node (lf 1630279) (lf 8634103163766457532500) (lf 1630279) (lf 1630279)) (node (lf 1958065) (lf 118753564753928) (lf 1958065) (lf 1958065)) (lf 1008900880973791243)) (node (node (lf 2617548835) (lf 8486484153190006341676) (lf 2617548835) (lf 2617548835)) (node (lf 5839167571) (lf 138002265882632) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 882806691967041556) (lf 1040507) (lf 1040507)) (lf 12885426200)) (node (node (lf 26941055131661) (lf 9150611981338590085174) (lf 26941055131661) (lf 26941055131661)) (node (lf 16644776148) (lf 1130496976098770982) (lf 16644776148) (lf 16644776148)) (node (lf 3195163) (lf 7969876235535350530084) (lf 3195163) (lf 3195163)) (lf 6715389547731715719196)) (node (node (lf 101167352135846) (lf 1144019866924679232) (lf 101167352135846) (lf 101167352135846)) (node (lf 1603340847750594596) (lf 1130534362850115672) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3178841) (lf 8781541999571487998020) (lf 3178841) (lf 3178841)) (lf 9371954881531346681884)))) (node (node (node (node (lf 1597603) (lf 12214255656) (lf 1597603) (lf 1597603)) (node (lf 1432213955031851054) (lf 1035944469373550664) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 16040911015) (lf 12348211208) (lf 16040911015) (lf 16040911015)) (lf 3359079)) (node (node (lf 83418980732527781374738436) (lf 7822239236948668891180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 48933166948361) (lf 1117019159478976598) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 882782497342144524) (lf 2007251) (lf 2007251)) (lf 136347495612427)) (node (node (lf 6778331173) (lf 12214517814) (lf 6778331173) (lf 6778331173)) (node (lf 119311307530437) (lf 134702523645972) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 101166210138134) (lf 2089087) (lf 2089087)) (lf 125351037042712)) (node (node (lf 8707709976289488486564) (lf 15704342600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 761947) (lf 1130514568956166192) (lf 761947) (lf 761947)) (node (lf 3309867) (lf 7969930279830390702118) (lf 3309867) (lf 3309867)) (lf 105563585773596))) (node (node (node (lf 882795696851353733) (lf 15704342568) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 5570650179) (lf 1117015860944044104) (lf 5570650179) (lf 5570650179)) (node (lf 9224444023324234498250) (lf 972868784883023880) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424633)) (node (node (lf 48929945346057) (lf 139649520484396) (lf 48929945346057) (lf 48929945346057)) (node (lf 5436432453) (lf 9372063002007264231514) (lf 5436432453) (lf 5436432453)) (node (lf 2023543) (lf 7969786150348663422988) (lf 2023543) (lf 2023543)) (lf 1116978477548142616)) (node (node (lf 88859811084653856798556166) (lf 1116992771199664182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103367511432038939215151126) (lf 138002668584982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 6308741142) (lf 3449251) (lf 3449251)) (lf 136347495612440)) (node (node (lf 35737416605737) (lf 16643981398) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701915) (lf 138001997414462) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309887) (lf 130854232637502) (lf 3309887) (lf 3309887)) (lf 1026906483658915868))) (node (node (node (lf 3020136461) (lf 981901273039798312) (lf 3020136461) (lf 3020136461)) (node (lf 6778593349) (lf 8265123246295321624660) (lf 6778593349) (lf 6778593349)) (node (lf 15906676909) (lf 118753161887752) (lf 15906676909) (lf 15906676909)) (lf 3408255)) (node (node (lf 14832345237) (lf 8486457131592242069548) (lf 14832345237) (lf 14832345237)) (node (lf 6375989323) (lf 16844537864) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 7231862348601457147924) (lf 16577781943) (lf 16577781943)) (lf 1026915279751708696)) (node (node (lf 10994466657705893576714) (lf 1144014369366655030) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 66526426865737) (lf 1130494776941264932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178773) (lf 828759099465662500) (lf 3178773) (lf 3178773)) (lf 1144050653250650136)) (node (node (lf 169328146415636) (lf 139653278580836) (lf 169328146415636) (lf 169328146415636)) (node (lf 7181475939) (lf 1103500669249847366) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 1071971072872398928) (lf 3391821) (lf 3391821)) (lf 1053928081825906716))) (node (node (node (lf 1543675923) (lf 1117012562409111592) (lf 1543675923) (lf 1543675923)) (node (lf 98531217785703672605851654) (lf 9371981933915436531796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906513073) (lf 6051198665889813790732) (lf 15906513073) (lf 15906513073)) (lf 864791188308672523)) (node (node (lf 6644129827) (lf 8412724198492798189612) (lf 6644129827) (lf 6644129827)) (node (lf 14698586323) (lf 16845094920) (lf 14698586323) (lf 14698586323)) (node (lf 2056427) (lf 101165002637332) (lf 2056427) (lf 2056427)) (lf 14630469656)) (node (node (lf 11068262641749675245580) (lf 12885491776) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52233044189259) (lf 137999849865254) (lf 52233044189259) (lf 52233044189259)) (node (lf 3440925) (lf 828759099599880230) (lf 3440925) (lf 3440925)) (lf 8043555121041219354652)) (node (node (lf 135252279746726) (lf 9150539929242110165056) (lf 135252279746726) (lf 135252279746726)) (node (lf 15369789637) (lf 765688905285599240) (lf 15369789637) (lf 15369789637)) (node (lf 3473755) (lf 972885277960503364) (lf 3473755) (lf 3473755)) (lf 9371981903129110954012))))) (node (node (node (node (node (lf 286727) (lf 864785690750451752) (lf 286727) (lf 286727)) (node (lf 136352328261814) (lf 1116998268757917760) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892455) (lf 936825693675814920) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 8781623065464292442182) (lf 3408225) (lf 3408225))) (node (node (lf 14161191059) (lf 1035953265466703912) (lf 14161191059) (lf 14161191059)) (node (lf 15436669122) (lf 1026940568519524438) (lf 15436669122) (lf 15436669122)) (node (lf 974931) (lf 666609714825691148) (lf 974931) (lf 974931)) (lf 704523)) (node (node (lf 11476983971) (lf 8486529189186280128556) (lf 11476983971) (lf 11476983971)) (node (lf 981901281160872082) (lf 1130494775330652172) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 208915397443676) (lf 7969876226739257507860) (lf 208915397443676) (lf 208915397443676)) (lf 16643981336)) (node (node (lf 103915728511147) (lf 125357211287616) (lf 103915728511147) (lf 103915728511147)) (node (lf 104576584825608357357961290) (lf 137999850127398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162407) (lf 882806693175001126) (lf 3162407) (lf 3162407)) (lf 9371720694350722990108))) (node (node (node (lf 2483101701) (lf 1035927976698888232) (lf 2483101701) (lf 2483101701)) (node (lf 21475369022) (lf 123151745466440) (lf 21475369022) (lf 21475369022)) (node (lf 16711999717) (lf 792723697592205320) (lf 16711999717) (lf 16711999717)) (lf 3457387)) (node (node (lf 116558702747794) (lf 8633895976193365557292) (lf 116558702747794) (lf 116558702747794)) (node (lf 12101460473106039078920) (lf 8412724223781565628506) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023603) (lf 76969974906892) (lf 2023603) (lf 2023603)) (lf 85764591550488)) (node (node (lf 125905692565637) (lf 128655075131446) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311307415701) (lf 16844537878) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902398014) (lf 101166881308694) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 981901273039798296)) (node (node (lf 3288719403) (lf 123159530176596) (lf 3288719403) (lf 3288719403)) (node (lf 761941) (lf 16845832254) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 936849889374634032) (lf 3211569) (lf 3211569)) (lf 123155772080156))) (node (node (node (lf 40133852274697) (lf 981890277923356712) (lf 40133852274697) (lf 40133852274697)) (node (lf 15235326147) (lf 1117019159478976584) (lf 15235326147) (lf 15235326147)) (node (lf 7315742821) (lf 972874282441244680) (lf 7315742821) (lf 7315742821)) (lf 3187075)) (node (node (lf 1270030489893355530) (lf 981879282807144492) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 5033730061) (lf 9150621011627589025888) (lf 5033730061) (lf 5033730061)) (node (lf 8523800679) (lf 936849886958714892) (lf 8523800679) (lf 8523800679)) (lf 4832165912)) (node (node (lf 126456052375714) (lf 8412670160794827784246) (lf 126456052375714) (lf 126456052375714)) (node (lf 66526426882133) (lf 138000118136858) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 101166210138138) (lf 3293449) (lf 3293449)) (lf 1053962166686400536)) (node (node (lf 12953460909) (lf 128657491050586) (lf 12953460909) (lf 12953460909)) (node (lf 12986944728738600517712) (lf 138004682096702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 107764488323140) (lf 3547567) (lf 3547567)) (lf 954848888681562140))) (node (node (node (lf 11543879812) (lf 1117009263874179112) (lf 11543879812) (lf 11543879812)) (node (lf 125908377182341) (lf 9371927890719907987540) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584176538181550126) (lf 107758448312328) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 774704900767711243)) (node (node (lf 990895282651824268) (lf 1008900880974135340) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1712209) (lf 134701985955848) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 7969741118750436147220) (lf 206716307161176) (lf 206716307161176)) (lf 100060390408216)) (node (node (lf 11544125602) (lf 9371927874227233570870) (lf 11544125602) (lf 11544125602)) (node (lf 66526963769369) (lf 1103489671851704356) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 101166076117028) (lf 3227927) (lf 3227927)) (lf 954848888546983964)) (node (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 138002266046538) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 972885277557686334) (lf 3391829) (lf 3391829)) (lf 8486484144393913319452)))) (node (node (node (node (lf 548899) (lf 981879282806915112) (lf 548899) (lf 548899)) (node (lf 12953559213) (lf 8634058116775067467840) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219110) (lf 792714901499052040) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539297)) (node (node (lf 5704425491) (lf 1117019159478976552) (lf 5704425491) (lf 5704425491)) (node (lf 48933166964805) (lf 1144034160575987798) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007667) (lf 7674512144379207122956) (lf 1007667) (lf 1007667)) (lf 15301640199)) (node (node (lf 15235113123) (lf 9371981911925203976236) (lf 15235113123) (lf 15235113123)) (node (lf 51133264076821) (lf 137998105034764) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 7969930269934786052116) (lf 2007277) (lf 2007277)) (lf 1008911876090232856)) (node (node (lf 130303739125901) (lf 139650862661696) (lf 130303739125901) (lf 130303739125901)) (node (lf 1126020867820241098) (lf 1130512369530224682) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3408169) (lf 972878685722574886) (lf 3408169) (lf 3408169)) (lf 819740899860201500))) (node (node (node (lf 4630814725) (lf 589864) (lf 4630814725) (lf 4630814725)) (node (lf 12953559217) (lf 136347495612488) (lf 12953559217) (lf 12953559217)) (node (lf 61030211084331) (lf 936838887815544840) (lf 61030211084331) (lf 61030211084331)) (lf 3359091)) (node (node (lf 47832447000599) (lf 11543429164) (lf 47832447000599) (lf 47832447000599)) (node (lf 99740291233317385788735498) (lf 8634103167064992415834) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 6272631652368769122316) (lf 1859795) (lf 1859795)) (lf 85766739034136)) (node (node (lf 125355399856260) (lf 864791189785149494) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002017000365523092) (lf 138000520839190) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114808558) (lf 111063023042582) (lf 17114808558) (lf 17114808558)) (lf 1053958868151468056)) (node (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (node (lf 14832853205) (lf 134704134553680) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 7969885249331675054128) (lf 3424565) (lf 3424565)) (lf 136349911810076))) (node (node (node (lf 79791760533807327459983364) (lf 5771952168) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 14161633475) (lf 1144050653250650184) (lf 14161633475) (lf 14161633475)) (node (lf 7315693613) (lf 111063023042568) (lf 7315693613) (lf 7315693613)) (lf 3416479)) (node (node (lf 15944730714125) (lf 1053936877918814252) (lf 15944730714125) (lf 15944730714125)) (node (lf 12249124504285802479684) (lf 9371981942711529554020) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7986798647) (lf 747678904554274836) (lf 7986798647) (lf 7986798647)) (lf 126450682626072)) (node (node (lf 22542605918217) (lf 9371900852629469298742) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332287348761) (lf 16844832794) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 114361557975066) (lf 3293453) (lf 3293453)) (lf 1117015860944044056)) (node (node (lf 417827) (lf 126458870415456) (lf 417827) (lf 417827)) (node (lf 1585320401323098192) (lf 1130517868833275972) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293511) (lf 108863999950918) (lf 3293511) (lf 3293511)) (lf 8486457122796149047324))) (node (node (node (lf 9961593105863934033926) (lf 126450683002920) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1026937276495052932) (lf 9150593983432754987092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773485287) (lf 936859778536783880) (lf 140203773485287) (lf 140203773485287)) (lf 327691)) (node (node (lf 15101075613) (lf 1144008871808516140) (lf 15101075613) (lf 15101075613)) (node (lf 12396644407632502259728) (lf 16844832776) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16711884985) (lf 7674638249566820237332) (lf 16711884985) (lf 16711884985)) (lf 1026920777309929496)) (node (node (lf 15704875170) (lf 9150593966940080570422) (lf 15704875170) (lf 15704875170)) (node (lf 136354476007636) (lf 1103496268921569316) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408153) (lf 101166076379172) (lf 3408153) (lf 3408153)) (lf 1053928081825529884)) (node (node (lf 11437512784544503578646) (lf 1035933474257174592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772442787) (lf 1103512764549021776) (lf 15772442787) (lf 15772442787)) (node (lf 3539285) (lf 7674737355146901635140) (lf 3539285) (lf 3539285)) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597573) (lf 1053936877918584872) (lf 1597573) (lf 1597573)) (node (lf 69823350956087) (lf 116554004594760) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007335) (lf 90162369576968) (lf 15504007335) (lf 15504007335)) (lf 3457381)) (node (node (lf 1946329093) (lf 1144050653250650152) (lf 1946329093) (lf 1946329093)) (node (lf 48933166964745) (lf 1035953265466703958) (lf 48933166964745) (lf 48933166964745)) (node (lf 13651140118577370775602) (lf 747674506507763724) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 16643981323)) (node (node (lf 6778298403) (lf 105565330604086) (lf 6778298403) (lf 6778298403)) (node (lf 12544182333624451366932) (lf 137998105296908) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941693) (lf 101166075904022) (lf 1941693) (lf 1941693)) (lf 5771952152)) (node (node (lf 103915460010125) (lf 15033172040) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810525) (lf 138000520953904) (lf 1810525) (lf 1810525)) (node (lf 3162411) (lf 7969876236634862157862) (lf 3162411) (lf 3162411)) (lf 8486322014807327686684))) (node (node (node (lf 11074183301) (lf 15033172008) (lf 11074183301) (lf 11074183301)) (node (lf 4765294659) (lf 1117012562409111624) (lf 4765294659) (lf 4765294659)) (node (lf 109412288167125515646877738) (lf 882796790993436680) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619)) (node (node (lf 10256777044238822162438) (lf 126455380754476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15705260235) (lf 9150621008329054142554) (lf 15705260235) (lf 15705260235)) (node (lf 2040053) (lf 7969759128750899150860) (lf 2040053) (lf 2040053)) (lf 1026906483658555416)) (node (node (lf 56628003282983) (lf 100061330079798) (lf 56628003282983) (lf 56628003282983)) (node (lf 48934106488855) (lf 138001863180310) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 130854232637462) (lf 3260675) (lf 3260675)) (lf 123151745466392)) (node (node (lf 7449468967) (lf 15301640278) (lf 7449468967) (lf 7449468967)) (node (lf 14832803997) (lf 16845832286) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 111063023042622) (lf 3359031) (lf 3359031)) (lf 954848888547246108))) (node (node (node (lf 352267) (lf 136347495497768) (lf 352267) (lf 352267)) (node (lf 46734143692867) (lf 1053958868151484500) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906726061) (lf 130854232637448) (lf 15906726061) (lf 15906726061)) (lf 3539325)) (node (node (lf 1279072873654419468) (lf 8043735273822407524396) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6376005711) (lf 9372063010803357253738) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 6272631656766815633428) (lf 16712130743) (lf 16712130743)) (lf 954857684640038936)) (node (node (lf 1333088032240467976) (lf 1035927976699150390) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53332287332425) (lf 138002668584986) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687)) (lf 1144039658134208536)) (node (node (lf 100067571941522) (lf 126459138850916) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709823844560) (lf 1130514570432561222) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457353) (lf 1071967774337515594) (lf 3457353) (lf 3457353)) (lf 981870486714236956))) (node (node (node (lf 3288473609) (lf 1008926169741606952) (lf 3288473609) (lf 3288473609)) (node (lf 56629748359235) (lf 9150611997831264501844) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040730801) (lf 1071975465952673800) (lf 16040730801) (lf 16040730801)) (lf 1026915279751708683)) (node (node (lf 2885984291) (lf 8634058105779951190060) (lf 2885984291) (lf 2885984291)) (node (lf 6107603027) (lf 138002668584968) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 891813891221798932) (lf 1007723) (lf 1007723)) (lf 589848)) (node (node (lf 59926672416811) (lf 9371972910223507357750) (lf 59926672416811) (lf 59926672416811)) (node (lf 16644833497) (lf 1130500274633703462) (lf 16644833497) (lf 16644833497)) (node (lf 3244315) (lf 7674737337554715590692) (lf 3244315) (lf 3244315)) (lf 774704902646890524)) (node (node (lf 1107986675685277862) (lf 954868679890862144) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1603336999258325028) (lf 138004682096734) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 7969903274725300846660) (lf 3359067) (lf 3359067)) (lf 8486529180390187106332)))) (node (node (node (node (lf 106663500726404) (lf 100060390408232) (lf 106663500726404) (lf 106663500726404)) (node (lf 1432213954964668462) (lf 1053958868151468104) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15503777959) (lf 118753161560072) (lf 15503777959) (lf 15503777959)) (lf 3457383)) (node (node (lf 117108525670547) (lf 819749695953223724) (lf 117108525670547) (lf 117108525670547)) (node (lf 48933703852041) (lf 1144040757645852758) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 909804095509020684) (lf 2007219) (lf 2007219)) (lf 139646433148939)) (node (node (lf 6778363941) (lf 119858981978166) (lf 6778363941) (lf 6778363941)) (node (lf 119311307530389) (lf 1103489670777962516) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975227967) (lf 882796790993436694) (lf 69826975227967) (lf 69826975227967)) (lf 126450682888216)) (node (node (lf 8707655931444491223180) (lf 16643981384) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6241869853) (lf 1103500667773452336) (lf 6241869853) (lf 6241869853)) (node (lf 3391789) (lf 7305703380186586021930) (lf 3391789) (lf 3391789)) (lf 10469572636))) (node (node (node (lf 73735) (lf 16643981352) (lf 73735) (lf 73735)) (node (lf 6644392003) (lf 1144037459110920264) (lf 6644392003) (lf 6644392003)) (node (lf 9224444023324234498218) (lf 792726996127137800) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3449251)) (node (node (lf 48929945329673) (lf 8412580083304722071596) (lf 48929945329673) (lf 48929945329673)) (node (lf 6241787979) (lf 8486529217773582450784) (lf 6241787979) (lf 6241787979)) (node (lf 8523817079) (lf 101164465504268) (lf 8523817079) (lf 8523817079)) (lf 1144000075715018776)) (node (node (lf 88859811120685952352403462) (lf 1144014369366540342) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511405016791359471638) (lf 16845094934) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 909834881834975254) (lf 3514795) (lf 3514795)) (lf 139646433148952)) (node (node (lf 91880723694654925561987088) (lf 17046683734) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69825498701911) (lf 138002265882686) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935)) (lf 1035913683047874588))) (node (node (node (lf 80999653353768227677749252) (lf 1008922871206674472) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55531042054213) (lf 8412697198885266473044) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 891820483057057800) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 12684861581) (lf 8634031084182186917932) (lf 12684861581) (lf 12684861581)) (node (lf 7449731147) (lf 134701180551176) (lf 7449731147) (lf 7449731147)) (node (lf 1144050661371723958) (lf 7305649324896429572116) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1035922479140667416)) (node (node (lf 90068884478223274941366282) (lf 8265123229802647207990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972287513) (lf 134702523777060) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195157) (lf 7305703376888051138596) (lf 3195157) (lf 3195157)) (lf 774704900767809564)) (node (node (lf 20669825044) (lf 136354877866086) (lf 20669825044) (lf 20669825044)) (node (lf 7181492323) (lf 138001997611078) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 118759604600920) (lf 3457357) (lf 3457357)) (lf 1116978477548617756))) (node (node (node (lf 1812111379) (lf 1026943867054456872) (lf 1812111379) (lf 1812111379)) (node (lf 98531217821735768226848774) (lf 9150639019429028773972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1712305) (lf 6124985642184786214924) (lf 1712305) (lf 1712305)) (lf 100061329932299)) (node (node (lf 11208532131) (lf 8486511174787770613804) (lf 11208532131) (lf 11208532131)) (node (lf 14295916739) (lf 138004682096648) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 1071957876316946452) (lf 2056411) (lf 2056411)) (lf 15033171992)) (node (node (lf 11068532859376786292772) (lf 116561118134336) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133398212635) (lf 1130512369261789222) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490077) (lf 7305703377987562766374) (lf 3490077) (lf 3490077)) (lf 8264916049926136627228)) (node (node (lf 135252212596902) (lf 9371900858127027437632) (lf 135252212596902) (lf 135252212596902)) (node (lf 15369789605) (lf 792710503452475400) (lf 15369789605) (lf 15369789605)) (node (lf 3490139) (lf 8781623064364780814404) (lf 3490139) (lf 3490139)) (lf 9150638988642703196188))))) (node (node (node (node (node (lf 548875) (lf 94562832187432) (lf 548875) (lf 548875)) (node (lf 16644513974) (lf 8265123235300205346880) (lf 16644513974) (lf 16644513974)) (node (lf 61029808365607) (lf 972854491231649800) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440993) (lf 972891875030270032) (lf 3440993) (lf 3440993))) (node (node (lf 115460667506835) (lf 1053967664244621352) (lf 115460667506835) (lf 115460667506835)) (node (lf 1884359) (lf 1035947767908483158) (lf 1884359) (lf 1884359)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899)) (lf 14630469643)) (node (node (lf 12013854883) (lf 8634103141776224976940) (lf 12013854883) (lf 12013854883)) (node (lf 1744981) (lf 1130496974353940492) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 882786897133862932) (lf 2056429) (lf 2056429)) (lf 17046683672)) (node (node (lf 97318390292621) (lf 126456722931776) (lf 97318390292621) (lf 97318390292621)) (node (lf 104576584825608357357895706) (lf 1130500274902138922) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211559) (lf 891813892429758502) (lf 3211559) (lf 3211559)) (lf 100066027552796))) (node (node (node (lf 4630585349) (lf 1053942375476805672) (lf 4630585349) (lf 4630585349)) (node (lf 21475369008) (lf 125351037157448) (lf 21475369008) (lf 21475369008)) (node (lf 2040039) (lf 101166075904008) (lf 2040039) (lf 2040039)) (lf 3285391)) (node (node (lf 116558232961156) (lf 105564659515436) (lf 116558232961156) (lf 116558232961156)) (node (lf 1663051) (lf 8634085152666482901082) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 909804095509053452) (lf 2056419) (lf 2056419)) (lf 774704900767711256)) (node (node (lf 94569074278532) (lf 136351656640566) (lf 94569074278532) (lf 94569074278532)) (node (lf 9003002018649834406084) (lf 137999715434518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204511772910) (lf 972874282441244694) (lf 140204511772910) (lf 140204511772910)) (lf 1008922871206674456)) (node (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (node (lf 6241820701) (lf 134703329247300) (lf 6241820701) (lf 6241820701)) (node (lf 3309873) (lf 972878686393663536) (lf 3309873) (lf 3309873)) (lf 125354795368476))) (node (node (node (lf 40134926016521) (lf 1026926274868150312) (lf 40134926016521) (lf 40134926016521)) (node (lf 13624729795) (lf 1144040757645852744) (lf 13624729795) (lf 13624729795)) (node (lf 893035) (lf 12348538888) (lf 893035) (lf 893035)) (lf 3219847)) (node (node (lf 10404368996933625331722) (lf 1008900880974020652) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 7315529797) (lf 9150639026026098540640) (lf 7315529797) (lf 7315529797)) (node (lf 8523800663) (lf 972878683977744396) (lf 8523800663) (lf 8523800663)) (lf 116553870016536)) (node (node (lf 15436529831) (lf 8486457137089800208438) (lf 15436529831) (lf 15436529831)) (node (lf 48934106603545) (lf 138000520839194) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 909820588183601178) (lf 3326217) (lf 3326217)) (lf 1144034160575987736)) (node (node (lf 12886352044) (lf 136354072559706) (lf 12886352044) (lf 12886352044)) (node (lf 1585320401457348696) (lf 1103490773510832196) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162439) (lf 909835988728627270) (lf 3162439) (lf 3162439)) (lf 8043735265026314502172))) (node (node (node (lf 11544002701) (lf 1144030862041055272) (lf 11544002701) (lf 11544002701)) (node (lf 125358554259650) (lf 8412724220483030745172) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943847) (lf 936857579513495560) (lf 16040943847) (lf 16040943847)) (lf 10469212171)) (node (node (lf 1581213) (lf 1026915279752052780) (lf 1581213) (lf 1581213)) (node (lf 6510223439) (lf 138000520839176) (lf 6510223439) (lf 6510223439)) (node (lf 25233924184) (lf 6494019607249497178132) (lf 25233924184) (lf 25233924184)) (lf 954863182198259736)) (node (node (lf 128654404575394) (lf 8412724203990356328502) (lf 128654404575394) (lf 128654404575394)) (node (lf 66526426767385) (lf 1130511269615927332) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277079) (lf 891813892295540772) (lf 3277079) (lf 3277079)) (lf 85767678656540)) (node (node (lf 65425170161687) (lf 954868679756546112) (lf 65425170161687) (lf 65425170161687)) (node (lf 15369789603) (lf 1130534361910591562) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 972886377069330494) (lf 3424597) (lf 3424597)) (lf 8634058096983858167836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953559197) (lf 9150593972437638709312) (lf 12953559197) (lf 12953559197)) (node (lf 13208400238163494748198) (lf 101165002031112) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461)) (node (node (lf 1946361877) (lf 1144040757645852712) (lf 1946361877) (lf 1946361877)) (node (lf 40136939708425) (lf 1026943867054456918) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 666609716973174796) (lf 811091) (lf 811091)) (lf 15301640203)) (node (node (lf 8338730055520019054755) (lf 9150638997438796218412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933972254741) (lf 1130511268005314572) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 747687700647411734) (lf 2007261) (lf 2007261)) (lf 1026926274868150296)) (node (node (lf 103915728511141) (lf 14227767368) (lf 103915728511141) (lf 103915728511141)) (node (lf 137453719216338) (lf 1130514568553513002) (lf 137453719216338) (lf 137453719216338)) (node (lf 3424553) (lf 101166210596902) (lf 3424553) (lf 3424553)) (lf 8043600157037493141532))) (node (node (node (lf 10000375941) (lf 14227767336) (lf 10000375941) (lf 10000375941)) (node (lf 12953526449) (lf 139646433149000) (lf 12953526449) (lf 12953526449)) (node (lf 61030076801067) (lf 972867685371379720) (lf 61030076801067) (lf 61030076801067)) (lf 3391859)) (node (node (lf 10256632912558071889926) (lf 119858310889516) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 129207314768067) (lf 9150612001129799385178) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 7453223273088327909388) (lf 1859763) (lf 1859763)) (lf 954848888546885656)) (node (node (lf 125355869642884) (lf 8043645207327418089526) (lf 125355869642884) (lf 125355869642884)) (node (lf 9003002018649834291348) (lf 16443179030) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 114361557975062) (lf 3187075) (lf 3187075)) (lf 1117009263874179096)) (node (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (node (lf 14832853149) (lf 138002669437008) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 7969930285327948841008) (lf 3473717) (lf 3473717)) (lf 139648446742556))) (node (node (node (lf 79791760605864921497911300) (lf 123151745351720) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15235375299) (lf 981901273039814740) (lf 15235375299) (lf 15235375299)) (node (lf 892973) (lf 114361557975048) (lf 892973) (lf 892973)) (lf 3441021)) (node (node (lf 1279072873654468628) (lf 1116987273641525292) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12249124504285802430476) (lf 9150639028225121796196) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7986667575) (lf 101165002047508) (lf 7986667575) (lf 7986667575)) (lf 136347495235608)) (node (node (lf 26940786663433) (lf 981884780365398070) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526426882121) (lf 138001863180314) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 118759604551706) (lf 3162383) (lf 3162383)) (lf 1144037459110920216)) (node (node (lf 417811) (lf 128657893703776) (lf 417811) (lf 417811)) (node (lf 15101305049) (lf 1103500669115629636) (lf 15101305049) (lf 15101305049)) (node (lf 3342663) (lf 1071965575314260038) (lf 3342663) (lf 3342663)) (lf 8634031075386093895708))) (node (node (node (lf 1140957193) (lf 128649974693928) (lf 1140957193) (lf 1140957193)) (node (lf 1026937276495052932) (lf 9371954912317672259668) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139654017663206) (lf 972891874627551240) (lf 139654017663206) (lf 139654017663206)) (lf 125351036780555)) (node (node (lf 15033958556) (lf 8265123224305089069100) (lf 15033958556) (lf 15033958556)) (node (lf 1835217) (lf 138001863180296) (lf 1835217) (lf 1835217)) (node (lf 1121531563521802424) (lf 7969786154746709934100) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1035927976698888216)) (node (node (lf 1417261) (lf 8486529194683838267446) (lf 1417261) (lf 1417261)) (node (lf 15034163412) (lf 137999715909668) (lf 15034163412) (lf 15034163412)) (node (lf 3490073) (lf 1071957877390688292) (lf 3490073) (lf 3490073)) (lf 1116978477548240924)) (node (node (lf 11437512780695877238806) (lf 1053947873035092032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 7969885260326791331908) (lf 3359063) (lf 3359063)) (lf 8634085118581622439964)))) (node (node (node (node (lf 1335443) (lf 1116987273641295912) (lf 1335443) (lf 1335443)) (node (lf 69823350956079) (lf 1008922871206674504) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577847527) (lf 91262015422472) (lf 16577847527) (lf 16577847527)) (lf 3506533)) (node (node (lf 5704491029) (lf 100067101294636) (lf 5704491029) (lf 5704491029)) (node (lf 48933703852101) (lf 1117018059967332438) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023669) (lf 765688905285681164) (lf 2023669) (lf 2023669)) (lf 17046683659)) (node (node (lf 3020234789) (lf 12214403126) (lf 3020234789) (lf 3020234789)) (node (lf 12544200348022960848916) (lf 1130534357749841932) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1810621) (lf 972867685371379734) (lf 1810621) (lf 1810621)) (lf 119852807815192)) (node (node (lf 130303739076749) (lf 15301640264) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510321755) (lf 1103489672657010736) (lf 6510321755) (lf 6510321755)) (node (lf 3195179) (lf 7674737338654227218470) (lf 3195179) (lf 3195179)) (lf 8633895967397272535068))) (node (node (node (lf 13221666949) (lf 15301640232) (lf 13221666949) (lf 13221666949)) (node (lf 5570601027) (lf 1144034160575987784) (lf 5570601027) (lf 5570601027)) (node (lf 131407411962059) (lf 891803990382395400) (lf 131407411962059) (lf 131407411962059)) (lf 3375481)) (node (node (lf 13745439023113) (lf 128654404042796) (lf 13745439023113) (lf 13745439023113)) (node (lf 128657491845314) (lf 9150639022727563657306) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007269) (lf 828759097855049740) (lf 2007269) (lf 2007269)) (lf 1035913683047514136)) (node (node (lf 56628540153895) (lf 1008906378532159542) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232641372183) (lf 138001997414422) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 108856349278230) (lf 3293443) (lf 3293443)) (lf 125351037157400)) (node (node (lf 7449600047) (lf 15435874390) (lf 7449600047) (lf 7449600047)) (node (lf 1008927827197329564) (lf 134706147819630) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244351) (lf 114361557975102) (lf 3244351) (lf 3244351)) (lf 85767678918684))) (node (node (node (lf 614411) (lf 139646433034280) (lf 614411) (lf 614411)) (node (lf 6778560579) (lf 1117009263874195540) (lf 6778560579) (lf 6778560579)) (node (lf 1941733) (lf 107756703432712) (lf 1941733) (lf 1941733)) (lf 3359103)) (node (node (lf 10537312397) (lf 8265096202707324796972) (lf 10537312397) (lf 10537312397)) (node (lf 7449747535) (lf 137998104625160) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 6493992585651732906004) (lf 17114783975) (lf 17114783975)) (lf 94563771711512)) (node (node (lf 1333091880732491784) (lf 1053942375477067830) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 66526963769429) (lf 16845094938) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 7969741127546529169444) (lf 3293455) (lf 3293455)) (lf 1144040757645852696)) (node (node (lf 20669939748) (lf 128658162139236) (lf 20669939748) (lf 20669939748)) (node (lf 1859683) (lf 1103496271203270726) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 972891881070067792) (lf 3490121) (lf 3490121)) (lf 1008892084881113116))) (node (node (node (lf 5435957257) (lf 1026940568519524392) (lf 5435957257) (lf 5435957257)) (node (lf 56630687899719) (lf 9371972926716181774420) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941713) (lf 666609712141336588) (lf 1941713) (lf 1941713)) (lf 12214255623)) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 5704933443) (lf 134704670638088) (lf 5704933443) (lf 5704933443)) (node (lf 1007707) (lf 936849887495585812) (lf 1007707) (lf 1007707)) (lf 14227767320)) (node (node (lf 24741897609229) (lf 9371981917422762115126) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354476007636) (lf 134702523793446) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293467) (lf 7969885242734605287460) (lf 3293467) (lf 3293467)) (lf 7822194192156302082076)) (node (node (lf 135252279746738) (lf 8412670166292385923136) (lf 135252279746738) (lf 135252279746738)) (node (lf 13134568224772871192612) (lf 666609712007053320) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391835) (lf 7969930296323065118788) (lf 3391835) (lf 3391835)) (lf 9150611967044938924060)))) (node (node (node (node (lf 1089541) (lf 100061329932328) (lf 1089541) (lf 1089541)) (node (lf 1581121) (lf 1117009263874179144) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 12348243976) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 117108525670533) (lf 8043600165833586163756) (lf 117108525670533) (lf 117108525670533)) (node (lf 12101460473106039095364) (lf 1117021358502264918) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2056439) (lf 936825693675896844) (lf 2056439) (lf 2056439)) (lf 1117012562409111563)) (node (node (lf 6778298373) (lf 123157516910646) (lf 6778298373) (lf 6778298373)) (node (lf 117112149942421) (lf 972858891627593748) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438225983) (lf 936839987327189014) (lf 69826438225983) (lf 69826438225983)) (lf 128649974579224)) (node (node (lf 8707709976289488486540) (lf 17046683720) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510321749) (lf 138000521216048) (lf 6510321749) (lf 6510321749)) (node (lf 3440941) (lf 7969786166841337839658) (lf 3440941) (lf 3440941)) (lf 116558702215196))) (node (node (node (lf 188423) (lf 17046683688) (lf 188423) (lf 188423)) (node (lf 13356277955) (lf 1053967664244621384) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023324234301610) (lf 101166881308680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473785)) (node (node (lf 1261056275853262868) (lf 8633941012189639344172) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 7315529803) (lf 8634103170363527299168) (lf 7315529803) (lf 7315529803)) (node (lf 8121147495) (lf 882806691430170636) (lf 8121147495) (lf 8121147495)) (lf 94560953106456)) (node (node (lf 127005875298467) (lf 954863182332723254) (lf 127005875298467) (lf 127005875298467)) (node (lf 1777753) (lf 138004682096662) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 936856480001851414) (lf 3178761) (lf 3178761)) (lf 1008926169741606936)) (node (node (lf 11215841098488869093392) (lf 123159932829786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825364451415) (lf 138002668585022) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408193) (lf 909834889216999492) (lf 3408193) (lf 3408193)) (lf 1053928081825792028))) (node (node (node (lf 95118293049477) (lf 1026937269984591912) (lf 95118293049477) (lf 95118293049477)) (node (lf 46734143692805) (lf 8486484175180238897236) (lf 46734143692805) (lf 46734143692805)) (node (lf 69826438324327) (lf 909834881834975240) (lf 69826438324327) (lf 69826438324327)) (lf 196619)) (node (node (lf 14832345229) (lf 9150539918246993887276) (lf 14832345229) (lf 14832345229)) (node (lf 6375989319) (lf 137999715434504) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 7969732111551181389844) (lf 2039929) (lf 2039929)) (lf 1053936877918584856)) (node (node (lf 10994736874783114616842) (lf 8412697182392592056374) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 66526426865689) (lf 101166076616740) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277077) (lf 7453277329477995986980) (lf 3277077) (lf 3277077)) (lf 819740897712603164)) (node (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (node (lf 6913024035) (lf 1130534361642156102) (lf 6913024035) (lf 6913024035)) (node (lf 3490125) (lf 1071975470918910040) (lf 3490125) (lf 3490125)) (lf 1144000075715493916))) (node (node (node (lf 5570207763) (lf 1053965465221333032) (lf 5570207763) (lf 5570207763)) (node (lf 98531217821735768159698950) (lf 9371999948313946046548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857723101360) (lf 6272559594774731063308) (lf 130857723101360) (lf 130857723101360)) (lf 12885426187)) (node (node (lf 11476967587) (lf 8634085127377715462188) (lf 11476967587) (lf 11476967587)) (node (lf 14295916691) (lf 137998104707084) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 7305793440084505690132) (lf 1007725) (lf 1007725)) (lf 15301640216)) (node (node (lf 11068532857727317475340) (lf 12885606464) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909905947) (lf 1130514568285077542) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522845) (lf 7674638259462424887334) (lf 3522845) (lf 3522845)) (lf 8486276978811053899804)) (node (node (lf 136902151184567) (lf 981890277923536960) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906676901) (lf 101164465094664) (lf 15906676901) (lf 15906676901)) (node (lf 3539291) (lf 7969930297422576746566) (lf 3539291) (lf 3539291)) (lf 9371999917527620468764))))))
set_option maxRecDepth 524288 in
private def p24746 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b40da8b9516b72e2c5e2816d1dda006c586847505722efc1608bbc960b087c0e084ab093e07940fe8b0516ae206c5a1c053036600f40a7814d173e2dbc0e38ee51db211cc0b7847d17222c545fa8beb01ee01bc16b8eb702b52c160f289299df213e449483bf1235070627e84ab093e13e427d8b4303fa2dec5c281c1160a0e045bf8e3d16fa0cdc48d821513792c1627e84f91df208544e441c1970a3a545bd8b4300a600f427e84fb160a2dcc0b68169003605bc15c8b7f07022d6c0e28b7500ea06a40e04b5b89fa2602582cb8509fa13e4582898d13020efc4bf4b0596f606bc5c28e9501ce2c145ba822f16f12c165a18053007a01d40e0816f02e605c4582858516b53c2601e814d004a012a00fc01f0042018c5864e5d89f603c407b8e5c9e0f00bc0314f05835e06945ca4f0389f213ec16c82dd17ba2fd4756c41f08dd3a5627e84fb1d592dae15a8bd496d306dc5c94b67807a13f427d8b6b1c7a0ae45b4823304820cdc5b38278829313f427d8bbd1c7a0ae45dd801b04660cdc74a81489cff077c73f4b35807a13f427d8e3d05722cdc00d82330482052459a84051e030a3c13d4eff880a050a77ec4f909f6106c2374efb85c63a0a77cc4fd12393bde31385b89deb3b945c584fd09f611cc5e28431056a2ef2779c06d0a9e19142d181c29de3087c0b781c69d1f3bb457f45bb89fa13ec16d82df167238f459b45b7972a07945964575810201540f280c51dbe15962b285748b13003c0368e8f0a6104f607b821909f213ec2db85bb0c6a18042c48557027a01b420282e308de3a0a772c0ff1dc93bbe07f819e8b9f16f42e74eed89f6061c0b44eeb81fe049a774c22f04153b9e76982269dcb13ec0c1816a9dc300f40378ee09dc7137c1054ee180ba01342a1854a9dbf02040574edd87722b0a76dc05502b53afe0dd822695b7108c0964a3395b613ec4dc8ebf1db6012427e84f909f62d5c52583bf14653b6e27e84f909f61d643a283bf16ad166e11f82808a9b166c300854c9daf01dc76b4ed98322071a76bc47d16a93b560c885849da718ec2e04ed18c723b0235cc6b9011e024c3e746b98e5a025c35c4ecf851e2d3a766c59b001e3b2e30085369d932cf428f8b3e9d8f138c762c5050c72193432545918c56164229ec53d0bd53b0e72583c69d8312f427145f78c9a17da75fc4fb107514ee29d83c68c7718f431d4ebd8aae01b22f2c64d0bc939760b68b8a8caf13ec32b8e2a924b13ec4c44657842a2492292c4c7077a14922aec6590cae39722a0c55d0c8e150275dcb4508622d4a713ce2715b53ab616f82db1d593ae60ae8eb780da3a3c2cb4eb589fa13ec5c78e3d17193ace31a85889d63052c0a78ade8a8718d42a14eaf87a611fa756cb7f1c7a2df274ec03f00da3a7405a4eab83ae3aa673684e28a93191c2a44e879d0e06fa710c4950a0a388431645858062018229cc5870c8e165a297c07102f206fa001c5850b1614bc29c853f0b9a000c0274ea78c6a1722752c4fd09f60ad2751c4fd09f60b741708b9b1c7a2e62002c05502e601c40024ea19c7a2f7274fc2e31721169632385a48b4f169c03645658c6a159274ec5650c6a154a2d3c5550ace02ba0e0c06d0aae07042cac5390b4d000e001827a800b06ac27e84fb037a3a242d18005007e010c2978b2b166e165471e815d08622ce274dc05300aa2d12742c0d71d091586322856096cf2d9c56f828f16d13a6627d8e97820a05b274ac40504fd3a4e32285849d23191c2b945c78c8a171a747c6470aa13a3629c858a8c431934310412f8b1601b429c8556825304a4009812e9d1703dc09c4e89837a3a1e03685a30c8a153a742c02f00c13a0e27e84fb05be0b6c740cbdf1c7a2f9a73fcb711cfb03f40a04e179c2e138273dc0151cf3006c09346498c92141273bc6d7069e1b4a294c46b0a5104260838109096539d61898e738bd6139429ec53d0c81396e1d08e5a9ce30e8c1e34e5d897a3972737c1d91cdb18e42d5c64d0b5539ae31c84e48a77181c29d863b09c139a631d853b0b82088a733c4cb04ee0ce2732c4d5096a07fc2774e6382060072095c0ff006204aa2dac6590b69398622885189cbf0f142f2864d0c09397627985249c5f07642d6c5051c5e16b272dc2e9078918c631884948bcf18f42f34e5989f213442944e578b62030c2b7c53d0add17d632c85f49cab0ce42f185ef8cb217ba729c57b1ca318f42d6433b899e0d34056833a9c9f083c28c4e4d89c20f14725c63b0c7a181a724c3431c8f0bcc1884e45802200641344e43806e09c2720c0ff0312059271fc247056138f612382b89c77028400b812c9c73161432285a29c6f13e471ac20d0a31159e31385669c670fe4718c5050c2638be31e864e8207040408184b287930eec1e44e2d896a13442774e2b89f213ec4f14e2987a21462713caf307022bea712c24105610a0e11f82829c470e6c27b82a9088e0e1428285f51c4319643244e1f820a059270ec4e307e6386e31c86118c9a184270cc4f70736113c0be85a18a0a168431586509c2f18dc70ac6590cad384e260835309c938461b084e69c1f130c27242ff85fa0bfc00e4e0d890e075a705c105029138261cb84f707720be41c24a0186920ba470449e993d227ae1a5834f13d527a64f483611401283e5028a0f069227c2704c277053d) (q (ReplayFast.packedGroup 6 0x3342bb8b2302ea2c62078c0051d323a6c0f1823b055600f4036842d01e216da0a4c0051d323a6c0ad815f01ea2dc45b7843116cd03c600280fb1d3210bc285850700b2068407880eb038d03c6285800501f608ec74c8e9b03c60aac217850700b206842dd80f10b46052414a829317d22f34192836e8293001474c8e9b03c600f411d82ab00da155431385b90aa618d42e480fb01de086410f8405043609f41df81488b7713e45c98b2b02ea2e42217c4ab093e03f473e814303ee08bc213820a885b078c11d800509fa13ec1be82b9046609045a741e1885a10bc0f045b78b6e13f427d82b500c62c441c08b148b6f001474c823b0556078c07d8e9b006e00bc58380f1161d168e23e80fa8433051c0e381df043e0862078c03d00da155431385b90aa618d42e485510c8e165c147823504f610140a1814701e2077c0ad8ef1043115de59e8b21162a020406680c48aaf13f427c89c9137a0e0419b8b3886fb001474c8a331d762d62156c43105590aae0d78b688467154c31a85c90466006c01e828f1dfe09ea0f1c23b05c20b7c5fa41c1856a2f820a4c03d04f608e40e040fb82922e54002814909fa13ec07d8ea3174208845cc82d9056a2e6a07dc0051d3205245c381af168e3a6c01e84fd09e213e427d806d0aa2191c2cb81e3173238f45cd8221174210c44f189c502c2057c28e837d070603e607d80f9089e3882110c4f909f63ab20f4c1af0016003406482ab02c1078e0a480051dfa078c5d041e7803605020f1c4f9165a2e7c0bac3370a3e26f20a4c0051dfa001474c8e9b007a08840a48175000a3a6411081e903ce0b740f141e7800a3a64110817503d23a6c01e806d0a9e155432286270b4616e42ab851f172208640ef8e7d03ce2dba2abc0051d323a6c110803d00da155431385b902ea086a0f4c0051d323a6c01e8b9317ea3a0c036854f0aaa191431385a30b72086473f81e782a205c40de4175800a3a641108e9b007a13f427d817516b22cfc5fa80811d0601b42a885530c8e18d42b985c901920e045f38e3d05722f7c1198241066e09e41478bd282eb00f40028e99044207a474d84fd09f605d42ab842d086210bc0f1806d0aa618d42e4857703ce2d5c5a98e3d05722c945a8823304820cdc76782788aef078c28f845f038300f427e84fb17ca38f415c8bdd046609040e041e389fa13ec17181e283cf13e427e89c9000a3a6474d803d09e201b42a885530aaa191c31a86270ae617242dc821d03be079c04080c5073a078417c89bc83cf001459a8b3883c3079c0f08e208aaf3a6c27c8b451d3e01b45958b910aa2147c32385730a6e3ad419b89bc8a6f020429b41759d3613f427c84fb1466195c0ef81751d3e2cac5c880811d3a147c19b8ab907023ad20bac4fd09f638ac28e851f02ea155c2cb86470aa201b40f1c2e103c515a671e8be48aaf13ec0af81bb107505d627e84fb138a13c416e837d070601b42a886470b2e05840af80fb01f205d20f4ce991d3605265a68bc303d22ccc03680810aa2191c2b981490a6f0e04064417582ea38820a4c1e900da154c31a85c909fa13ec5de81491c7a077c5dd83371d390b6e2a7806c847b3a945de423b9dfa0012110cf0503522e2a0f4c4fd09f60b6c16f8bbd1c7a2eea0f1cea117c907067808bd0827b0e045cd401f88622712002c005007a13ec5928b29167a014c00f85bb027a2cac0b6801b01fe2c9c0a681c1167e06d40f1812f00ea01bc7478b2c83c710142048289166d07060028b25167a13ec09e8b2b02da2ca407f8b27029a16ec00f8053007a13e42378405038604bc0d98b32825f04bc09d413d800a2cf42dd8b29003e2c94029803d09f213ec0d6813d167e11bc20281c10276162c300855700da070e03a8077165a11d459d41c1829e11cc596413d800a2cf459284fd09f213ec7528b39070210c455c851f1665007e27d80f101ee05b459540058382007c00281e50956127c0fe881b03ca06cc01e814f029a070c5ab8b4b168e2d041178ee51dae19ec09e8b448387053c0f2892916862ed41178b9e800b07045e18b4d00a600140a7814d174a2e5411781e2800b2d340e08e5d0956127c0fe8bc3003e00f42b48ba5000a07a45e284730b6e01d40e141e9969a014c72e803d09fa13ec0da82e303d216dc110813b0b1618042ab85cd00da08ec0378bbd161a0e047768a0d08622e2a110c4fd09f610245dd8e3d177a0e0442241e9836a00f403a8ef2800b2d340298e5d007a13ec073822f0b6e01d40d381c3178a0b8c744816f02d22e2c0028171161a16145b141c3834e13e427d846f080a04ec71c81c2803f2c145a68053160a087c0e08bc3003e053c0a681e3807a39745ca8b63038e3b9476c84731dea05bc5c58b0d178a06b403782e31d71007e5828bc3038213f4255849f09f607f42b4801f034e06b40da8b5b0b6d007e2b481e903c63974040803d044204ec2c586010b9a08ec5de82db0702007a11dc4fd09f638f415c8bbb04660cdc16f827e844313e427d840508de2f1420482871775007e029803d09e2155c29b857700da031c03a80cb003e088400785bf047608f4317c64d0c5e12522b4ce5d0102014c01e84fd09f213ec5b981390b1618042ab85691dbe02d405d833717822eec71e8bbd05b60e04036896500ee0ef45df83d312b92dce27e84fb034e) (ReplayFast.packedGroup 6 0xfc059452189e614821c4c4f70711148e279852286ff13e41bf45df8c7a18c22eec63d0be1174e31e85d28b1f18f42c745db8c7a184a2b9c64d0ae5171632685da8b3b19342ce45798c9a15e2299c6350a650b6e32282da8b8717142e145b38b8a16ca2c9c5c50b2515fe2e2857e8bb3182c30445d78c1617f22eac60b0bd5173630585de8b93182c2eb457d8c1615f22dec62b0c4916ee315861c8b7318ac2ee45b78c5617522d2c62b0c2914d632c85348b47196430f45978cb2186a2c5c5bd0c51160e2de85e08b0318042c145318c8e14c22bbc6470b01141632a85048aeb194c28245738c9614122b8c6510a0915a63278504892b18cc24a45358c5a1252007c535001d14ce299800e8a6314c4007414980820522057c03f015d149627985248abf195c492452989f214a221ec4fb087914b627c852c8a4f13e4293452b89f214aa194c4b906510e3e27e838e888313ec220439189fa0e421c6c4fd0719100e25b8402865f12e4197432b89720caa193c4b9064d0cb625c832c887f13ec21f443b89f610ea277c4b509dd0e4e27e83928ab3091c1404005800a2bea2abc00515f115560028af48aa700145794551800a2bc22a7c00515dd14de0028ae08a3b001456f450b800a2b62255c00515ad11d6106819a885f16942cb442d87a603ba1c1c0d71e0d0dfe234852c86fb36240f28d2c85570ef447142338c8a15c210dc00f1d96162a0f3c00515d505d608d8e1c81e3086c0f382ab02ea3a64002850b09fa141c57380f104660ab44198981037622bc0cd82b981fa0782156c0051c4d08ce0ba81e100263a64119850b0a0e078407e819b01ce0182119c00515ce2bcc28584fd0a0e13ec0cf8ad702e608cc45b42ab88e603c20f3c1751d32079a11ec171100503c611e80051c4e03c457d423d800a2bf211dc00515cd01b62aa806c84670aa44574221808215d210dc00515d9086617c8e2283d31e1c10a879a82eb12ac24f81fd000a13f45708ad915da389c0ba41e7800a2b8a0f1c6270abd078620d81428383171c29f417583ca24720b0cab9154e0ef454440f189fa13e4078415b877a27220a4c1ad1d1504be01e806d0a9e191429f804f000204ba07dc03904d503c628f89c8819313f427d82b880d7014c04081e51d39007e0b6801b056d002627d816d003613f415c4005801201d403b8005168e2d54752847506f90016004807700ea001427e84fb00d63a9406480fb029203c45f2801f17e903c60a480c91d4a13f427c84fb138a27240ad851f01e1056e27c80c909fa2724002800900ea01dc03580fb167e2fbc4d88333077a2fcc1e989be829300140358e99171a04f620e828681f708845cc847517b10326004807700d63a9403a800509f2056c0b080c902ea03ec5f2851f027a2f8c19989bc827b002403b8ea501f603e45f040fb80d60014004807500ee03240ba8e990292058427d8381086203ec5f880bb0e0503ee004807717d603e61e982ee8193088407d8bd880d7001474c84fd09f603e4035813d038227144d881e108623a9406441e197ea0cdc59f41c189fa13ec5e18b33178a0cdc75280f1151104f627e84f917162cac5c88b93066e147c546406b81f2002403a81c11d4a03241c0806b173d03265f38be50a3e155a035c0051d320024037813d02c2020407c806b1d3608e41c08bf5162a10c40648b6f03873b540738ed883832f0c1c0823c82c33a94119413d97220e047528b8e81f3002403b807509fa070c07c816108ea04f45cf416189fa2fac09ec337136103e6004807501f203ee23a8b9f1d4a04f207cc00909f601dc27e8beb07020702064c03d004a03d476681608013001427e84fb001203245a88e3d04420df2064c00901f6001474c8e9b007a03e410c81e300da154432385730b2e17640f3822109f613f40f38e3d03d2086c06481e08437032459f41e99d6a2cac29b8b9083cf2cdc064c081019107865998b3903d20ab20afc55900d903e600480fb000a3a6474d803d09fa13ec0ad82190292078c03685510aaa191c31385730b2e16e410d81e71c7a05d411980f90102031207cc4f1073a03e45f2837f0a3e38ac0f0821c81f30e7427884f909f610c41c189e302be058428e80f884672cf41c08b3882eb2fd41c0817483cf13f427d8bdf17ba0e0428f8bd5043a0ae40ef81e68437001400484fd09f608845ee838116d5086610c81af03622eec1108bc484333a645c58b8d04420aaa0f1c4fd09f6078c77d8bdd1e0615a20f1c22108ea2f7416a8bd882eb13f427d8e8082b713f427d8bbb178638f41c08bbc82933ad41c08b908013001474c8e9b007a08ec0f1800916b22d1421681b100d903c62188bbc8013002411d80051d3213f427d8bc317162f140788b33066e2ef42188381151103c60028e991d36078c01e800904762f145c581b100da13f427d82b9046609045dc400983c608ec07d80051d323a6c01e82ab00da154432385730b2e10b40a480f1018a16ec004807d0102056c58c816f085e3a14593817715fd052674d84fd09f2272406480811d9103c606580051d323a6c0f1803d04760aac036842d0aaa189c2dc85530c6a17242a886470b2e15cc07d85bb01e2086410d817500ce05bc0ad814901ea2c9a0bac4f90aee2c5c0ba8afe84373a641558ed51cfa15dc58b81df0a3e087210cc4f900b2))) (q (ReplayFast.packedGroup 6 0x3b5e08e817e8a7b14f47094b6381262d8a76ac36b09dd3b4e08c844d16413b3e00b801102593b360f88144800703f40a240018002000a765c03501513b261a282f306793aee1d8832895a7132c26084c715a504e607981b30271385e25e8e169d2b10641444be997d2053c74a4271876609c275cc4a10932129c2568eb78212050a75ac347069a0d4c5364ead88960fc25ddc4bf07b22eec2714ea5851631c2751c39905ea0c4270bce170a41187630e83cc9d43049c2014e9f860a12ca74ec4a3096207f274dc1e70a313a6619b80b09d2b05346ae4e8f87660dda745c63f09cd3a1607981389d0716cc0ee4e81981e33d41498cf69cff39fc625829b1b7939fe14a828d189139f626084e49a13304c684828f1a0939be73784e29cbb0a4c6eb4e41853a372271ecbd705322f1a71dc44d023a077471ccb6b07f115762ae8ec09c5705e47434c6d9d522d9a602cc6d058a3012713c14d1ad1388e24381d89c43138429a86369b6b16bc2c881549b570f6c22283f29b5304440ee4d7f87b20fc26bec4010c9d356e6ad814d02a2366c23e8d809ab7355c6bc814f08fa358a6aac5ab03b934fe1478dc08673124c243833895ff12dc57f4d33897a1482696c6391a1f16ac0eb4cf3823a11341fc4c9f988a312a13dc5e50c0a00361cf83c680030034000827a99370bcc7334c4585260a646de4bf588b638da5f9c2931b992fc622d851897df024c18c4beb866a343a5f4cd5502a235f25f3c1511afd2f960a5814d18892f8e5b581d697c3053c05e8cd697bf306405c8c0c9647314c69980b719f5180e591860297bb16ac0ec4bd9875e14625eac14f029a356a326c093163104ee288864c8007000c09d4235846a0a3413c4bd381e606d409d4bd1814e02845e6c3b5064d2f1600a801b05fe0caa5e1c4d90a4d2f0612784b2977f099401a8402977b25942734437886e093c15945fb8b7a17ea5ddc6390c220fc25dcc4d70a4d2ed622782cc9733112c5cc4ba184ba2c1418a848f09260fdc5b581d8960b17a42f685a50b662c125cfc3db07e12d6e242848716b52e6e26c852a9733096c1f84b9585f60e3a5c9ce410c552e46227805b059f15c42dc82ce971f0e5c1dd8384971b08541124b8b806601a25c3cc331b0a0a3c6c34b85857636125bfc4cd07ba3882294c4d70a512df65be8c9f0576326a5bec2c1058a34fa5bdc25916a12dd60ea84b296e718741e34929898224a224ac4950baa0c425b8c1d90b66190c2724b6f87e62dae2d285ae96d3072c04781d896cf072c0ec4b6385e60d1c1894b5b86262d660ec8b578b6617b2209c4130965193632681a096ab15c42d283f096a32bd41884b4f88d211fa5a6ccf91a9e03346634b4b820a050a086c85f04b6212a085c10b021a12ca5a3c0fd02852d0e032821100c52d0611781c6967f33dc14c8cf2967b060c59dc0ff02c915762ae86369673386c2714b3787b60fda59ac2c10576321a599cec51c1d2cb610084ee965700d405340c58102031230ec5d90ae900ae015861c8a830a6c187854100992ca603d808118f115062a0809a964f1164032442f8072100409641bd89b612ca0d2c1a5037a10bc76d4b259ca21702591ce150a412c861ec83f296330bcc1a08312962f0ec428c40ab87620c9a052c0ab0022029258ac5f70c0a0f1a588c2fb064d2c3e1b58aee961b091c1444b0789fa1462582c1db09220fda57fc4570a312bf625a82718422116428c426784ce00541384afb806609041344af9839616cc0eb4af58baa15d2579c3bb15e30e5c1e34aef875a0bec1944659888a1962576c5e50c220fc4247831087170efc1c54aeb85f60cb2573c11103ad2b8e1de834b078d2b860e5821503d92b7e2b885bd08692b6631d84e295af124c0ec4a3387c610ea507c5e5077a18141e2438787760e1a506c4bd09c927a61f383e5003903461d180d093030bec1c6438987320e224b2ced30449034e04b80d292530d1432b49258a0a1204272479b838a11fa33dc4690a4d196602b80550ca9195e76284e481a3014c02880d08cab0f6c21a438985ea0e22329c011024d194601980628c9f00d4096427b84f60704027464d896e04b2325c3e90875191e3238dad053636a2323c28f052a36aa322c03300c918f61da85188497092c12484b286fb0df46da4635845a1462319c0170141160e11485188a8f0a7402682ed8a8e160c176462b88a218aa318c3970ad111ee23d85188c5b08d413c462b87c611022a6c02100de1532007c567001d18a606e80df0c4f11dc28c4195832e065428c4625803609aa30fc4b50a3102d619b80b48c3b0c3c04d45658162159406341e383c6003a0cec5350b5106660ce851503310186018819501ba018230dce3107ed09b611f826c8a9b01742a6815c8c2b1414309c5c30449182e06e80df0a31090e12282430965182601880628c0315d42ec83c48b9b17342ba41fb806201920f9c1f3094a07ea001c043000501ae0d9806a8bfb014477045f1806a38ea2f5c9e9141d178601a8126809f00f4027404b807a012a026c03d009910d627a8434886713d4219438b89ee0e2a1c3c4f7070d0e1627b8384818b014c0624139808204e20aec05502b9031e02980c684f7010c13d405d80a2017213cc04304f109fe021827e84fb010c13e413b808204ea05ac03f016902c601f80b08167) (q (ReplayFast.packedGroup 6 0x14cc2cc8edaa0133f845c8500786be3dea242c3a5090916e617a82a906aa09641748311059a16e42f4500589ea2cca801c4c31d8d40062278447114939ce1ad82591ce63a8a46ec44f088e23727ffc06501c93ff6009801b04d112161d0839b14b50f8632b848516a106f625b83e103793f3627a8fcc924b24942d98feb03ad3f862238fe091ff111c22788fe9deb124c2438ef49ff7130c25f89468e6329bc1b287309ff325b41aa893a83d7072c26181ea844706ec1114f6795520bd45364ec992860d6c49b4eb59ece3b247f8872f1d6a295a7b3cffb1ece3fe27fdca5114da0d3c50b4ff994760d0c5494ff7897a130c25f89769d43006c00a83e51d413fd61ba83269fe71b841a688ea9fe30d941a583610e293fb67f68fef86a60d9c5124fed8e320d3c39a492d898613044964ab789ee13d455b496189ee13d44b049258c8624927f5c48d090e195a5dac241056517362e68bb49fd3111c22789109fcf0ba45da4fe586960d845174fe3888e113c4874fe1889e23d278fc2f109263c7a7efc3bd13fd3f760e481d69fb7115c30f4fd9822e075a7ebc2f1064d3f561df8d329f073b0478986371c2a0dee1bd8f829fa70ef41a58e169e3f3c7c1964fd182223aaa7e7c103024d167e787859e9f9b13cc27b8ab89f97045c7aa4f8189ee3e0213dc34104f53f261de8e708bf317742fc4fc79d823f1670e86390922343a5f1c48717c5175e2eb844b0ae937e66fc8e01051e31c27e1c089067e3f0678284e69f7f13cc25e844b0742195a590cb6b16412be62268af89f7b04744794f2787763c9a292c2150a493eee08e811b101d3ee61dd8f8295f3047457c4fb7823a046c40b4fb5877e0eec54947f19f6a2aa41ce87f09f6b0e5c1d187e89f6701240614fb1811238ba555c3a107362aaa7d7c3a10736281a546c4bd15193eb608e880c951b13045464fab897e130454e4e1b9c3613827d4c3ad05f60c9c5778fa784823e9601b826a95b32b647a74f5b88ae3d6a7d1c3dd1ee13e86463834f11c921f608b887c9f3f0ea41d087f09f370e847cd4f9d81122bba3b5c3a90ed53e6e1d487ec9f330e845614f97875a0bec7cac039006a0cb27a4c4571e913dde08e8f768f3711643cd4e699cd2138a59cc44516722e7a7c9c2f914ad3e461d08f129f1f16947694f8d889a15ca7c5c2f51f130bcc5454805823a046c4024f87823a38ca7c2c093062538362d98e0c8b83176c2e04f8388be13142904f8185ea2d42710c1cb1c412bb61308aec951f0efc5474f7f888a2e427bec399073e2aaa7bdc09316b53de622585729eef045c42f4b5996b20c627bac11b10313dce1de85209ee309dc1a784e50c7e16ec2054f6f823a0f6425f8e1c899b072c26685349dfb0f7422f8efc9edb2dac0ee4f6b86b60d5c3dc4f698b863afa7b3c34506b628927b2c0930d593d8e08e8d2d9a5a383a7b0cb5916c53d7e0e58f5d9eba16bc0eb4f5d87b616941f94f5b9e920aca7acc2e508ba11fa7abc11d1eab072c0eb4bc1849a2f027a9c11d09e63d4674185048b7b15c42de8f4e9da313d42238ed09e93006c00a8f489e9f0f7422f84329e9b0f6c27a8b5495f32be428249078896113c4834f4b8b4205fa7a4c24f04823a827a3c26908053d1604b8b5a8f930e941d483a10f913d0e1d487b095cf072c5734f4196d6076a79fc6170c3216cc2ea8f3f03b53ab61308eac9e2f0d5c5adcb5b1e2d3cfe24983169e7b111c5a94f3b897e138a79cc09716b63cb279bc11b16413cd627984bd08963b1a799c09718d93c6e2d885b30baa1414245831695af2b5c18b427b877a09ec3374ac19e362b02798c4470cad3cbe225865696e70ef45b94d2d839634b2796cf0509c93cae17f83270652090404e801c9e533ca451c83670e913ca61b083650e353c9e1de8a849e4b083430f4f23842a3bc259bc4c1166d3c8600c8015014d3c7e04481d89e3b024c0ec4ee79dce139232ac4450ca93c6e1a08a969e33082c5ae4ee58baa185a32ecee50cb928ae1a2835b14553c5e27286390b5617946564f159a5a139a789c4f31da12b6625e8ad90c45388e2b985690c72394471184e295230efc5484af595ea0c5a788cb3f181d3c3e72881dc9e1b16a40eb4f0b87760ef45274eb986b23ae2782cd550c712e3e17a8b8e9e073b6418b4f01802a04b277fce4b09cd3bf613b840a9df70ef41e34ef984ba392277ace7306213bce2d981d89de325947074eed824a100a67eccf119fa147c67d4ee58c763b02768c5731da13b8604b8edf86323b665ab81dc9d9b13442954ec986aa0d5c1a08a2c9d730d541a087149a8703fc0964caf939a117c4e94adf89ea111456f4cad95ae0c4a56fc3db15bd2e4627984bd0cad2d4e76284e6968b130432b4b378696195a286c3a9172104ee286813a843b06bc10e4b1989823b22326c39f0c9928ce1d88b9487170be41c54387872e0e1a2fec0210bf90f261cb83c8820f041c7664675888a2cda337c39f16310026029805716a601540048b448cd7114c5194415882a3ae20b3c4510cde059c028805708b2115c3358129195d19ae22b84590cd5059e0b3866f00a2015422c8457025219ac656416782ce006c159416788b2059a000c409000119be337845908ae0194018866b00a6015c6a1466f88b2019400a82b28cd719ac08d81170ce919ae337811d0cd5) (ReplayFast.packedGroup 6 0x22b24fdc36d13f513262648ae0958f115c5638afb01be12dc15b80dd20e529be3988a6f1f9a3fa45a989e495f7091c4f3845707c607ec2014ad587c6115c22080ff21012b1e12389e708ae3a824fac2af0cd50b3e4fa84491e25091e22b84b70422091c16788c50a4313ec27e82b701e10b3e16783e7048e017c2908247059e0f8c15b83e7095e12b402f821108ae12dc83980e3010e0072167ceb508ae279c201818b20aa048c123805f084614841674ac59b72377428f8dde95030c0c525452194960c0c00e42cf8222121402c82cf1ece121402c82cf195e296c5408f14859f12141678ac70a41292e1d7838e84a33e4c7c48a62848f084422b84b720f63ad422b83e513ce100c0c590550222108c02c8251048e092482b8273090a292c5624251896e115c4f3842307ca100c088818b20aa037c1088b07090a0944525ca4b090a2b1c6578a5b15032bec77a4a4b9ece14862428a4b15762a0456585b915a90946242805904a20bc42904251856a09427b3d08b20292bee12c9068958f121c7e6906f0cad14861678f1503ae16a42d88e150baa409c290906d0622296a562c485059e2b1478a906c958b3f3457d8f15158e2b145368f67098a407a57dcf1503ae2bec2d785b705d20a7a167d05320d63c54167509788ae12dc8395095926624dc1ab893aa1271024446509190aa0ba444049e78846279a57dca1f14922bec51a508f83a612ca82ed05d131542362238a7ea11727441de89baa05f113c0c05017822e40ba415c82b1035349e80b8c2717aa354a509ca13112a349c55d50899fe23fb2843c2fb20ad220e441887310ae28044475085822e054a814c361131d29be8148a6ea107369c6b581711b4142060b284409183231c1ab88c0a0ff18fc2db88a9116a22c450088ac83a707440e9507d916a117c45b49e793ce191283ac901077623da831c65d117123e648188f9077223b280bd01720c5415682a843c95f7111c7c041d383a60072415c2151055292e5108a3d149629341cf84471249148629084c513b90b3e56a8a4d1db60b3a4f3c21108ae12dc4f3907515f609041da8b07056d41ee462820b03cd41e61d0907785d20f3283ac21108ae12dc06f907381e21462785c16d0335296e7858a5aa0e336346b5905b829a3142657cec11c2e19042ec8caf0742416c1e2506f888e278a657ccaf139d416e27984bd0cae0ba4223899aa04f278422f89dc859f111c17482ce9d1f0ba44cf45b9888e16e24f3c9e71d1e19aa80bc151029630ca747cafb1c4a0bec1da838e93cf11bc1088457096e13ec5ec8cc88e23279c3884cc9885213ec22a84b7042218f46644df5876a0bfc00e809d0651332682a8439042212dc22a84fb08e211cc28c83b31d1e037c0d1840113f63ad422e8cc920da385c8348df520b51cc681390170e6141ae78a906a93f727ec4e94e8f89f612dc22a82111d1e1462836c9ad04b22672835ca4d04b22a02834c993077e2642833c21512353fe67fc894aa04f293454083551595405e1ad83571479296e52883bf14b51cd6813873f077e1cd23a3ceb9202d1cf63a383b90e7941961de83bb10d1418e6bd8bd5187d41860ea8242a0bf00dc053505d842a249a80ac9ad138e274480a899ca0b726841df89a2a0b3020c04284b284f7024c13d5057875e0e324fdc99f13f626ba82ac455042212dc27d84730a32037c0cf50539e2a2b2a828c4dd096527ee17489faa09f220409b8ac4a09b13044394fab89c63b047d54a9d897e2a724fdc25906aa37da471c455042213ec462c3b30a31197632e8d328db3238c46283510db11c4638889fa93cf279c1a289e706be1c22824d049068a0d7c39950498e4a0d4c5275047a092411c1ae834714591c4650283470e21412e1ad83670e4528ae51588c306ce1b5a515c34f06a61b4a469c8d306b60d1446148d391a60d3c46049f5945628741a78a5493cf279c1a789f48eb71d6c1ae8a4ca093295c3978351143d411e39083430e75411646f88eb068e1b82821c39b0ad141061ed8b989f8f04747e34a9b898a2a6a81fc20b03e540f61ed8432a07702b4698503989e613d453f503787360e945314f9385ea3e4a7d8c1cb1f622cca81ac089065140ce0568b309f630cfc7d88328a0630d2c4a74f5d823a11147ae4be397c60fca472c3bf11c93f5e1298fd69d173a2c1f9502f8092309a816c34b06ca1cca7bec59d0b7d24a61d289289d1716947454e2189863882537cf7d14dd40ae1cd88749e3b072c78e4f75823a3dd27d6c11b1f59177e0e584cf0bbd40a61cf839714c938662e486169a4f045c0dd8e1882fb06ec0be4b15872e0d3458a8e088c0702dc69343c78c060f1a155c3bb0555409e1dd83bd0e653f7e1dd8fde8b3f04742cf817e9ebf046c7af4aad89ee13d4556502583ba408e2d5856c8bf717ec21950218db602b44734907888e241a6fac259199337dc6fa82c11991407e1ee8494a02f405c50a834d0e25407680c8a25068e1c6280dc5bf1d7d17e62fc8e089f073da42824ad99f062b6280cc34306ba1cd280bc34906c61c8a507c355141e392280ac25905d20d5472fce5f1d45404e2498fd89ac3045c0dd8d609fff3ffc808c03301c9403e17c83b9067539e601c8e7904d1403600b801b06093d860498f60a01715cc32d85209db713cc27a8ad48b330964724453381ea)))) (q (q (ReplayFast.packedGroup 6 0xd5c29d4b7f874e0c6259ecc330812312a20fc41f0285086e079821b0271173622885cc9623111481e4b0789f22bfa00fc439003d2bee2228b9e95b313cc53742cd89e60b32564c3ad16212ae627a8b7e8b4f00fc2d34aab829a2f82013c299004e0132051c0371c8a028a550c373176116661d28598953b00dc134496592ca138a525c08f16e1283e67c8c51016e34c24f7c43d1c3e10824f6c39f141d278e5508ac907722ae24e7c9ed08be27ba300c4af094207da2a6c4bd149510c617a831683f72bec7fc40e187422cda064c0c90422039c22b84b7041603840f388c481c3032407082110a9a273c0918431024a0ed40fd454d8192084421883b504c641b2218c42301ce082c064821108ae12dc74d80e704160324108816f01c2115c06583af07661534091860113c6060c5a382b506ee11cc75a84308c030ebc1d9854d08ae0f8c82a8cc9167a40a22a6c21108ae273c7128600886336846e98d8d198e31446ef81ad01ee10c42a64a6d9b06053462346018c0223b4509c3e71ab1278e0b6819e939f115c0d0840307ce0f8c0b6490395a62a72476c16d03411806664866a8b8b0ef430040c9884603220bec99f06ce1c1a064c0e9019205f44f28fe513a505f6064833f1d9205f42e28b111d6917160be80c9067e171457780d90192094c764909712060a9c65d8ff31201171675a80c882fb03240be85c508ae0f8c6a7840282fb039c06488ed02fa240e84480c891db353c83e8e250cd6117423890891bf91716844817c848f0124150417d9172271c1cd8246819303a4211817d019227947f482cd16a60e844e942cd89ea278a064c0c908ae0f8c1668a6d08050b360be80c904a6273c4f288ed13a62b6427386390b8a113c1d08e8f059923b64898903121a2344273863f0b6e23b24e7c0e702fa094c7f58aab02b229bc4e78a131225273e273863b1ab6273a537c4f71391273e31f85b71206243446888ed940223b20bec42302f9220e1d0839b137d1736233843c82fb05f427980e70b9a22e47f1898b13a220f41d08f82848f13cc4f089c70552091a2e6c5cd02fa03247648b07110517360be84f30192094c4e788b914de27442e68ad9854e421a537c4f313c227444e382a90b99273e064817d14de421c441c8831b3e23fc4e789bf15b22732537cbb502fb0f8c0648ec908ae32c40be80e7131635843358ad508e611c44e88a6f117137f64c589d114de41d48314d6184a60a9c45c8cbb93a213cc2e6c99d05d2113c1d085cc94df267441e82e91ac105f60be845707c6100c0648a6d9d9229ba0becec9019229b465d8dfd02fa18aa6fecec901922e54712417d82b205f46cf8117106937ee28f8d6482fb283431c859d1b3e20d4227817c9b3f113c7c84cbb84a6039c76480c914da283431c863b09e632ec15390871f5e356e2278568997717144c1897b07423f9a536c3e308ae29b4658c40314df2c1c6a74a6d84a641fc506424793c2112432485a31e9e2772064ccbb019232c476d8fe314da29bc82b82f1048e26b2536c3a5074229b26acc4571fe932ee6588f5a996b37ec6f24cb19fc2039c0708457196239e4814847106da082c8394cb19fc2108c1f180c901ce115c80a8cb1002640a421c814306da082c8418d27102d32c622b8f671e8d2b865708d9f197605dc6b14ae195c205c40bc8cb495c332c40b98d5893f7085444b48839dea22c2093cd5b0549032609380c914de3b241c84221874a20ba093cf5b0193032400d80151e92049c80a40c99d92115c25b822101922e4c80a422189ce18fc2db906b08ae08844418e79205211c44fd488381ce108c1f1845708063d1c12980130286220c1058d268443039c835845704420444814845d1c2e2b846fe422188460f8c22b80cb08063d1c00980372052050c21c836d04160882836c457096e03226fec983077a25fa6fdcdfb0a3e37f2835c0e7038d29be2428a6e9fc30f8c22b906b202a3d242398f47087a3e0600981649d930ed41d98eb507663b241da83af072a29be2118a6e9d930ed41d78d4f1f2532be1048db894df29bc7648f81195e147c7f04f819fc626b48368f81138d3e4e7c99014a13735ac66381791b4d42662278b90a12b11cc335507d87c6115c201907b88e6414e712866a9fc33f848294d4f9f262b52110cc511a9e36346d08cf91b7234c405b8220a0e7331c6eb82c91b8541ae59e906988ae0f8c54fc4730879194e00b865295172a2c1548a9ea0a723fc7894fe19c2e0eec7f08f12a0530bbc23f501fa03e26541ad89a4a03f0d5c8145009856e0f947b3c24108053b267648f670aba0eec804501588ae0f8c8408ff58026006c7a34ec99d9227427b3cf67138d3fae1f1845708823e4e7a482b09f1307140d14f678776405277ad07d115e0eec32e4ec991fe2e42070c0e101be083c22b84b70a323a8627d84fd15370ad4078424d849a0ac2070c4b708ae2a6c07049e7876a3fd20fdc2ff1fe9038625b89e703f6115c0708375076a0c9c5a8c4a90a312c1e17d8ff4819341cc064851881c307ec1da89e701c20dd41974aa99f6a2a2c1de8aa895f73b241b09094958f31446d3814f1b192a6e06e907a94972b4c54d4247a0da2d420fdc24703f6279c5638457080612b45254ae19d82190c2e18ae115f6269478a844f074a3faa57dc3bd1d7e20c2570c8b1077a) (q (ReplayFast.packedGroup 6 0x324201fc59b190d002e03a804a800f001c6488c77007e2fda003c1e101fa0414003847318fe31ec64081990479001e63b800b03be2fdc003806d009232440af80fd168e2ca4647841f080a322405a833705be15ac2e7827c8017050407e8bf700da057c648400797ee001c5a38b4b028e31ec0af8c7f03be054464880550362320463b847d191a0b4403b8b290b4d001e63b841b1922107464482e117ee002c0038c8e8017050407e8c7b1906002c213820280172fdc6418151045e3202003cc89066e324420281df016615ac2e7821d04fe011c003800b0b4e06dc642415f98f605442bb406d80da00f463b8c79191e321401f8c7d0b0e06dc28f805302be01ac2c5833708ca322416ec405050d01b617082dd19121564645403f807e01b42c3c07500ee161c640421d866e09f2036cc85036e323c28f82e318f2014c036815f1dee162c2328405028e2d2c0ef821d18fd161e23e8c8c8aef11cc64042d185a20b4c6458b0d19110b5e16882d71912322c64884191619152e2398c90809f01dc0274413882e104a111c223164a3f622a4c54918c60a4c6fb454985160a3c637413b89ea04ea2a1c44f0db514461af836514cd12764c282151241126e4c3821512450b6e45381e593f622ea0d7d05d13c90686707897483230f64207417396da2d941648b0082e305cc0bb8171193105ce64981731a25061e0c3808f01261dda0c3c6d5012e1a9a09dc4f7138904e659a8d0281af035c68582c51919035e16482bb1915009e0e2802715d1017603d85a6804f12d40e2820b00ba061c09c84b9038a035c58d8b89165e11f405b8bad00ee00f45d982d5027614fc013413b80aa0b6c0d78ba281af035c24d4027896e12e40138267174d01760e2849d032201740e2816f0bfa032c25a84b9041602940f28b1a80bb152403b819108b2144409d8025096a12e40e2816f041612742bb805d0a963a9c2a1804f029a2ddc23981a1083a2edc2028ba905ae42cc13e8353154115de25a820b0972032c05290b48a9312d40e2820b216d07960668b48832304ec25b84b5097205bc23e8473085610140c88b1317da07945c0841d09332f5c137c28f215907960378025096e12e40a680f317a6161c74985490aee14fc02e81211e12032c047825b04ce029458e4191896a12e40e2829d04162a8209dc19103ca060c09d84b7097209bc0c881c50932127625a820b161112660c881e5030604ec25a81c509320acc24e82c504162e9a24ec4b504162eaa24cc1830932116454f449b805e02a2137c03904dd07de01b80a883cb07140f24191838a06440f2c4b51e3104e625a81c5041642c425b8ecf16ba009424d8b2f002e125c24e84b902de029406580d703ee2e8c584814100de01745bb854b029a07947598138a16f11f45d650b5963602dc59750b3896e12d4520811b10a92c6e25a820b1635151e03b85468937127424d8086a163071457450af868a289a0d0cb4b168e0682856c26717952ba625a820b15d104ee00d8015027542ae1368373179d09b6019826c84f3002c13c50a98d6e024c3e650a7842a247a0fec14303f9429610a891682ff113c0bf50a389e6267a678c2f3068a0c4a61ec3b3210d17ee15484470bf60e125fec17702e6335a5fdc0b719e12fe65fd8c3d17f205c45fe4c3d82e605dc6124c2387560e325fdcbfb184605e461e4db59b6a076a782c11b1e0a3b02850c01b003207522efc4590c3d10ce22384f505f20aa42ef86230865427e1da820f160d427627a8447075215ca7afc4451ebd3bce57d8b390c32121c7794e1b9c362bea84bc5032029421e27c8518937f421c4df83a30f45421e1ce83970f49420e1d083a90f493bb622d82651dd910565a58415087941fe1d185728d531b9c04b86a8a0fb12d425c8372a0eb343c24883f49f77112c5f148fb89863aa47aa487d9f7621f447d4f778922075a11ccf77096e12e411c88089eef12dc25c8f768be7171c2f94239823623620e0c1c1047141ce7628f3aa0db1134822506b87b22d52831c077004d3d362228f4c94d3130c4b2426d896e12e4136474f94d20d94395474b86ae0d7c3a5473d81261f4239ac7350e7a1d3a830c4b90c7b084431e5055823236aa822c11d17c540f661682951ae918960098624a02b046c5f14e1d822238727e3c4bd089a3f1a7fcc4b909fa0eb428c4d33877634ca7fac4c1077239327f9c8b30236200a7f5c037064d395672382f31ca917361f485cc9fcf02141c74fe588ce192a000c2e100013f861d385729f8b046c08b88a28097009402540b1810202c2327c1030c9d3ebe04080c69f23042c0b24f8384d60064050404b82a2012a010c02100993d9e32b8ca18986130449a41a580aa014c65040f581ea05c40d24f41803600648304cf39e8233ca78bc10502813bd620a8b470805374e2298dd29d1f00fc02081ee88eb116423a400f83de3a3c01f800e9db70eac1c74bdd81262f725f1cedb09062f8a76dcfc509c52bc61dc8af09d930d947964e9b81123aea747c0b103dd39e646990449c2f0ea47894dfd87522d4a084c109028908d616f823484730b6411c82788a83008c2a04dd387c610f26d0c46908792e561d68b949b3f04dc2084d618bca17426acc4591c6d34c626f837499930e7c78b4cbb88720aca658c3a10ae52f8604b8b66973f0ed4727453b873e) (ReplayFast.packedGroup 6 0x140454f882c9c632bb47354e2b82360f6470dc1cb099a3c3270cc44d088a23324f7c3e913dd01e603c858883ef025c0fb8006990f01a45c58031007d28be1a28a2e9803287c1308a4081e73ab477280f2945b321c516417582ea20b23a7c4550a3114068518501133a134427a867b1335140627b8993091a120426f8501131e1bd43a7899506ca2dc40448bb986ea2bba280c501200e1bd23a7c74f133a123424086f513220d4c5b880e918ed1d3e76690a288db11b45dc41b58e9e3002000c1b5000137fe240848b1ce9377e6e58d8d0812377a670c44b1a75310e1068b14985b30e4616814b1885335e1af8f44981b3384606814d19ad019613880649bef0eac2354aeb875a2baa301c60319dd37b660b814b182934660a68d189bd72fe457080bb02e137a61bc82b09b4b116c8304da183963d826cfc4471d8d34ee27b9042992f325c69d4d6f87b2119255cc44915713586225906a9a830c9482f4d399a72359a69ec4d309dd34e62048d6e9a6f0ec41ea4d2382a230ea688cc971a71342e01b9010999f12fc2618824996f3e442204af59e360764246849315e9329e2818ede8fe70ed419747d78fc21f5c1df87f28a1f0eac1d8830480e7143c1ea407180e2331403c8cb680e301c40398da4993f016c0034c9d80a2015c6534b1d89822c7264cc3b1065d325e64b83370666379a64bcde9066a37aa5bec4fd09660c0e181830100391d2e5be874b193a0b246a041f79d9607dc201476b87421daa0d6c4f313c905761ba8fa881ef03dc0d6815c992711541f6816308792fee5fd8c4699230ccc058400180de00020f4c1e90f5d323e1ec811b07e92a3e5478ac2991b0eec1dc8a2e99170d6c1ab88c699130ea41d287b497fb2ff40034c87a11228ec1a68720945b422439d8a2d06c62a4a642c331066634da14fc3431c92358414f4c8384221eb2640c3d9173131fe1b18fb298fb112c35a4c7b88960fca63cd0a5133d31de3ce808f0de931d6158862a98c3053c0864c5f88962a7a054c019002a02a262ec7af012e26ba60dc2ed012e1c9239ecc1b011e1cf260dc72f012e1aea5fbd015107d2d5e5ab879f01261aaa5abc097011e1bda21bc4370719076e5ab81da893b12744ed4b1d898612f44ad4abb95522aea576c44b15d9131e2638f7281a70e9c069458b87622c720c5c4fb0b1504ae0c5812a804301bc0104475838a11d211ac33104692fc62288da08a9b146c2a6490389be240a5d5c459175526061d6898097db11447f241a580a206925eec45121012f5e22b8f4697a713047b84bb7874e3ce25d9c44d1dad167e226859e975b0ed47954903897a240a5d5c20d1f112ea638a9046946f0d5480c45b9873216e2518c23f04920cb2511ca23146e0ef45184ba7806a398a5d1c0a1014a00dc5644b89842205925bfc033048209aa2a4c0711c55087610e8549052a0a441468c60843b08745bf829b052e319a5bfcded053a317210ec21d1bdd2dee64f8dc896cb0ec41b583d496930d9477f8e70914f229c0d14b359c322802597c45920c12ca684f80c8964b3b0c73e45c19da6170475f400d86b20032267c4cf04ee367a58ec36b06512bb61d28aec96370e945bd4b178092304a58ac4b717e12c4e1a9903a9613116471a4b0187b2112c7188b988a7b0e9c048853d19e12ba625c8b16843b08746ff427d841a09f22d0c09716fd060602d83a90b420602528c16d03312856227907e8e2b1c541a7904a8e2b1c541a9835f14291c5638983450e29285e3a3901d142e1c9c1a88a508dab0c9472141718daa05c464b424ba142092a05fc0ad017d029e01b83251c8a029a01fc453007d2a862c68154953f046c1f9c5710a0a16942d983f2951b113408e86110b560fce7bb83f2950f12f47644a0f86c228324fdd0151059248e1a58e7c91770d0407948a7825204b422c8eee90a30bcc2608e748f63023c04987b08837106c0a3474f98c20b0462f474b96fa34f236ac05902e234440bc8d228d4f092c140410d821a1a9c12c88508d4f098408645fda152025c047872a8b5b0e9c77045a788d22f0a2a0c07d0a8112262b4848907e1162e22a8f248b0f112c2238ad08167083405940bf811e02fc8118b668b03092c14243c787760f1a2bbc44f089623c22b2c44f11ed152e5548aca88cb046c23281dc88d713ec730441f951a107c25d852688cb2dac1fa441f951a130425f846b150d106600c801501410bb6049808f0f8d0b5e3a5874e85a70ee458a42d19a5e33dc05b8c4e84ff283c13f8ccf017a306a13fc0bb0172303a13ec1c5046108f66398c750a3e316a10ec549053231a20f0c2fb097a2bbc196833f04a6386a0dbc1cb149506ce227805b07523d2a0afc45b080504be2d68fca810302042b24121868a03ca082c45520c103f61ba832881e70bcc13083a5062102d60e58bdd0c72384a059c4591ff101b625784a103e901ae3718707042a1bca027c419050d012e14e83c305da013a012c14d01e6009402781210b02151201fc3e30805001e5fb8007009632340358c89053200fa003c04b191a001c03582d6800f012c64680b50166001c63e8bf718f2321402981b3025e053c036854b190102d603b8bf6816710140358c89009632341448b0d047e2cd4645406b98ee012c64682d3000e31f45fb8c79191e321403b833700d5012e5fb806d08e2))) (q (q (ReplayFast.packedGroup 6 0x2d4a05ac4c309c218e430885ab016a07b445e884683db20146d540b58986138431b85b509be0824589884114061c3c05a80ad03963b2424e81ec9083116410884e10c7218442228dab1bfe046c4204dff83ce2ba2589c4df041237fc3878b13140537fe26184f5088a3b1c1ca8c8b1ebe210205ac0b514052c4e26f83751625024604883a71bfe3f823d9cb690f65288612e831493ef289c51040b5816a27da76cc44920fd3b2627c8b2e993b113c45b4b2584920c9a0bac4df02e9290e1a58ec892f3289c521421b80a6327206dc0db06460292020c04104350f1e1cb83c6809701dc02541b7898606da2a0c0bd0a8117ee1cd85fa92d7255c4b58b2512f1322e27386390b56184427a83db1db22bea46bc08f0f5523064608c8b06c2235a7c4c3671f113ece1a989a08e730d9c1a787389f6311645744fa1856626027cec4b11db53e261a787088a9301442a44f7f859a2d4a7bbc39707461f8a7b9c9cb072e27027b8c3a90ff13d9e1d283a110b93c361d48f0c94830ea45204f47874a3d1a7b2c3a9074a1f3a520c3a514813d8e3aa86ed042a1c3a793cd290176311a547cf27151d021e25684af010d2afe26184bf12dd277e2238abe8937126c4ef443387ba10ca7b0c3a5073629727abc3a5134d3d2e1d283a90f953d1e1d487cc9e8725a41ab89469e73111c3b64cbf888e1e5a288c511197d393e22b84b71c9d22f67e588bc92870e841d289428463081c118479187521e4279ac3a9074a1f4a795c3a51e851e461d087909e4b0e941d4878a90870e944214f1f83962ae41788fb0886f0eac21b419f833e066a78dc3a7012e2d6221bc4a1086d2c1e58380c8919b113c22388cc9e330ea43e14f0d87361f8a245c3a113950f8624583e09e13025c0034eff87362502245c48b06213bde41585229dc3045c6964b718986072c049835f16e13b5e1b3835b0e512d361058b4c9d3713d445b4437895a10dc293492987562c52421c3a90ec9210642488411252210a486c4bf121939d622788189cd7084c5744e61812e393622787749c33113c3bf419f8c12067a494c4f51251384e4da83530dfd16f622382a90b79383e1789034964b0ef45924cbf8e920d5c3944ca1889632c263cc3ab0a312a3e5478aa498070eb41c64a918ff2016c4854a4187361f1a51fc4b909fa0bec259416195220582180c30105660e42364c34f06ce1b2251cc35306ce2642517c447089628fa50ccfeb065127ce25e8397077639323ddc397147106a60d48e868303113c0c04731874e0e643f1461589e613d4568431389ea275a0edc2f3012e076c189453b83963f420bac1750a76185439887bb14821bd23ddca0d0c82176431c8501132e1eec4ca87b91f1a22a40598af313251eee3dd80b31dad1eee1d88a0d0c7212e42808c031f1a22a4106846b1efe266a398c61502ea1cc45a28997145e263a398c175122e18543988a0d0c7216ac5f0898e8e63130c3da8e310f75185648b817513e514ee0ba853b122e27cc48b8a2715f21cc419f897b132e18547538c0293e7289c52187c30986140422583a91d8d14ee0ba853b13e628642258c891e2528668578a18945f0e9c79a46158a02112c30a49f38a76289c5178a208a77245c5138af90a761cc6791897a8a773bc44f94175994214ec1078c79076a12e4235899713360f6c22284bd02e914ee65f8e0f0e62130c4ca898f0a760ef44c84731944e290c3988d2d0236215a707ccbf144e24f425e8937126614ec1de8934997f03b46504a2594460eec1df8a249943245c63c897b0dea290437a8e0f0c6e16d44c880ad099131e6513899e973f0e844ca4b459cea1ed257ccc7912f5192e731864a8217042c0b54a279d9a26744fdc997089627ec4cb48c989722e7a390c8c9144e1c8251cc34b1cd528a61788e9a944f232438d844b202a1b12464c8c9075226744cb844b0a0215cc31c8e131e7614a451448c99192289c3dc8a271192398451c8af9074228ea57cc4f9165e28b41ba88a9132a264408e839709823cb47ce89929473289c46483a11471289e4648a270f8232fc3dd4a27932e267473084b909f209c451388a894830d4c4c84a278a064112464c8c901de398427c8b2f144e265c22688a8944f289c51684f91cc22cbc2808a410a0a15cc2d986391c1e3d5c4674a418a022ccc5204a2789f239845978a27132e113470c85a71131289e5168b9b1ded23262808a2703be23243e087bb0f6e328477048c99cc2232457c844b16892be625c84f904e22be41a9899c95f3140457c88c2944f140451387c10f761edc2608ee186a63cba513c8c908962e6c49d893506a63bda464ce61097213e41388ee11192113c5134ef78a023d9c49d4b458a0226745a28990944f14045208b45144d330e1a680be997f425c3b14c05811e388a5d1caef1fce2e8a601c79d073a264a3dcc3a907421ee215dcef718060b0415d8cbe980736fc1648cc2836b06d460282bb0592300a77bccc51ba20b146e04d0b876a0ca419782fd1a153bbe12987f29dc3290438d8353144d3b661298f1f1c41342e685826a9daf245c7b188a89d930e5c7fa4eb39f420d2c4614ea79f522602749c0971ec939f6294842a9ceb1f041a287b699ff13047634cd199fe341c19b8cd09ce30e948034b639db22d8a735c3b91649398e2ac84209cc3265c4c783a50896) (ReplayFast.packedGroup 6 0x1cee39d8a2c8d931b24449473ba1121cea51cc3b11c6928a66c680bb1a351dee73f877a944b30dc1468c349447372c72e8c50943b361c1498d8a942331947528c6a9407225c6ee49f993f22f94617814f1ac527e66c08d231aad25ae6178d79052635da301c96b029e180a4b5cce5016e3482498c2670439235e46b8c39052230da46bc295053a365a45ec8bd187522fe61d8d990526366a323c647029e22f66ca828f1b3122965c88866912f28945118c8d1479224e367835110e120764388895077e21ea3a6cb7b103a34fc627473b8e9a0d8c1a4873a8e9b1d341a88a929093212462782911895212614a8e40908f0cdc6e74841855221ea3bdc77b1b85209e02480c0903b31141458c488f2f2fcc6ec477b98a20a3c6e547279ad2313c38fc14d1b151c5e2c68156853f096414f471189fa0ebc58a470d86ce0d3c39b470987520e6c3bd46f187520e6c3d146c787521e9a358c5031e9e0a9c82b46ad89823e8a32ac36120f2392c708404b85aa012a317c3a51dfd122627186390c761844244455f895a0caa29ac48f062d14ce1a28e3087af094c1eb840286bf04dc007430d88922d4a093c253024d08de1d08ec6836319645888655036214ca0f7caa5073a1fb20f5c8e11f96219a0f1cf9d096505d62dd840e822b13d41ed83f11fae14d205ac4f51db100ae1de8e5a805300a401580b50e721c7a014c029022a02d4374834f0dc9045605a802906a60d9c49a40298986138c31c85ab022a00a427a80b509be39e4224900302ea0c345b34175822a02d401484df1cf205d426184e30c7216ac7e586c682eb045405a835f1f65045601480b50056130c27186390b5618ec19f8e7708922d9c0448aef022a0d3c69d8732822b34ec38b402b947202d2014c029016a00ac26184e30c72427403fc6b1069e1ab2015c0b506ce0d4c01484c309c618e42d58b690f6d00a605a817503d607bc26184e30c6e16d431c85ab0422032c0e58f5516ce3a3c014802b096e116c61e86f70e0e0c34768402b89ea1ca41868447200500a601484e30c72188427a83db0cb22ce408a862f00fe08dc0f1802a83df130c27186390b5613d45b3844720060c341d0872683d7130c27186390b560cfc84484b916ce022475d84a904e105d605a81eb02ea0d7c1a984c309c6190c2e186370b6a18e42d581cb1eaa2d9c05c81ef044e052c42c4175816a0d9c0f58211097205d422d855f187a2be4534455f86ca3fba0f5c4df016a07ac38884df040a157c25c8ec904e201ac5d2455f8e1a0d2c38441eb816a137c38884df108205d605a836702e902d605a81eb104e24c42af84c91149157e05a81eb0de2209c49884e70c86170c320856f0c7216ac2af837d0f2d157e05a81eb0de2157c73889488abf137c42084b9016a07ac41384df041225c484b855f1d9225aa0f5c0b50e0607ac05a84c309c218e42d588d716cd07ae0f584c309c218e42d580b510763f2c45b47879a7621e22afc2710abe2e920f5c4c309c219042ec86390b5602d426f8f1d03d6211c4208a6b20f228720f5c4c309c218e42d587871e3a02d426f820903d629cc0f6886283d7116426184e10c7216ac10886370b6a3b246ff881d03d607b410a8ad0903b224c43f8fbf110d1e1e26184e10c7216ac05a88490f0e3f2c45f4787816a130c27086390b56137c3c38a1110823c744fc4787816a212426184e10c721a962d581ed82363d5205ac0b503da1b8a1bec227057b023c15e81dc83db07b405a837c8993139c7b4864286fb245440d84e70c86170c75f889683db02d40f684f506fa37f43c3437d89ce18e484e8cbe857b054406141ed888e137c05a82bd108e21044a181ec857b02d41be84c9057a39c44a244c989be082405a837d08b2139c31c821109ea37fc22390151962259a1bec4e70c721844411904110390af61ed844502363a2a0f5c4c31eaa39a40a581ea816b0af405a84c309c218dc2da863908460df42d584c9213a1aaa264c1cb09862da426480ad0f4113260f781370f510df62d5837d213a1a921becb690ec10af626184e10c7216ac57380b509be082426184e10c7216ac21182bd06fa0dcc45e8d6a86fb1b0478e882e857b137c05a84c9108e108c26184e10c7e16ec31c85ab057a3f2c45a83dd026e103c454827711590af626480b509be082442384230986138431c85ab0c6e13d441c83dd16ce133451484570d82108c0a384f50986138431c83dd076618dc26682f10b562d9c04483d305a20e3c401900906fa112415e8f1e908f0ecc11044c98f62211c26f820906ee35ac05a8423142605146c6905b1ece1322423c0b509be0ed421182091a6235ac42388bda0b6051c6c648478986138431c85ab0c6e13d441c83dd099a383c5b3484184221ece1da8b068f63044447d44c9898613d4798422184222c1a05ac221016a130c27086390b561e9c5b486fe816b02d411084c309ea111c7ab8656816b088405a84c309c218dc2da86390b56072c3d887b31fb2408426481ef121604dc29489048f67088441b47b189be082476486c309ea3cf47918f98893b0e8c5a94221893a130c27086390c2236ac22284f50cae046c11046c3842211646ff40b58986138431c85ab016a1b0c3d9870e8d87130c27086390b5602d43088dab093a046c5b387b10d85127624e83951915127622281ed89ea)) (q (ReplayFast.packedGroup 6 0xb5e45f8a1d0642160a045c49b05ae108c045867303d30cfc3bb86c5090212fc261879103d11b1627186390b563f2c7ec8791091a3b1a339c49b0116230433987d307420ba4273863f0b6e126c16b808b0ce624945a988491d3519ce04582d709360252208c4bf098625a204ac4e71cda1b12045c2d7093621e42278eb3067e108c22b849b06c20d9c47f877d114219cc47e83e3007e130c0e58c6d1e76022404a808b0c722bbc2d58e251eaa10ec089845d026e18dc2da863f0b7610442678275001d049e01f8a2d024d21e622788a909ce113c3e9884f8c82176483c4849807e28b41778253054a05345f347d3893622c23bbc77706c214043dc900311311dde3be88a10752130c6369003011213dc57788ee8d8b045c7e5879112490b5e24d8423199e1dac16b8ec7091a39bc27b84f501121ddc2808ccf09c618fc2db849b0d891dde01f8aeb10f11b1612988311072280441a46bd901628543b342d789360bbc24d86bd09fe108c66784e30c72115c23f845d0d8a3ce450a82d68d8b115c23f845d169e39d47e988308d7b113c40746ad909e201c50a8762833b0f740ce44dd83ce18d224dc0eb0105105e20c8fa088273c4c41f41e9a00625a41b0893883ab1af45f787d28107020c38a8083067e238401481e902de0f8c27d84b707de137c3628203145a104c57789810ab2108c26e8a3f20b2075464984711091104e0148a2d09be080c4708083007e07a4362816f07de108c6e782831091020e26f802911c200fc1298b1d0106138431c85e5195e2fcc48c8e4718890abe7fe826906060aba0adcc4515f209dc24d4083972a2384014803f09be0f8c27d84b701063ff472281d50d5a27f420b9052810700a401f826318ea00a401f826307c607a477684df11c2058c3bb8083040636e46ee8c4518f20ee40ad40838052007417f83e309f612dc26f8ebb20b2020c26e841310ad1dde26f8375005207a401f88e1163a137c22984fb040a138431b8e151b9e2ba451681851a4e11fc22e877691c30dfc01448c18a021ee45a94857856219aa0f4c42303d11dde77b883e87c31ddc7e5878a83f71da4751876483d300a401f84df04a612dc0f483e115ae0dfc7fb88571b6e23040fd811711f5215e26f884309c618e42d585e511c23c4c42b835b10cd2b5e1f08f93005123862818cbf06b6398456b43e183d20f8484448a588d2414a1f0c02908a613ec73541e9805200fc12981e906fe3fdc27086390c8617942e18cb71bca22946f187c907c22e4447048a590860f844524de589be00a401f820303d20dfc7fb84e10c72179422982531bca35941b687fa9acb140c6b24de5996e00a46f1c4b71b6f084c6fb4d65997e391c2d08766997f113c4044cb780520f8c0f48a13007e2f767128bdc83d300a422982db03d1129626e8a3e83d300a401f826308a60f8c25b81e909f612c425282b1196d07a626f80291aca00fc10183e309f612dc65f81e89acb00a401f845308d2414c16dc2131ff107a6014803f1716331c6dc82db00b607a265fc31b20a121266238d831b6e3594424802493fb137465f48e193fa3afc4704da79fd22d4a3fdcc511ad605340a88d8d1b4e11cc20a42478fbe1af43fd8277048d373e2389052995f0dcc5d48cae96930eec5a44d97897a13cc3638d951d8d228e22788a29b2b113c4594d81897a13cc76388118896204264ec447193927be22889ee9a470d347e44a6d82ca41a2408c44f102121365368d648d8b31141a78af88d5b13ec356414982922d4a356c45307c6348a29cc47104390b5e409881510161ab44034149a0e60b5a087c4b3021e0bfa07bc1490a7203da29ec84b0ec62134362853d10a9358609b88d698831dbc02d8816986f2fa461b814b1881192e1f4864a8ef31ddc3bc85990ee90afe52182bf1c1105ee7be817a95e3203c4058af110192ae61798ab899630e84815425784ae2d4a5a7c451169d095e6588ec68363095c0d84ac1958229d269fc2611ac134c62348dd31676284c0b24d2b89ee22ba0f7cf7703dd34a627b86fa9a4732fc2014d219f160c5a61cc2b30719295e52b8a7904ee287a600cc39180118ae63a82410c55340627a89e099cb0ac42204cd597fa335265fc2431d3d2c061d48b0098cf112c6334cb1897e130c7a14c8d874a2692645c44b0dfd31e64e990a71305319e227890a8e9729241548a34836b04e40da80b70e952fce79a8bf31e5505c60b880b717f13166237847e87d72c34144801b07d5315e38982610e352e9662b8c59174931961a88dca98af378c62b82951bc92fee1e98bfa98b30a6c1468c5898b7409c4f24bd989fa2f621f5c3eb17b931164de906712fd1ef6279900a8367140446581b30f79299627984f714c930d62258c349873096c12c8a74986b113c46c4c09a00625d248cc9af12fa085448c4bfb9e4e36e25f9c2151e492f9627e8c78974b316c1478de6957713dc4e34ab189ee2702554cedd15610abe1578c228a972aa42a58abb07722a8a5bdc45708052c565fd8d2894cf09645334b13880210aa588c6390c7e16742c881531622016c8174b11919604dc44c484190822242549c2df05aa319a09cc0d702723402539cc090296302a534c3b504cd28f6758853693df119c4f7485790aa1d8c70b8856944721245114a2d9e2e106c6e94a1d943a30ca449c0b71a55) (ReplayFast.packedGroup 6 0xddc0418a1302d6087c03380a5012900ee26f808b08ae03d4041840307ce044c04180f508060f9c0b580a5007600440348098807703d4052840307ca0f9c033803b003903d626f80f50117083c04540f588ae3ff404180f50227083478540f59716028c7fe808302d6026610f84df06e60256570818719de304c66f8ce900ea054407a408381d6422421180eb09be0dd4075800f007e169c04a8283010608bc6e78ddd1b96375c6288293112d020e26f803f0106114c0ac800f09be00fc2d3808307c6240c22980951b9e11fc22e8e2508822d2c04a8ad901d6137c27089bf06ea18e431b89f91c2a2d4c41a8e75098e1af204ac03f012a098c007826503a613ec17d81bd075a114c25b80990b0611cc20a81f28133137c01f809504c6003c13281d309f60bec0de80830166321c07583751772028400b814313f205945708802812b0254075901e812b137c04a808302250256211803f001e137c07583771ffa050c2d384df013200fc1298a6d13f202520d9c3a900ff01fc1b383530f6d056610686510345044e16b803e812b210c27384130c7217946b2408d88a612dc1f18be517b9003e04684df001e02545948028811b003c26f808c812b05640148a130366056408984b7001e00a4107845717b2258421180951286400412b415982b2137c17b800e82b3003c26f83af0442137c04c800e8227003c0ac80290226116c25b81e91c6e037c5d542f7807e229406441fb84220ebc5834113801e05640148113041e137c3d941eb89fa393a0acc03f04a602540ac84230986138c31f85b7106220d44168a01107107a626f80c88373268c04986fa82b3003c26f81590192427c7648029040628b40e38d2682b3003c26f8a130226056401481b382da11d20acc211007e032438888a48227025425b800f09be02640148457041e2f642428113088e407c09d8b328227025425b800f09be02640148457041e2f64242813b2006121426188dd11fe113c271835711ea18e417a85e51c420f5c18840999a62032204ac00f09be022c1078029011b0dfc064408b88ae12dc61e80c88107114c27d88c9041e00fc22984b701922f642348dcf0f363e4a007c08b0846003c7fd808d1e4a020c4a484f51b3d020e045800f011a3c94041803f05ae226c2278f1306fe2532046c08d01161c52046c08b001e284c04a808d0846020c04c8764811b020c04a847502b2083404684230116003c7fd84e10c7218842d58a1308ae12dc5b386b909ea111c24e809910c221741ee8be5086a0aa442d4099838a051426f81b2812b0234211808b001e3fec27086390b5602641d4809481330f843b2409589c2237431d8094811b108c045800f1ff6138431c85ab010600fc16b808d01320ea41f08842813316ac7898d3103d50236211808b001e3fec27086390b56020c01f82d716ce32fc7708186801f02341a2835b001e24d2046c08b001e3c942118a13028a020c26f808d038a3d140d9875e811b022c0078f25084602345ad809704b21e22046c08d0c72138424384bf1e361e52046c5ab0bca1684188875f20261dca007c4c30846022c50981450106072c0dc8503200e39bc2718099012e023431c86370b5617942da8f5503d207ec01f82531ed6391c18882f705ae38646b281371f96044c332800e85af19445d541fb8986138c31c85ab039639bc04b84df1e723f2c0ea81c51ed610420f4c4c30372138c31b85b50c7217942d581cb1cde023404b80990a06401c0458423010612dc0fd84fb007e094c16b8e4706223a8c17b835f1aca07a4106892886bf3d540e584c31f96044c1af820d1bee1e8a1afce190cca0d7a16bc35b0f3907ee26181cb0372138c31c85ab1cde025c211808b1426051404184df1e723f2c0ea81c50365075622387808373072c26184230116284c0a2808309be06e40ea803f04a63ad427082d71e3618e42f281fa83ab022c0dc87c90986108c50981450106075427086390b562f8416b90050ed90b5e26f82d7038a10461b689f885af3b8426184e10c7216ac5f087750caa1df20eac08b203d06e61d284230116284c0a2808303722e440ea84c309c218e42d58be10bca115c25b81fb1dc21de40e28e37079e27e20fdc7670b321d8a0f4c76304b207ea0eac4c309c218e42d58be10bca1f0c12c81d48373137c1ad8b4509863cca04ac56909ea26aa045c08b0106137c04a8475038a3c5c0d9c2071a4d049e25b803f064211aa04ac095105a0d8404a882d0846333c42784e2812b126c41a408b824e126c04a808b0372108c16b8361069607a44668e4d08e6374c0ac81b3022e230a0d9cb111e7606ca16bc08b0846051c09380950936104427186390b5607a447f803f050611f416b844f11410b5e7e588c71ac223f2093c49b012a108c66784e30c7220d41b085010d59025624d8095024e228432a8898824f0254339808b09360b5c46087d301060e841748423028e115c26184e10c7e16dc31c85ab1eaa400c74d86c5024d0b5e26184e10c7216ac04a86730116126c0418423028e0b5c32a8e4d16d21b4a362c4b709f600fc129832108fa0a942c1871e85af108c22184b7118e23f447f813709f600fc141847d05ad0256339849b089e0252339c49b0ed6108c66784e10c821764339880720ee203a339c49b0846333c270844f0c82176446090791069))))) (q (q (q (ReplayFast.packedGroup 6 0xac4c241b78056078421b89210056078470981b7191510de01581e10f4d105e7898c0885b700ac0f082da862f1304299423b84c20c5a0f0c489173610dc20b823b07521ebc37881e10f55105e11d83a9074a1e7a0f0c41703c110de2258489202a157c2c183a90736210c3b584d909f61da40f1c4b905f610dc0f145838abe112c80a848304c220bc2418253090e022457590150b0613dc41945839d8e41cc260846d136d157e22590150abe08ee22590151e26120c24382530112160c5758ad90475160e225848304c23c4c433448982b212242afc3a90ec112262258f130906096c2448501200512260cd802b09be1c8449e44838912120c2408b548aa71bfc52587a68a87096c50d453d874a0ea435744dd8e52096438d449d84b6315a24dc353036d121e7118481091a39ba242c32914323e0c193441381262d8a0e9c3ef03a5104627c88c887c313d42de43d78422342a0f0c3ad03c1076e1d381da86fb032c60d4365875a2e8a1afc25b17750d5e1478bce829307140a4419b833600ac1a7c4df1cf90c460ac906d10050bde19f8eee84774134763419b833608ec2258bf68477066c01589da83670e947bc419b81ce06cc0cd802b05ee112c11d42f79d8219042ec8f9b05b602cc78982f70fda31f43f1836515e50bde37f89cb1692270211dcf13202a1daa0d9c2f703361164760863b0c7208342258311097206cc57480b304760ad43c38553213a0aa43b44311889640544218f1285ef066c01582db097206cc11d883685b73d2c157c6ff0f4e335c4d3423b841a11640e2847515d23a5c51e823a848f12e40d942218e060d4c4dc41e99a663d644f941b389f6115451c419b805608840cd8c6720da405440c419b844207a401582471f8e06cc0cd880e836700ac0d98fc71d8218e4308811b1b560ed410784b908d622da0d9c24702b206ca123c0ed1f8e112c0ac8e170eb907a6110802b02b207a2110c02b0442319c445890b022e091c5618f99055d091e0768246855f24941a58a98848f00ac1108f7115221fe4485888b022e319c0338b03180a1d52110c02b09e612f46cb8d95044108c626d822997da15644f7422181da122c76341e9902213cc760863903d23f1c40483a50ae507a642f83a51b01074e130825b13ed06ce3b58d8083370e846c0415f86c2396a0acc44b202905261078230824f096c53341138896150a048c20f17b1023610887108057108c015407f84c609940e98a8113d228fa015c00f173607a4015403b84ee332a015c00f173600ec0be802b007601fc0d98f1280ff111c048834f133500ee03f802b0076003c26f808d20de094c166890309c218fc2db8dfd0f86091c3b8408d8416044a03fc02b120601fc789890309c218fc2dd83a912061eac3d087a91dfa1e7203fc03b088e138432185c30c8215bc31c85ab131220ec3d5837d0e0500ae015803f00fe137c01d820b001e2d2c0f9407f8ca2057a015c02b190e00ec481808d09be082c03f8a2b00b60ea45858ec6811b113c515402b990e00ac01f803b04263b8c0a4808d20f6049c84d4149807600ac01f84fb1dc6114c1098ae91206138432085d9029241ec3158af11c3e349a0a4c45305b502362298ff8805700ac5cd800e8057137c0468eb51206023427186410bb218e43e4802b029205640cd908d088e29ac7e487ce83371f1484e8a54829300ac481808d09c618fc2db803f04a626844d289a91402263a015c903011a138c31c85e50f9205240ac819b044219042ec802a84431f247a284470ffd00ae2238f450fde00ac3df419b888e3d143ed4149807e094c0cd408d8e2a0232048c4471371023648184e10c7e16ec046814901223d947a38f3519123bf44d04149874a05640a48851037b111c35c409182b2111c4d5408d811a116c01d84df007e0a1c10583731752372c3fd8c51012214f40de82931b9e375a0dec90309c218e42f2803f04a602345098143050e0abc019815f030a06f41d2819a837b240c270863f0b6e26844c789a9105e09dc5f482a08337391c0a4415f9ba611cc0cc41499e8a1e82048ca13011a116c01d84b709be00fc07782530416050c2358be5072a139c31c85e5012202945ab8fc119c6303c0a6882e81230c64751809318361aca046c08d09be02443e483711d6a057c0a4816b814a13d435c8b1e8123137c5d48457007612dc0488a4104262f92048c08d02be003c7898b5309ce13d45cd86390ffe29fc048875882bf140c46e8447089e3dec36f41598cae2e4427a90391e8a1ffa072c8cd1d8d023601d80ef007600fc7fe8213011902665f48c37185500ee07590890075025647f83611199020e1da809f01c900ee211803b038a00ec007808b0076115c04a8083096e02640ac839509b9056664e8f7e8133115c25b82291ff20ad47e680f10a320e5404c84bd1b4d026664e8656812b003c04c809508ae284c201814300d902660078ffd012a050c0f94095845e00ea045c473178500ee21184df00762ca401d8083001e022c5cd809508b6026204ac45b041a068c25b8a39094e19440af408b801e2e6c01d80831eb626040458094822718045bd40f58abe2dea04ac095097a243204cc2ef18b102561668709193a3b1a045c44f12060b343788ec6807700ec00784df1736032201dc0830076116c106819b142605b201dc4df0076) (q (ReplayFast.packedGroup 6 0x1cc11d848f1e7e0fda039ca1f1eda19d46408a7d08ce29e202ccd37009604441ea83ab07660e54039873d0862094c025811107aa0eac1d983951a6e035c3e88a1f03ba16c42be80d500b214e474a8e3f015204e206bcd3707aa10c4025811107660e542fd87c1014a07742d8857d01aa016421080d68bf70964218c04b07aa0eac1d983951a6e10c453187e9012e17ec2f68d20886334dc02583d507661cf41ca85fb0bda10c44d645fb82223a0a039cc010fee2abc53a82f5012e3c0a025c14b00e6276469b814b00e6300413383d5076634dc052873d19b6341c6818d051822046c08f804a80e717ec4c8847300e60f54284804f0bf6109c69b826707560ecc052879d0e9e04343b1884b012e33423cec14709aa1afa3a7c74f13f11d963b28d108bf7013c69b8930829710a469b8a130846050c1ea83b30a2e144c239899d0bf6194405182830346052c432876f18823c220a5c63d13f230dc08b88d705221a340a58cec8bf70f54289899d08060f9474a821c8b6b1cf409c42f985f217ea0b8c1710b6a3352319c0130c651e5e0528ac518ba33e23c8c9f900751e1e7db8889022e24223c1c111005514162828e0d1d8d1b0e2d585e503b2124c7c2463d92d640f414e8291185516f66128d5d052a358a210c42908421486015899c891306044f844218222057421480c9084626644ce8f3b0c7216ac63b81dc865b138c76084bf148d0bde105874c830711cc0c18dd2815f01ec057415d86fe0572127cd69189e362c6e48ddb029a424a0b6c871069222020aec2b30482093c22b84031eb6048c5cd852d08e205b423982b5011a115c214826b040600a40ae874d133909ae106819e847f2914526845f149105762118b0c813b057432584db013907d601c803311d9027e1da8fff0fe502761f7809d013e10bc0cd413f890e09aa04fc09f09be082c361809d04a607d427e813e83eb10842258482827f12e404f84590c79027604f821108b202741da84b916a20cb204fc15d07de241c04e809f07de04fc27a81f5074203a443e41f589060bdc5a9413fa02a16f204fc15d07de241c5f1409d81b204fc18f84b902ba137c1f7809d0416079c04f832504a602241da862704d608fc5118a2f202a3bcc429409d813a12e4244413f82ba192c1da83ef09be148419384a9027e066c5978128827f0ed419382fd013e082c0fa813f1be9148626f831d01d2279a244c19b0912121c290464b829200a2210d097196105760ae84fb165e08c20aec3e908ce2fb42e683ef09be3c5c210815d064a114423385cd1e2e192c27d89e701b22ba20aec45108ce173478b864b07de2fb41da832d1c4a2fb423384fb0b9a3c5c228864b076a0cb431284df02ba2e24574464b8946192a210c3b51f5238fc21084a314320c9c3128bac8ef331346298381183d1dde55a8963026e21ea3b6c76d151e2a623bac52d019100066c18c471b6632f40008dba87c30e6c1f04773822e3d423b8c24b050110be312842e887b0fa421e818302510b7e2148a2684f315842e3833705be09e474c4103a01a040a3b6ca8f15511d3e3a7876d0ee2052c61b8335182d1dc6615833518291db65f48151029e2faa3b5c0bd155602ec666474f8e9e0cd46898d1918311d966428c968ebf20ac41f46a78d4e08720e9c1d312f11d6610e84eb0b011d3e61b8d5c8e4304dc0568ccc8e3f160c142471b983e35341498d4a8e2333045ff82931989010e01e804318951c263cb8c528de30dcc5d480ed014a1cf467c41f5894607d2370cd8705be363a364c7bd13c900ee42a888d10e23104364803a83031f0446781bb03011b7e36f8df8855f0eec15746df94220a4c14c8df087cf116c1f3812308051b4e20c8bc48aeb17242ba45fb877217ea363c4d51da91aee37080a50e7a019c64f86ba8d8b0bec27e84b91f2e3f3a35fc143201a3ada35ece5301a91abe3fe809714f91ab604b88648d1b237c04b87828ce711347a946659d5a3b9445d465595da181483c45c589e620fa2dec11d102916d60038bfd02f2339a2d3c4f316e5168608e811b0d7d160e20c8a308af30dac73241f5896207d22afc35d17dd15761d28d3e8aa7096c59a8c80892b0d0c24a454989e626ba2a1c4f30b89125617984cb092914ee1aa84c504ee0ef472a453385d227b2278c2610a85126e2268f86888313ec3a7408380be020a126c24d088112262438ba686af0d5c5ed448780363c020a4c1e309be0fbc0a483be886f0fbc1dfc12903350b863a28d2315110b6e103827c857b111483f42af877a1f5210bc4c30a7606da0f1c1b703c304447dd41b7833603bc0f0802b0d8e0abc10b81e3036e33fc15e41e383c200ac278861503c62ab215ec1b71e2607840158b9b15310abe0f0802b0d8e00ac0f084fb042e06dc3d382bd09823b1c27b8487011e0b6c3a081e389b2078401581e3055d0b6e7898754857b121c0478736842f10dc0cd802b03c2085c15e82db093600ac0cd81e100520dfc3aa42db80520dfc4ba42bd805607840cd802906fe2a6210bc43707523c4c0dbc02b03c206dc10b8b9b13b5085e24482db005607843d389b5057a0b8410b855c85c300ac0f08e12857b0efc5ca89c0842f085c25e84e30c8215bc31b85ef0c7216ac2bc865d03c200ac34685031916154c04783391dce03540ee82e1057a1522244c1e10336) (ReplayFast.packedGroup 6 0xc601980f9002a3e5c0a584290306032406f8423168e00c414380eb06e6082c0c28ba9009d005601980151a9d060e234815d0cd5052e1bf83e301f200cc01c8035006200542148423050e03240a583d307a20cbc00c803b0d762ea439e8b16829700cc21480c902220054211828701d606140c188548067005407c84290026037c21183e3050e115c0158403028600cc132814b169e03245d483730f21052e25b83e308ae100c6e78df701f20994214802b002a0dfc064821304561bc200ac0df01f204941f18457080600cc01584290346320c5d58eed002a2a740a583d303ed052e07c812501be115c1f1802b1dda10a423f8373029507de5d48b4c8033233c3e0805b143e115c00c81f683830ea46ad41838a02122207cc0f9030611c4210866a8307060c06f845708fe11745a789910852108c0dfc99d065a18dc70a899f1faa264a0c1c183096e37dc2108b92830710a429040f981f210a406f842307c60a1c22b818308e203ac1b9818508060c6c76d83e308ae100c0158469084618ac5a5820b0e12349c40e418588020bda0c1c0df08ae3abc07cc0df08ae03e407fc3d1009611fa07cc3e3096e11ac1ea84711ba603e44fa838f172a0c0c07f8bd681f311c43358dd307c6115c6e782b1080606247a440df81be071423980f91f02374a07cd095038a3d241f184fb08ae12dc07c8bd7076218d206fd09507c6115c27d80df08e6374c07c8403048209a45748185038d03e62398dd303063baa06fc013212a12dc2398a6d1ba606146fb83e308ae0ac47128f490306100a00cc0110032194c5eb40dd93ba21c413b885481633f14400811d104502a67ba888b022e242a040c7fd0fee1e647af876e80ef1e1c5ae402f8b4200ba03ac3410b4d01be09b800a80c72e9411e8cb5051e380c28f8e04809b2cf462a402f8db6045c3654021876606da005c0631b1600bc1408015009a36140058d8916ee2de416280211965018e0058d89170a01362cd802f805e338c68d807b001636246c382d90e26018c6c28b87009a363a031cd1b0f52362c6c38063196630cc0058d890e2603e40e08d8c80c7346c3d48d8b16ee2de4314865080432c9c177806316862312005c00b01f2362c0588d1b00de1c4c0108d851866418c29f85611d32363a037c02f19c601ec68d404d9d320cdc2b585cf0c5900860108cb3015203e400540218066018c322824116f209a46d28b7e8017363c0108cb31b1a0a9c5bb8b791866002c02680751b1635ec2ac81c31b0e0a5403780df01ba11ea037c331005e338c3898651036e36141878369046901366198077001500866c6802f19c61c4c619806f0ab2361c14a80211a8a03342a0808100ca3612005cd8d1b1200bc6718c3300461c4c00585471b15002e619800b1b1a00bc67180230e26361414d804d0a7e171c11a80b0801730cc1248d530e2611f42388d7b1a4e364403a81ab001615142ca852f037e32cc0b78644849300bc01c8401018e099c31282ff01f20ca2063c2ef0762099a058c5591b0d02a66c58713186602a4010853f058236242ac8d871b1e1c4c13c8d1a8153362c3b18a1c810300bc67180cd00fa14fc11980c680cb0de4712402f8162361c14080b11b0e0204032802f0786092405580a8816309cc68d86e100ca36340408d85051a1c4c19a862d0ace172a040c59b1b0e01946c68c33052a0194619802f0ca232cc2cd8d871b1a1c4c010853f0ac2346c6a28335016101960328d8b0be6361419285f31b0a00bc3288a9d0f4232ca032c3d3078500be5bc8b7707860204659802f00c902060408d8501960f0c6a28d1b0e261e741e98d8f1b1a32442b18e911f5e0de41c08e251b111e763ce8d8b18661c4c29f82c1004236242ac8a1c8f3b08cc0624081810236341e182c907a6362a040cd1b01020cd46c382c50ab23622040c0cb0e261ebc2e5879d1b0e0b146c48e3f06f202046a247af8e26159e2b380b11a891e7611a8d8e8b1f163c2b443c38f3a0f0c50b8d8c8f3b0f0c1b74719885611f43ce43c38e260bbc6c587af1b1a1ec438c82ef1b161ebc6c683c31b1d1ec614e8c328a8f0b541e185468f5f0bbc6c583251b0a17ce164838319650da62f9836883830a5419a81c100411c4e6198a290e2603e46c54085814a028404283268e2730cc389838319c602dc68d47138e2636142cd8d1b0f53363c1728d87143a0cdc4c847638ab21d8a061c56d01851e8616082411b111e762008d268ec70b046c44713859232ca182ce7b0ca60c1235ec7b1005519d680a88348bf713b46d6457d8742323229ac343193510c6108846a87ef11ac54d851885970e8c04786bd16d108ee2ea8534833f37844238d348273024c6538ba08257233476240599b3636bc0a78c6e809f14046eb8cc7158e1d8c1658dfc80970f541d9804b036e182402780590256067c00381391a0a0b24686419f87aa0ecc69b80a48273012c26f8d37175104ae1ea83b3009606dc69b8072809f0f541d9804b036e34dc02740599a6e0f541d980d680970f541d98d370096013c02c80d79d261ed4047871280b3012c02c8d3707aa144c1d9851701ad013e039804e81af10a423982671d9e121c094819f1d9604ac65d813880e71004133404f809e14e202ccd3700b20fbc600804b02220f541d983950e7a01ca06ac799012e252a039c44b160a))) (q (q (ReplayFast.packedGroup 6 0x81437b86f90b321bd2102c6f902421bfc1ba87050056044402389230c7217dc2d581dd03ae02242468aef0df60afc07041218e0a1be40908205008e0dd437c89230c7204843dd86fb15de02240d58d54840b130404f8d290df6138c83686390da23b24355839d1ef1048637c84c10dee1c5427286390bca04820fbc3d903da046c5b741cd888e12f427a8236810b021419741c383fe079a0c8c6f50386109c36e86c10b421b5c1f78129084e0a1c13b819109da359a0c8c4cb04ee18f46bb8c2b08fa0a6c04c8c8f0262183c2cb819081ff0f3c07f41c3896a0fbc0e183b106d6073413883d709520c9c7d286c1090e046c28e41cd87620fbc1b58427096a116437a8ea7090a1c7c25184a9095a12c417e84ef16120804360811b039a11f423882b1087607dc64c8085002607f20fbc3ef0c4a10bc3288a50839b12d431e842f0eb1070e25a81c304e20fbc37a825b04ce153a0e1c6c10dea1bdc355825d074e025c0dfc11b03ba119411d85b0835f405436041ab82361b020d1c44b07422a7a0cfc611023641d201bc037083202847d283fb20b106661b584a909fa02ac71280f0832b28cc1cd8832831f13ec597400d801a217c4d2842710c2154c416400d8afa109c4168a37008e003432a888a801b003413d86ca801b0ef477c825d0bca14ec302800d0d99061612c8532810708440414115888a0452067c08f0746033a0aec2871b95055e238852682a710a44cb414b8222141209ac9970dca24f400089370852032449d8789011e1e0c5434133a09e25b207cc40105ad02be0018e0b08e9029e2258af480f712dc5fa407995923f0c575405d822206da023c835030a274402e901f132a06544e684bf09c218dc2f7863f0b7616dc2c886390bca029c2be89a50d121a2c4d98cf104ee14d47248b1904aa097c03d8047015e05541518157034e04cc16a8078815f01ec344868b009202bc2b18531039a3c52023c277026e133c0aa8153081e06ac171804707be1622053c111014e00ac07c405d814e06144e88783132a20d40c289d102ba063c0ca89cd097e138431f85910296055c024804702a604d431b85ef0c7216ac0eb81dd0922124c25f81df0d1626cc13b8e6700ba2f4a0a5c199030a27444ca883502ba06544e684bf09c218fc2dd86390b56067c0eb8491091a052c3d2818513a226540ae8195139a12fc270863f0b6e26cc6fe827705460b1c150419f9d92061406480a6833306144e88995106a05740c78195139a12fc27086390b56029c45881dd033206ec4c186fd011e2ca43d2414b829e052c2074199897e138431c85ab11623f64249849103ba18dc2f7863f0b7616440ef868b02a6055c09a8049008e26cc13b8e670816017619e82e300b9065621180a6831f06144e8815d014e247c26184e10c7216ac573802a830b10a4053415d814e3fb407cc42913a1033608d81bb151a1c5a053c835014e247c4ca80df1395029e07c80cd13a226544e5825b089620d408d83f90c2e172421389cd014e399419f86fd00920a840a5c2771365029e225825b13a6046c1fc85a509e6260c2b89083110613f405340f9973603e2053c11b07f218642c985b303ba1bf4024809302ae26940dd83b5014d03e64ca89cb123e20d406fc25b0896046c71c81ec819b272c2258674814f2bf445840a3934a15f4209409f8a56128c76d40638bf2403a030cf411f49012e107809e80670e9477c8ee5190100c621480c88033108c15c8a13028500560e58494801f09642d64001803210a410580010802003c1e88015076618241d582b50575006600783d108ae0f3c025847f00020ecc30483b108020ff421480150f3608bc052852d0f2e00c400c873d1e2100c61d8839502fa0b3c469400f81d600c40198015001e0ad2019c001006211c41e98401084610a400a82870066149c26c820300521dec4ce40338062108c143800107a61004214820b0ef60e4400a8423085226444ce8ad3037e267c4e789651326266c28f82188063108c22b803308fe00c4214800100c212dc27c819502ba082c0008401057501860008457080210a400a84b700c6421c7ad806100db082c15d406388ae00cc23f8423006100ce0008401038600cc57f818f038d00ce2a78555059212aa000c4290001003e1e883011db500060198ee9000211f40194001801e00cc03181c7000212dc03187750a5a115c0f3851915d20f3c01080a50e7a1e5c13f8cfd0eb61cba000c52d08ae108c00a851703260f54143802b13ba320c000903f1dea029c0368991047e067a036c7110e3603347404001828e06bc127804d109a36cc149800080c711cc019400f801e0fec019822d00c607140768457096e079c28c8ae9079e008432880a30e7a006467c8cf7053a303a007c033045a018c25b845717ca07140768423002a100c77a84a707ca01b457482b700ce003c05285b480c712dc22b8be507a20fda027cdfb1ad900ce07580330eea115c019847f0056108c00a84b70a5a082c0278651080618040a381af1a4e2fec367404f87a6082c0f38e2904260a1c0cc8e971a4e07cc438889510561d92019c02b08462774018845d002a2e6c102852b09463b6c20d800b1a4e1ddc4488871086620a2018c46f002b00cc07c80151f2e00e42148183019200d42118287006211c41e9866b08422ea40318c5d1a11) (ReplayFast.packedGroup 6 0x30ec05c8c168297023c3c6404f932202c402580071cca052c0ae8419050a18cc0a2804f026e25441b18c7f0ada08bc2d58da913f1013e4c884b5009e14dc275803682bb0124609836312a204dc0a38c0a82972644024804b02960294609835d1341052e0588e650296057444e811703ba00042d78f8f12a505761d88e650316255c0cc81dd0b5e16946d5815c83330ec4732811b02bb254c0cc8c4282970ec4058814b1d4209a20a5c1cb1322012409b8db50002016a058c9911cca02c44aa404b9cca012c2138955132202c621480df1529018612489f880b7046c0a5404b880a02c416e80071cca3a844c8820f096a05747278afd00b6099c02584eb00c10576732801b028a0ed41d98a1702ba0616214826682bb0874214847d090e27e2058c4051d42264414280b1075e10a4003840513223a8414280b1076a0ecc50b8e65096a29a410e84eb08fa1afc0278647026e318c12d89528163083c25a8e4f15fa016c1338fa50095016e313821c800f02c427784a31a7a38b47328429042605740038a1706562b245e685f108320a140a38d2704be11f45118896800f001c109811b085202c40c284ef093e128c07680ab00b602940948cd882bb001c109811b085202c40c284ef093e128c69e8e2d02ba03b4055805b014a04a466f415d823605745018cf91ad62b247678b2a842702c469e882d02bb0a1c3bd40078852001c69e8997042621ac360827706a20572109c429132e001c277849f1a7a084c02d82870441084e21489971c5a3994109895312ea1bb44b383bd06a23772109c213000d02c621480b1132e34f4141800704fa088609482210e6e21ac80b88e6844304a413b8c65005e359a058c27d1a7a0a0c7328221000e0f641f7825309de12ec09480b107ea183c2cb827284f319cc44c4273922e206c48d863d04ee11f42078bd5185509a610685de8443072c00383d904a606140ec84650b5e16941f883f502220fbc277849f102208342ef8bab14d21942027c8bd144a0a6c14a8d92800f10a427784a3000e09a413981851a7a38b4732804f02de04a41108977159a02a40e5844d16be38ba110c4f302de19cc4b78885044204ba139c395064e15f2027cd3d009e09f4409404f800e011c139811b1a7a38b413c82a1069a1d5c139811b030a355432d82a1098e09f4094804e854334f44db42799ad63b3c0c28cf9006a09a427784a317a109ce0038d3d1c5a2af454a8acd077a377454a8abd0692265a134c007030a34f4732825304fa10a4139812904d2241447488cb1026046c1a48d6a84d310a412981851a7a3994134827d085204a47328d3d030a001c1298273022e38ec4cb8d6b06922a52134c82504d22212139c969157a23f4134c1cb023a33ca12fc3c31ada0534629400789de128c00383b101da10a4242400789de127c003805b896a2c2422c81c501fd001e07680a5030a34f4033827f000e1adc02d86dc8443112c2278429120906161108185011234f4214827f0d9a1c7406f8750844306140448d3d1cca051c005813704fe1b02109cd3d1cca04dc105c14700150616214808909de128c69e8e65030a162c023827f0dde1ba410586ec830b10a47328185128a24cc69e8947127e154c4d280ed04261e2a0c2c4291cca024c13386e9012e10a41108d3d1c5a399412f89390f2a03b40c2804684bf025c12f8789026a03b41ec8665126d097e04b825f0f2603b40c2896684bf0d0c12e8dc2844313bc04484a31a7a38b4732895b12ee10a449e8975044200cc4a642218b16154c02342139cca023c04b86e6815f399421381c5015e27e20d8cc1d18e60cdc63441618b060a020a5c11711cd045622589de805b422411084f5005a111c0a580e9036d00b638a908902c20cfc0168ac904a62bbc04481151de61ce44c8411586a60812016c39b04be107c13482731672138c31c86111b5600b419f83950c6e0454310821306a61a6483681b0842718446d5802d0c42084c33081b1839e0b0c0d8427395120d4c3a242698736412212fd08902c3000470940b5937e097c5068639016a09a45c8844902c109a647288ee84bf3f3447c830d13c509561dc87ea816b0abc1de83bb055602d45444249829e1dac12480b91bd9053e6068a7302a2053c66942498ed62f7a120ce27189d08fe693874d105908f602488748273097409c423b81262bd211bc44b04c20fe430c85b303ae12342ae423588b204a210cc3490a8508160d784290dfe1b04102804704321c1c116c4f30345081637a81af096a081400086ff04b608b41ca83a507520e6c37b86ab0df610c458786d1011238ea116c6f500021bfc12d82190e0e13cc0d7849b03210816381820500021bfa102c2190e0e06bc12d8f4d15f60e941d4839b0c1e1bdc35586fb0b460bec358820484333b340d7420b8aa61bd2102c4270e0106be37c81210e0e1c1410286410bb206bc000804721120ef472d86f4835f1bfc10581af0e05084e82a86c0835f1c1422281ae84171bfc10584fb08a2084c26d82190451084e22884fb0dfe081431c86110e02084c36882198df21c140f1831720c21bda109ced30d81082e10286371c2a1be409087070e0a192c37181e3029213ec37983170896149437b80470972027413887011ede1b42102c1210e0e3b04382412182421bfc0008705008e1be449186390bca)) (q (ReplayFast.packedGroup 6 0x423a034c20704fd00ee000842901fa00de050842308522c4c015828308ae10441328069000213e425b83250c6600dc0a184d90e7600ec10390708143060c05083ad05f60e347a48fa0814314ac22b84110002060c050842309a20a1c4df81a9133a00040d7c3750a7106a601681b48143000422b81c316f610a40d785270946104432980a1035106be0d781c38942149a0dac13b034906be0008457177e10a429384a303530dd419541a5993a2d4a0ccc02b1a9e32720cbc1590c7215cc7898a6e82b3065c0cc800109c613047608a9902b221ca0cbc19709cd066684484e6832f136433d802c831b04a40db40418a0a12042468eaa80130024020417f80123af20bdc0091d0d059e0048e8882c737042008d68829711341f9414189da1d32096cb9b040104860018b2c820b13b463440e786d6000a069c35106c62a0a068c049054a067c2e840cf8002270205cc7a30172268a05fc4e30c721e8c84e89c48173025c0ee841f1d5101e609b86a502362a82037c0930d85018e21c8b9b08dd015e73d8c3880ab27743bb81330772014e4ac806f10e1014651a8a4905f228ea004c00900a218e427184c10d09014600480b9097217dc2d5806309f6014c02b80510ce201540eb8f55039219e47dd86850d1e0f8c0158eed02460bfc25984d90d2e0e2c3438067880201e202ac009022200ac347811b0cd901462ce800900a201545d980670f061a3a05cc0090d0639c400484df035d019e028805502fd018e349806700121964311863b00c5019e02b805500ce18e431080b90d221a4c1ee8447086902e6211868e80cf0024031c02d09cd002600486971d9a1a52004c0630012199c068857f0c1a1a14691865e80c713cc34a80090cce011c000868f0d02109c580869080131a5403180670011007e7878d5a801319fc004867100a2015433681bb022e05ec75f40098012086c00481a50172007c72c80b90012014c0288ca91956329428f86850d460ee43504009801202fc1d78afc817f002410884b500a6015c02a80e7017e0ed48308441031a0ad46a340bf8afa1a0c343805300ae13dc2eb838880cf0ecc033800915f9019e033865f017e1a141a88680817f109c340868500a61a4414382771aa1019e1b586830cbe19c4000805100aa024c2cf868e80c7018c34a800306d61a0c001833f00ce03b43334067874e019c2bd8e510bce025c656406780a60144069406380ce011c031866300ce011c031869f00ae0b4c34d40638d0e197c0b3805700a6018c7048387000601441b7869d08222e6c05f866880c7014c2ff857f019e1a14001805700c60dbc33c866703862322033c0670d2902fe165867c80cf02fc08284b5000613b4228809100a601440338ca2820b000c276827c817f02fc023805700aa199c34983a315be039e214868e817f12d4107816717b102e61d784fd15f902c605c80b1029227ac05f80e18742011a05fc047089602e4058814909be03845c8898d122a04841049032817305244bf80b18162192c27d81e320da02e408288ac8173112c83680470742248c1a586410c8617642e180b90cf219dc1e682e705d6405411281a9044d02e602383a10896052402384df041206bc0568b31166d02c62be844b0906098480a882e815f33ac69280b7187d013e027812c80c3080c15d404f803611541f6816319c9012e22c81c504d5005e7ca812c8023267432e899e800f004400b8ada8007109c214806104ce013c177804f00c2285c2ab80bf1cca12d400380031d9e04a424380b116560a2402c821d0dea084c3018197180e0b246314007800e13ac025804f00c2285c2ab80bf1cca12d405780b9043a092c14240b9942e15f437a89970236345c6b98c2f015a074c05b827880c3039c03080b9027f00e4200813e817310a4027806101721b4c1b285f10c120bbc15881b48173001c030804f096a1bd421485f1065e0cac28484eb09620bbc3534061840a001c05f8e65028202e403041418c6610640a040d78fae0ef412a404f800e013c1d8804b096a0f540cc822b0c4d02e62138146809f03b42138287014a02fc0258e65009e17f47a380b901ae286c6d0893881af01241a88c1281733d1c2fe86f50dde1cac0e5825906862d62027c2050096001c05c8221096a08ac714804f000e029405f8e65049102e600380a5017e399405c8651043a035c1178609029502e600380a5017e012c73280b91ffa051411a86f504ee01cc1178098846b001c05f807300c102e600380a5017e399411a80b90493051c03040b9800e029405f804b1cca000c10e80b90e4208bc4998347042508d610e86f4817302e42fe8137015a347464a82c91a3d08862ab850b066a1542109c6f501ae180c6094199800a155c199850a828302fc02580071cca08bc0a082810e9d02fe02586c103321b040258e65042602fc40d421381ce1d820ccc3511059065e0cb860a8097012c360819910b2399440f81cb13220e94049825906ba2d620ccc199076a083c0258e65103e072c25a846b10de3a8457e8e4f10163d7443541999322012c214886b1cca207c213886d0d821d9c0478b670b5e1694640415d96d635fa0a7c2590abd012e213804a80c308bc030414b828e053a05cc6a9011e024c3c540b1838a04a2027c3ff0469012e10289910162012c7328049009e052c09b8e65028e) (ReplayFast.packedGroup 6 0x1ec5138c0104ce09dc6c98bc91be6101c019801480d3134401d809f04a2135c4ee84d912b22a5c0348870802b25cc00a8a9680a7035c26884d90116021c0298973011a046c4144053807613e424b827109a21364045809f09ae27740438053156e094403d84cd0b522f8404040d789a2136404584d713ba021c029803b013e2adc12887871c36023626884d9011600ec04f903700f625642098204811700640144087800200ea03dc03b000200ec04f84d109b2135c03d89dd04a2252c53a806910c901ee01d809f09b212ec24b80190052021c27286390c7616ac045894514ba3d5403d8d3a8117136400c84bb010e139431c80290076135c24b81e3076610c45138c35151a0d7c46d408789b20064014803b092e021c0f183b3086241b4469408789b20064014803b013e125c7b0894514ba13dc47d900300f7044461a8021086206da01dc03b09b20064470405387b20f74567403b8076014c0c184d109ae277426c894b10ca04dc25d801d14fa237c1ee8fcb0b5e295c0ba40538076134426b89dd09b212ec0c1801d124e01544dd81cb1a020bcc45c89e1033a3f2a01dc03b09a2276201dc05300f6134443288710076134426b89dd07b203ca03dc4d109ae277422581f680d338ac27f81f680a7134426b89dd07b200ec26c894b01e6256201dc4d11d6900de01d86c080330d3c008834f00020d3c015805300322cec73d8c75006e108c5cd813b137e095c04a81a4806f00dc1a7405397360d3c01583fd069e00ac02983ff0821014e00c834f0056194c02984b709f2040c1828b7480a70d3c000834f030612ec016834f00a615f400c813b0332195a031c14900ba00b4030cd2d12410066030801909be11b4215406180c200645cd81490626027c2958497097600b403481b71f360444031865680d30ebc6ac406391f6111c4b8406180322e6c0a48529157e00644838b9b02920c4c04f802d0916195a00cc4b7005600641ff80908033018404f84df06e2018403d801900d200aa00cc06100f6027c00c806280f7027c80f4063830605ac031406982223f02031c57d030e0c3435c4061875a01ec01b4057875a0bec02b405f81ae1f5c15787de809b06f40ee401d807e012c008801d07fa048c0928111000212dc026802902b2136431c85ab008e017c4cd89b903ae0ba40e48a4316fa271202fc04b0022013401481590c7216ac00e8111000200fc26c83fd0246049425b805f1fba2df202fc883088e0102026c03f009610a40268157011a278400080471a0226744d689c7088e0bd41aa8b1a809b0004214804b1f3e340402389e1133a26ec22382e906921872025c183007f0094214801d080204442118001007e27744ce89e50096181430385ab0bba075c24989bb21160d24733404b85d241e41e4833f06aa271c56489ac807f0004018802508463eac32085d9210600fc4c88ae3133d00fe1b09078804b0004023401d8852108c000802b003a009410887b30192284c02a8eb506da050c04589f8804b000400880ee803b10a400882030846051c000802b0852108c00e800b02660094848828305de03746e440258016277409b871912760ba4120401d884610a401589dd002200041f7816f07ce2dec0a283e50406002c177805f003a2c3469c874d009a0094127401d88460f9c0a28b7b07ca10a4008820300960004015801d05de017c00589dd08b600fc23f81931e0e3fe40308137127603547884061905a1dbc3568f10807f108c1f3814516f60f94214801104060004177803f00bf11cc74a823e807f10a4211802b00222dec10184a1095e129c01f84b70b0201a200ec04b08520f9c5bd83e504222c1c02f80e3010e0072025c3e7007e294423e8b7b07ca10a400882b300c10046000845b096e08340e2816d003210a42118031009611fc1fb83b701f20dd4369828908ba0dd429c88970021012e00082ee80330234025845b01660714000816905de11fc211801900c63a741c9416d973605a621482da82af3b24028410f842a184a07ec4f70c6101fe0e5857d0fba1abc55c868c80ab15f4416886510e2424406e829e80a3015421480530306115c0008423050e01fc07e86c502ae11fc22e81af13260e6c02840fd88ae00dc03f84290002100c25689e701dd01fe0c180370852015402980fd0c8a108c1438b131eb600040158fe313ba094c03f81311696043c0b88ae102d205b20b8cfe311d6240448784f5074215d4500416995c22fe42f58295037632e46ce81771ab9043e280882d13e2233c51d81bb210a0e842c7407f8056094c0878501105a27c44678d270376045c1018d5f030201fc3a5410f821e23ac4388a05022e06ec2de410f84ee0264448881711020e8450084f50ba6356a07ec429014300041ba4055806e071a028c9910a02233467f805113b9014e0c184a31eb6300c0c180371eb6135c14384d909a2080c01484a30002028426b84d113ba136422e814700a2014c005827700aa3732050c287040600a400080690802279c2c282ef00c101a64ee80691b8e3754204820a80d32774545874b108209dc6b38c4b029a082a028c99114920f74028403b82e220043ae880b1986203a01bc0a104ca060c27c84b7084610a41fd8b13006e128c2588169021e2e6c0a34037885202841fd8205006e098c13284f9096e00ec190806909b2)))) (q (q (ReplayFast.packedGroup 6 0x10a4052808f0172216c43b835d01c709741338d04818304342148a088173017c056836b014a0bb4276842d181e2cfc2cd8e80815b03043f080ad0ed210a43f180b9045a2722060c0b9139213cc056842901821cfc3a081a30d81030602380ad0102021c419808f0236409463f40b99d9a02b2006c429001a21a2056c047138e02b405c80f902b219042ec89bf13620d2c1bf8efb139102e60568183139226fc0438361141e19042ec8efb136102b602f802902b218e4056801d173627247e689bf0ae6017c01481590c72030405c8a1511e9030622387e681730e8c76840ad80be00a40ac86390f4604ec4e282bd1381017e06080e3015a017c4e381590c761f8400c89c909e602e40e088ee81c702e402f89c70032272400088af017f3f1c4e040b980be271c07181b7022200644e484bd017e091c05c40e381821f84089805f138e004455280191392038c07287348227009c10680c100be271c00c89c90cba117422c80110f36001471487e1154a21d439f80e5811e3c12060c0c1015a017c4e381590c7200644e484f301ca0ef40088ca11509039606080ad00be271c0ac86410bb200644e4865d08ba1e6c172902d079503061e080ad00be271c0ac86410bb200644e480c1039a0392060c05f138e03046a781b6818322bc1e080ad00be271c0ac86410bb200644e48fc703de2b8c54240818852270202fc05f0182020202fc0c1015a07fc00180870852109c5cd805f0e7e1ccc3a185530e81017e02f89c9010e023c089876d01c6012408d8c0f0be2309a089c08719f60c8c192871f1b8a314c1478dcc80bf021c02f87690d66012462940c1815a021c001836b03fe20cc10280a500920bb460740ad818202b407cc1e3042e257a056c0c1015a2abc056896310f6037c4c940c1818202b400087f1002223dc4b18565157604bc43d40c1803227240db8111002223ec00089bf12ba227c8189098815b000c060836b010e0cfc056894f0faa293c0e584291e36097454240ad8006030419f80ad01f21acc37581cb0852076c3a0811d032103e60568003010e0cfc07c842912be2084086c11b027103e621480f8815b000c060836b010e0cfc3e389410e4a0df40568b690b62043442d40f981260bcc78e8da10b621cc42ea8a20818303e40608102821b15bc41341039d9a272207cc087129e2a0c3ea873316d2023c2d8856f18fe21a2060c0f909e60304081808f0ed210a40d187e282071b04279842903461d02060c08701821bac1de8003067e2d9c2d885d91cb503060438003067e040c3c780ad16ce16c42b780c100921da2081ccc3123903e60438003067e1f844ae873f011e2da405685b10ade08f406040f388522a12072c7e705c22a9a071d06510e901de013846b138901b614b8086804f12dc25c80e3010e41f4013826706ae0a6c14a8bc6804f009c83e80e300ee12dc25c8267179e04f46308b82804f41f40438027096e12e45ce826700d9038e25a84b901c601de25a84b9175101b60138ae505362e5a013c06d00ee12dc25a84b9004e04a456e878711a6038e1b98af680db11f40728559096e12d425c80270252038c13381730f0e066c03640e5810e12dc25c847d01ca099c71e40e588fa021c25b84b9052609ba03bc4b702de04a403b40e3896e12d421584b901c62db4072841d04da2e045e5814d0219039604384b709721262071c087096a12e41498299053a038c1b98bda81c712d425c90aa80ef41f40b78b4100ee021c5ae8bb106b608e206ec511158101de25b84b5025201da045c4ed03cd021e043808b1331021e2138086811720b40438429132e022c2808c5e81af3a340bf408b81c6035c045839b1325022e06e83950116021c27e861f04223c6206ec2df010d035e06e8b9b01ad037606b80e311a2077c06e40d781c6021c06b82df1279038e0718503010e10a44cb88a9105a3cdc08d860f0c3238542d185b303ba31dc04383950a0612d457e843109fa266c4c9837b1e9d038e06b80dd810e10a44cb882d1da618642d9811902de0e5404581dd0252245c2e0897b03fe2d8430f820f18ed035e416808702a6140c0fb408b8a2a144c28380870116035c41684430a022a7a06bc3a5010e2e7c4c7847716c902361d2823a81173f6c4cb4087933a27ec0008b9f133a022c06b808d0a02021c0958158810f267404585010052087c04384c301c9035e046801d132d02364ce808b0c96056431c83ef0a0228bc5cf8572811726744fd899d0a02022c0ac863b011a060c00080c90f72356a046c01d1151022e4ce83ef03061af409a4087826a0064495408186de000a03dc42914a501a65cd808a802b0054295406182b218e42be857309fe0102029c3130ae500ee5cd803a809b06dc08881590c7216ac026403b802a19ec0454015802a01ec01d809f09b2135c043806106b60d144c989b709ee0e640298d3f068a239c4a9844f2005014e00a807b00c20d1404380530076125c47181e313690186043801500a600ec26c849700d2238c0f181b702220182034c087002a00ec04f84d9010202340348d2d1145023626c803b013e0054040844b00d10206043801500f600ec25d83a5200e027c0408ab10226195a040c11d1a563cba034c9251a5a18ba00ac03b0002134401d809f206e135c0298451094211a421d8b0d09b22fc4705806913ba) (q (ReplayFast.packedGroup 6 0x9c5e040f3804e2f92072c02717b1037e013810a81a7009c13840d1804e11aa067c0270c9d03060138f90817f009c08440b9804e4162056c0271c690206013863480f3009c1214073804e38a2031c0270a3100fe01384b2806b003c01a802b00e6003c211802b006a005401f8e7b0512137c000808706da081c3bd4035801e115c26f8087006a0144211806307c600ac73d828900f22efc2f08eeb020212946724079880239ec5758077040e1d3203bc47110ad018e016800f000200d426f8051019200ac02b8fcd137e069201ac01d001f0084225802100c6003c7608643006a043c80a881a80c7008422580210162027c002808704b60e6c241404f99c20012007c00f004200d40be84e70c722ef401380b103c600a427d8a8d04e2079201ac021010e003c01a8f89125a013a01ac0270042078c00780350161013e270844b0c72184412d880507f100860078021130900d647180288043248402780350042085c76488b2809f021c38684c309ca18e42d58fcb106d00d64ed8921006a021c45982150396088c36083671e4500d601a803b842e248201ac021001e063c0144021801e021c76b8015004200d43768f631de21c3a01ac0150032190c2e1803512fa2e344a24035802a006431c83a500dd008600a89750eaa2dc453b4019941a0682007c3bf0292021c0078021036e044400c836111f6259a00cc1b7022200640a480351a5a25d201ac1b70222052450686390b5600d45db8f5512ce251417480b313e6001201ac1b7022234b43c94021801e052401a808700322b0c70886410bb218e42f284df0042057a01ac00f0292137c1038f2903ce2cbc50686371c2a137c043826706ee370c006812680433e640438755029e29dc1ba8ea70ed9003e0768063004e08340a48019010e1154123844117ca00840028111006a12f40078e730f95003e013820d0882008408882470292021c00788fb128900d63fc8a77001f0d6c007400d804e083c0e2845903d22f64002c03b085200d40028a09000a00d44228005006a1c2c0438049001a24bc01d8079084e282a01ac0351d9a00ea01ac00d009e021c01a895d00ee2a9406f8874806b0204056803b0006272404382e90742013c1b780351d4223242218218815b03cc01d4081810e0ba4040803b00060cfc12d80d110d2021c174803b00060cfc040825b01a2272400683bd1cb6181430386110bba208404380810676123c5cc4081809e00ec001833f001a021c375873f03961b0403b87411d9a046c39a8d0f0c0a396a027c0ed006900ce3a68086801b00ec214803b001a27044198ecd0236112c56c8033134615e444183f28067013c04380331361013e01d8427138500360028087007621143858081140e0d8c00680c112f9003604380050e1602045038363009e003401a83b5000a2114043870b0092282c01d89ff04ee13b4051cc6901070a141418b248103001442280870e1601240068a0b007602041b589ff06a209dc1438c68810300ec0028845010e1c2c4be835d0181013e0028845010e1c2c024800d141600ec0278a070d8e25f44ff809304ee303c79082851895013e0028845010e1c2c024803b02063f7c629400d884e00ea002c04f000a20cc75f8a8d0b7d00164d880a3001a02040418035115e0ef41b783b5006a00ec0028afc814700340418a8300ee020c55280a3023621d2051c083040a028c01d8035076a22bc0458afc801b020c4578077040a00345528a8310ea046c0518035076a00ec57e808701a6155a006c0810a36020c102803b009e02b400680870e8e01240868a5b18e502b601a88af007608141da82110bbe155c04ec363010d020e03b8083040a23c40948087101a01247d6803b0db20434617836b11a9020e1028087007600d410883b30bbe079c276855706a226c2040c103007501de214803a809f020401dc035138e013c4e4803b02ae020c03b8b9b12bd01de03b8993138e12fc27186390c22320203bc035009e27244e3803b1d9201dc04e906d11e5020e03b8083006a013c4e489c700763b2404e8fbd11f5020e01a804f1392271c01d8ec91326055c03b857706bd01de01a804f1392271c01d81571381013e01a851b009e03244e0404f804e271c0278077005213ec01a80b104e222bc83689c680ef01dc4e38083019e0734023408380ee271c0ac86390c224104043407780ee22bc4e380350a36032405f4077810600d41da821100ed020e00e89c702b218e427989c10366268a027c0ad009e0f644e38019139212f40cd844b1c39013e05c80e5138e02b40a481590c720fbc01a819b009e044404181b91aa903964e380ad0292056431c8611003227242798035033604446d58ab3013a06cc53040b9938e10dc056c9c7003227040648034810b112c2798e3280bf096c0434035806a081202ec25d010d00d60438035138e1e8c047841f06ce01747964035817200d43ea8351084e0a1c3f282771b961da40248104806b10a4213805f006a039405c80ad0b16128c27782010962326431281fc806b02e405680e5076200d421485f110660124617811b02c206c4542403586a2039405680b90762023c4348049084e26dc38f80f9010a00d42148a85023635bc1468c2a81f3023c1298d6f01e50396052808f017210a407280491826109c1ae8a5d14be3b345328b0081cb) (ReplayFast.packedGroup 6 0xa2c04341398522021a09bc28f010d04d6149808682230a54043410d8532021a022c045010d042e14d808680930124043410186ba021a07fc28d010d03ce14e808681db0d4404340e584ee021a002c391000903761d7800481930eb4002409189fa0012009c01303e901d6214810c8063001c0184067873e01d202ac3ef093901460008007009a108c08880dd0a9a040201ac007019100ae1d4802a803b000c077400797363b34003401582160a22003c529028e034402380d10a5200d40c1801d00a20054043800f0b72001c002401581fa00540338137050e03cc1b68eb51b31001e01a801d00a2021c17480550a5203f4068825906aa001c1018163050e0db42388dde800f00d40c1801d010e096402a80d100a215f422b8091000e3b7a02ac035003a015408b803a80ab14a401a801d00a2034402a4035822a00d4071c11b005100d608a844b0a5203f45908115005207b401a40d1821e000473e40b3803a112c08a40ad85d2021a052c459114d004605280b3038a004422c80ed04ce03fc2a780ac814b02cc0438011022a08141bb8eb501a202c40528c130092038c00a40d1841a11640598eb506ee155c0318205010e004453480ed18c6012401440b381660b6c0688b9b01ca021c10283750e7600a40248c7281a302cc10683b11f62034454d413398be00a2097c219010d01fe0d18028800f001c03f4115800e276202ac00700a90446003908a8203001c36440fd800e277207cc007212103ce0038a5681db001c60040e5800e152a06ec00718b502d600381ac8163001c39e409f800e3f8a04bc0071f69025600389ba80ef001c4c54069800e1dba033c00712950186003888080af001c44a4053800e2402027c0071225013600389e48097001c5514041800e2b2a01dc007117100d60038926805b001c4d6402b800e1eb2014c0071079009600388ea8043001c4384019800e205a00ac00710c9003e00389e0801b0bec0024007801a137c00780c909be001c215400f800e137c00a842a801b0064007804b0019006600c81590c7216ac0278021036e04440ee808f0dfd008602787a68033013c01d401583060032007c18d000200940078117006a056431c863b0b56075c841848d1ab5003e00081b70222003400381831f5618e42d581dd030e0444003800d03063eac31c85ab03ba022473d84df05122ee404381831cf60f8c2298ce5013e3bac13280770dbd001e0038423001d001e26d800d0452001c211800d09f611542e68bed01a6006401081b6800f001c0e8800d002a05942e64021890e0ac200ac423000e00342e6802117da119c22a84db020200540f88029087a06dc1d78e3f010e0bbc534874c805300342338455205100565f6846707d2398a003c00704620032003c015001a11541f484db09f600fc014824d0042034c5f680d1036e03e4003850e8053115427d80190b9900860c48211036d006606980f3031206da00ac00d0846006401080470846013c00a83bd1369005600a8423009e276a010c00d0846056400c857d009e1444761804680330fa426d84fb007e0bc40ac86390bee013c51f80051ee62fb429482a70eda0e12006c00d0846013400c800d00520ed40f58035001a01340148021008e0c1c00c8069004a137c00283970022014c0164029803200340088029001a00ac02b804c8053001401a8029073a0064020800c8053001401a81590c6e3854010806900c200a40ac863b0f56112407e804680c30064008800c809b00d40068019004215f4020c0690022056431c82cd193a15ca00cc04d00820084006801d003223fc6648097089e0752014c7810f0a1df47dc877e803300a4006801d009a01040ac8069004223740438095003223fc32085d9016a057a029c10d11b9013603480310019010601484df00d20084006802500820134016c1590c7216ac26f81970ae63c4c0fd802c809b04342be404180520084006802b022201840208067137d00b624684f51fb22442010c00100190066006802b0222019a006c069001a0064016804f1532130427086390ff2427456840198032013c4eb4019809e008400c800d00d2013c30a81b7009a044424380b105660bec611404d9d8218e402780531e96013467f40b1809e3c34058804080a7013c84e87d88033111c006804f1f363c4a006c04f00a6056431d800d000a006469d400d801a13f40698025005a0efc02788b309922612029c00d01da00a2006c04700d204bc006845900a6001410880e480a7056431c8397009e014c058c04f0033111c4eb400d89be013c05880dd005202c42be804f0c2a006431b8e15082e161c0068114825f04bc1df8028825f056431c8047009e241c1d08052804b00d40ac80250c82176404390791fe20096012804f106d0496575800481633a84597404f8622013c32580b1004e078a027c1e1024a056431d804e824b0c440db8211024904b61c6800481ab2e54002409f800a23e41dd88e480ff027c03f8051012e26b203fc051084627745cd80d500fe1f42095c259010d049e1a18086824b116407241239b8a36fc1c08d48821f043c001812d1c59046610e808682271164031410f810e0dac2148267084e0a1c1e98140821b055c0644027804e238a085c027049504260138430820b009c3b84103804e3ada080c02708810246013809081f3))) (q (q (ReplayFast.packedGroup 6 0x1409d81e700e2041200fc02b003e0012015c3d3002d007e00b86c103ce03440418c47162a04340268db0802f0254014806700f601b40028287003e008423e80530946031c1338625002e349c0154067812a019c0a3401f811e007a033c06700a50256034805280db01b404a828302a6372a036c09700da03cc62440979b8604346284095827204d4628408f811e312c0858dbc811f03fc0888c48804b00940478c6b027231ca047c0f3026a380a02cc3b9008d00ae041802a8077016401d89f8811b002c3e6408b9af204446ba405980b202640888c2c8007000c0ad40018bf60002044c1910001020e001875e81031b1c000407f95fa000203ecb65000101ae001806a80f738b400040778006071a03ac4eb000101c6274800080d31354000406789a60002030c00312f9017e00180ee80af13b4000405389de0002028c0031309013e00189868097000404884290f96236406e8afc801b007400681570095008e435811d101500160028dd7009e008c6e4404f989e00a40028dd702160a0c6e040238222313a002c0010852013c6e08023000a0152027c001030a008e000800306d60c1c0278cf7000a313c01180ef0196353403e809b0ab608cc0628d2e809f00045d78005009a3704027842900a9013e00080050d82013c2748baf063a0a1c212841d019e1c9a027cbaf009a00ca002cbaf05a202ec0028559029e01366a086d5000213a41fd80b8800b0b4405d80db02820012021c00108a2187a020c0ad1cbd00de010888b0d82112c020886710e603b401b8047074202b42e2861c806f00041b5855710e6017c213888f006e03946f7813f1aee3dd4597800e8083017c225808c806f0074041403580060802005c82f0002010c4d284290082002c4d38b5700060004087854912fa00d4000811b006e0642021c003078203ba020c53d0042002c04788431e96046c01bc0ed0092395c0ee400b8752002c01b403b8272026201bc07b0001002e00589a50002043c52c84f310b21c8c08d808f08963d42005c00b000e296201acf8d2035002e116885880070004005800301d60dba009c05d037d002e000800309da002c02080350ca1002e005800100060104190818b041a10a422c81c500260292005c0290002000c00581e7085204a4274847d0002000c0208325063600d40738103018200da005c03b0002010400184270506010c214812903ce0c84192831b043e13a405f800b02c201340388d270d8202dc591815f015e2a4c5ff81a702f2059a026c479010100ee0008041084e0a0c01d8429025200bc0a2403b800201040018b9b064a039c214812900760352020c001084e000c2768041050e00ca020c00101ce0bba01dc0b7164602a41dd887c806b000400184ed03ce232423b800100060ed42768427006a00cc2ac828500ce28c401985590246058a01ac001076a083c00180350116187a01ac0010a0e000c19283b5041e177c7ff4031850a00ca016c09300de030a015cc471b7204440858db3050636c2014c427000100967008e07022231c200ec001076a0ec400e40218852000200cc001003a003e00c800107620dac2138429090a1894251800e803300041d8836b065e02ac31984a3084e003e09081431d3900060078001004200b403a800f801e038401a401188960062007c025001e004408a802d0052025c6d585db006233840158091165d0096008802d076204240124035806200a2008c2050076004408a802900920332018c007016a317c08a4011802201da012c007016a00ac0998114804303bc008c00701d6004200fcc511b8604dc6e54011802202d408a807f008d004621180108033017c8354011802210ac01a802b0062022400380b5000203f400c8021004a045c00f402181ca1cec0158021009e014c02680ad078a181430385ab0bba0ce40ec402180560064227802b0ee5006600c80570042018407c844f025d00c6016842b000200c41ba804a80630144215802d012a03d404a8007085600040208031016a094c03482050e7601246394095814210aa028c051005a10ac20081251cf637a456a4051885600c4015809f00a1019e00680c8809b014c1de80248013073c004402d812a001c059802d008e019c0264095805a025400380b3009a02c40a480e302ca00ea071c00109e6045408480d3001e02441ed839901c6186a0b2c00109e6045408e83a51c6502560168165006205a2033c067012905a6130811482cb00b4058c007016a00ac05981650ad2179c058866f0129059600380b5005602cc05880470ad20004728811501c60772059c0b3089e00ea0b1c31d0282032205bcc271a2a02dc66c416182520b440178d6882bf04d44498cf4806f349c0f980368247048c0868778827704ec62481351b7904ee09d810d189505666d881371b65055e7d28326817734bc6eb80bb189d01a607c806882a703cc625414f9b82313c09b8dc8829b170c1134149806a045422580dd072a001c05a81150ae205242d282a70552003c5f680fd1e6e00a20a4c3b3000e02d41ca86490bea0ed40268047171e00b20a0c1411ba104ae1d2810102560c6202ac05509b905166b38c27026a35a20a0cdd90702353209ec4fb176a0ab2064c0c90259025e08d811480d3006428680688097003406483288083025c02083b90095021e13a80868277) (ReplayFast.packedGroup 5 0x5600180610b8222aa008c0090006001c4d740098012046c11b40098d82024c08080090a0601746bf86170baa0044249831480131b0400380370072024c00084c507b201740808bef0bd2178c2d285bb1c2a0fd4205840d023e021c5ac80090a45004602e8315007e2d62007c091002900361d3802c8007001c001800f01d2000e0238029050e00d406a8003004a00c41dd89bc80070f041774001803e101422e80110002000c010845102520fac00c86c1005e00340268c2b0262039407f81550b1a067c39b400d825213ec0198035021603cc0888d71011611f404c803b169601e421f8065001a099a00cc4050022000400183eb004204a401a80ed0032006c05e810b022233746b8802b1c85006e0008003004203b400c81291852147c618401980b6008a001c001002200d4202800300421144017812900320fac6bb4019806a101422e8409082a355a001c001006a00840948003009230bc00bc1171fe5000e00080210252004401a840510060fac41b811d1aee0394418400188ba1014231846100720044102801901ca00d422a8287003600f4024804501da05bc22f8001082a366407b80031b450006076847d02f60002001c021002e000c6bb80d71d09006600c80211369006600884fb006a13cc2ae89a1165e006200ec00b0f3d006e07280ed18d1004601a845f080a0044021801d040a26e402480ed0035013661084091855010e01084f300861d4c2ae872c808700844eb89ab07b201740498464802313cc01088870aba004443183a1032a21fa01fc50306160c240ae81d88073077c00f40038072350a000c001000500ee0f88002806b015c001403380d2007a015c021005500c603e8059004900ae18f801d1f4e121406c812d005604f4177847700e500ae18f801d090a03647d282451f4e00a401880f1005611e40314031800601d408380f1007d00ae00186251afa01d418f801d090a03647d3838301e200ec02181130d82037c6f58802803f00d4001401b81ca028a00bc00300ae0462001c01b0042000c040801f04ce005a00fc029050d005e00b801b07a600ca00dc02905de000c00b836f00d2079c00f801b03a20a140fc80330636040a00fc14303e6000a00ac0dd00fd000e0148002800b1934209802d0bda05440a64003800600540038083050e001200ac021000e005c13383250d82020c58a40038042005424380fb0062000c1774015803e00840a381e71a4e0054534807f00ed00560a38d2708fa005c03881e7002a00ca00fc00300bd00160ac8c468007005c1e9801f000a00ac01480d1050601346258003188d01360688049026a01ac6d9402b802e)) (q (ReplayFast.packedGroup 4 0x40078003000a00040078007001613cc0088009001a046c02480cd002a006c63d400f800e000400b805d001e1d5c0d584f300260224070808480270e940a5400f802e017400480930026003c0008e3b1169004e049801700020e640098838802f00044ea400380061caa00ac00311b500460018a70801b000c430400b800629ea004c00300120004014808d1e8e13c42fe80a68013000400480290fe90026000800900521d42004c003134e000400b802911090016014804f00030024000802100a10006001800b002a004400480070042003400c857d003a00044d38ac306b2001454c4001800605bc2628001003e269404e83c70095007e08080030afa01bc302804715e6003a00ec003003200340108007001600243f689a70ff209ec3ec4019801a0084005801100121e9c00180d3006a155c08089a6801b0084003800b0022002435a8755001a009c3a983e1001d003600187490afa1ca475c800f07760154020400b80060084065800b002a00240068101024e1cda006c2050006032c006800a802b002400a401782020036024800c802300240088015804220da008c021002208140498011002e07742d885d50255004600480030042269a004c009003200540018009003a112c008801909e62a7c00dc39b001d00660048003105d) (ReplayFast.packedGroup 0 0x210052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24746 : (runProg 6 (evenMask 217) (s24746,get4 s24746 0) p24746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h68 h76 h79 h80 h84 h90 h93 h100 h102 h107 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s24746 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5058 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5618 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u116 Z2602 116),(R Z6723 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3756,(R Z7824 u111 111),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z398 1),(R Z5176 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z5788,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2938 57),Z6890,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4375 u29 29) u93 93) u100 100)⟩,⟨⟨(R u65 Z845 65),Z5296,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3182 62),Z7146,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R (R Z4821 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5513 u29 29) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2310,Z6430,Z2310,Z2310⟩,⟨Z3489,Z7584,Z3489,Z3489⟩,Z4933⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5094 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5671 u100 100),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2665,(R Z6793 u68 68),Z2665,Z2665⟩,Z3803⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5215,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1842 u52 52),(R Z5813 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2955 121),(R Z6920 u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4647⟩,⟨⟨Z887,(R (R Z5425 u29 29) u93 93),Z887,Z887⟩,⟨Z2173,(R Z6160 u111 111),Z2173,Z2173⟩,⟨(R Z3232 u64 64),(R Z7223 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨Z1127,(R (R (R Z5542 u29 29) u93 93) u107 107),Z1127,Z1127⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6532,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3531,(R Z7648 u28 28),Z3531,Z3531⟩,(R (R (R Z4970 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5117 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1692 65),(R Z5696 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2770,(R Z6832 u68 68),Z2770,Z2770⟩,Z3863⟩,⟨⟨(R Z570 u28 28),(R Z5248 u100 100),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u38 Z1928 38),Z5841,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3021 57),(R Z6994 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5465,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2243,(R Z6240 u77 77),Z2243,Z2243⟩,⟨Z3352,(R Z7278 u75 75),Z3352,Z3352⟩,(R Z4877 u76 76)⟩,⟨⟨(R Z1206 u56 56),(R (R Z5560 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2454,(R Z6588 u95 95),Z2454,Z2454⟩,⟨Z3616,(R Z7743 u28 28),Z3616,Z3616⟩,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5152 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u38 Z1729 38),Z5764,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2842,(R Z6858 u68 68),Z2842,Z2842⟩,(R Z4017 u76 76)⟩,⟨⟨Z695,Z5276,Z695,Z695⟩,⟨(R u7 Z1996 7),(R Z5980 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7096,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4782 u76 76)⟩,⟨⟨(R Z1049 u29 29),Z5484,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2259,(R Z6364 u28 28),Z2259,Z2259⟩,⟨Z3422,Z7517,Z3422,Z3422⟩,(R (R (R Z4907 u29 29) u84 84) u93 93)⟩,⟨⟨Z1353,(R (R Z5582 u29 29) u93 93),Z1353,Z1353⟩,⟨(R u121 Z2535 121),Z6656,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,(R (R Z7767 u28 28) u111 111),Z3696,Z3696⟩,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5063 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5626,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2632,(R Z6734 u68 68),Z2632,Z2632⟩,Z3762⟩,⟨⟨Z440,(R Z5181 u84 84),Z440,Z440⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5792 u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2942 57),Z6894,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4393 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2141,(R Z6062 u28 28),Z2141,Z2141⟩,⟨(R u126 Z3198 126),Z7154,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z1107,(R (R Z5517 u29 29) u93 93),Z1107,Z1107⟩,⟨Z2320,(R Z6454 u28 28),Z2320,Z2320⟩,⟨Z3501,(R Z7591 u28 28),Z3501,Z3501⟩,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5100 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1643,(R (R Z5675 u100 100) u107 107),Z1643,Z1643⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6797 u68 68) u95 95),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3825⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5223 u29 29) u93 93) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u38 Z1879 38),Z5821,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2959 121),(R (R Z6929 u77 77) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4736 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5430 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2185,(R Z6184 u75 75),Z2185,Z2185⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R (R Z7248 u28 28) u75 75) u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩,(R Z4862 u76 76)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5546 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6542 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3563,Z7705,Z3563,Z3563⟩,(R (R Z4974 u29 29) u93 93)⟩⟩,⟨⟨⟨Z161,(R Z5123 u84 84),Z161,Z161⟩,⟨(R u65 Z1700 65),(R Z5703 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2781 62),(R (R Z6840 u28 28) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R Z5252 u100 100),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R u38 Z1937 38),Z5849,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3031 57),Z7012,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4759 u76 76) u84 84) u107 107)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5469,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2247,(R (R Z6254 u28 28) u77 77),Z2247,Z2247⟩,⟨Z3373,(R (R Z7354 u28 28) u77 77),Z3373,Z3373⟩,(R Z4883 u76 76)⟩,⟨⟨Z1235,(R (R Z5565 u29 29) u93 93),Z1235,Z1235⟩,⟨(R (R Z2478 u16 16) u64 64),Z6603,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3645,(R Z7749 u28 28),Z3645,Z3645⟩,Z5014⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5157 u84 84) u107 107),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5769,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 Z2853 120),(R Z6865 u68 68),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R Z5280 u107 107),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨(R u38 Z2041 38),(R (R Z5990 u28 28) u68 68),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u116 Z3105 116),Z7114,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),Z5489,(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2266,Z6376,Z2266,Z2266⟩,⟨Z3428,(R Z7526 u28 28),Z3428,Z3428⟩,(R Z4913 u84 84)⟩,⟨⟨Z1361,(R (R Z5589 u100 100) u107 107),Z1361,Z1361⟩,⟨(R u121 Z2544 121),Z6676,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3712,(R (R Z7779 u95 95) u111 111),Z3712,Z3712⟩,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5067 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 Z1546 126),Z5639,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2638 u52 52),(R Z6740 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3776⟩,⟨⟨Z453,(R Z5188 u84 84),Z453,Z453⟩,⟨Z1823,(R Z5798 u107 107),Z1823,Z1823⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z864,Z5309,Z864,Z864⟩,⟨(R Z2157 u58 58),Z6080,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3206 126),(R Z7203 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4836 u76 76)⟩,⟨⟨Z1114,(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),Z1114,Z1114⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z6484 u111 111),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3512,(R Z7596 u28 28),Z3512,Z3512⟩,Z4959⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5680 u100 100),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2735,(R (R Z6803 u68 68) u111 111),Z2735,Z2735⟩,Z3837⟩,⟨⟨(R Z515 u15 15),(R (R Z5228 u29 29) u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5827,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2963 121),Z6955,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z917,Z5439,Z917,Z917⟩,⟨Z2194,(R (R Z6195 u28 28) u75 75),Z2194,Z2194⟩,⟨Z3319,(R (R Z7253 u28 28) u75 75),Z3319,Z3319⟩,(R Z4867 u76 76)⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2386 126),(R Z6554 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,(R (R Z7733 u28 28) u95 95),Z3569,Z3569⟩,Z4981⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5132 u84 84) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1706,(R Z5754 u107 107),Z1706,Z1706⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z6844 u28 28) u68 68),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3877⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5257 u100 100),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u7 Z1981 7),Z5859,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),(R Z7045 u75 75),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4770 u29 29) u76 76) u93 93)⟩,⟨⟨Z982,(R Z5474 u107 107),Z982,Z982⟩,⟨Z2251,(R Z6268 u77 77),Z2251,Z2251⟩,⟨Z3384,(R Z7379 u77 77),Z3384,Z3384⟩,(R Z4889 u76 76)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5570 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u80 Z2495 80),(R Z6620 u111 111),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3653,(R Z7754 u28 28),Z3653,Z3653⟩,Z5019⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5163 u84 84) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5774,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6875 u68 68) u111 111),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨Z811,Z5286,Z811,Z811⟩,⟨Z2083,(R Z6004 u68 68),Z2083,Z2083⟩,⟨Z3124,(R (R Z7128 u28 28) u95 95),Z3124,Z3124⟩,(R Z4809 u76 76)⟩,⟨⟨Z1077,Z5495,Z1077,Z1077⟩,⟨(R (R Z2291 u76 76) u107 107),Z6400,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3441,Z7539,Z3441,Z3441⟩,(R Z4920 u84 84)⟩,⟨⟨Z1369,(R Z5596 u100 100),Z1369,Z1369⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6692 u111 111),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3719,(R Z7800 u111 111),Z3719,Z3719⟩,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5072 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1574 u15 15) u29 29),(R Z5666 u100 100),(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,⟨(R u116 Z2645 116),(R (R Z6753 u68 68) u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3783⟩,⟨⟨(R u26 Z460 26),(R Z5210 u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1831,(R Z5806 u107 107),Z1831,Z1831⟩,⟨(R u121 Z2951 121),(R Z6906 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4589 u107 107)⟩,⟨⟨Z877,(R (R Z5421 u29 29) u93 93),Z877,Z877⟩,⟨(R Z2162 u58 58),(R Z6104 u75 75),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7216 u75 75),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R (R Z4842 u76 76) u100 100)⟩,⟨⟨Z1123,(R (R (R Z5527 u29 29) u93 93) u100 100),Z1123,Z1123⟩,⟨(R u62 Z2354 62),Z6508,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3521,Z7614,Z3521,Z3521⟩,Z4964⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z1672 1),(R Z5687 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2761,(R Z6813 u68 68),Z2761,Z2761⟩,Z3859⟩,⟨⟨Z550,(R (R Z5233 u29 29) u93 93),Z550,Z550⟩,⟨(R (R Z1923 u69 69) u103 103),Z5834,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6985,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4747 u76 76)⟩,⟨⟨Z938,(R Z5449 u100 100),Z938,Z938⟩,⟨Z2210,(R Z6212 u75 75),Z2210,Z2210⟩,⟨Z3326,(R (R Z7261 u75 75) u95 95),Z3326,Z3326⟩,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨Z1182,(R (R (R Z5555 u29 29) u93 93) u107 107),Z1182,Z1182⟩,⟨Z2402,(R Z6572 u95 95),Z2402,Z2402⟩,⟨Z3610,(R (R Z7737 u28 28) u95 95),Z3610,Z3610⟩,(R Z4995 u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5148 u84 84) u107 107),Z247,Z247⟩,⟨(R u38 Z1723 38),(R Z5760 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6849 u68 68) u95 95),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3881⟩,⟨⟨(R u80 Z690 80),Z5271,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u7 Z1990 7),(R (R Z5964 u68 68) u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3057 121),(R Z7085 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4776 u76 76)⟩,⟨⟨Z1023,(R Z5479 u107 107),Z1023,Z1023⟩,⟨Z2255,(R Z6292 u77 77),Z2255,Z2255⟩,⟨Z3390,Z7508,Z3390,Z3390⟩,(R Z4900 u76 76)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5575 u29 29) u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z6636,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R (R Z7760 u28 28) u111 111),Z3663,Z3663⟩,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5168 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1787,Z5781,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6885 u77 77),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R u1 Z828 1),Z5291,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u57 Z2095 57),(R Z6016 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107)⟩,⟨⟨Z1088,Z5505,Z1088,Z1088⟩,⟨Z2295,(R Z6412 u28 28),Z2295,Z2295⟩,⟨Z3452,Z7557,Z3452,Z3452⟩,(R Z4928 u107 107)⟩,⟨⟨(R Z1391 u75 75),Z5613,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6717 u68 68),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3737,(R Z7809 u111 111),Z3737,Z3737⟩,Z5046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5619 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2611,(R Z6725 u68 68),Z2611,Z2611⟩,⟨Z3758,(R Z7827 u111 111),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z421 65),(R Z5177 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5789 u107 107),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),Z5297,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2128 121),Z6047,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),Z7147,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R (R Z4822 u29 29) u76 76) u93 93)⟩,⟨⟨Z1103,(R (R Z5514 u29 29) u93 93),Z1103,Z1103⟩,⟨Z2313,Z6434,Z2313,Z2313⟩,⟨Z3495,(R (R Z7588 u28 28) u95 95),Z3495,Z3495⟩,Z4935⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5096 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5672 u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6794 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3805⟩,⟨⟨(R Z488 u76 76),Z5216,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1843 u52 52),(R Z5816 u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2956 121),(R (R Z6922 u28 28) u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4671⟩,⟨⟨Z897,(R (R Z5426 u29 29) u93 93),Z897,Z897⟩,⟨Z2175,Z6168,Z2175,Z2175⟩,⟨(R Z3233 u64 64),(R Z7227 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z1128,(R (R Z5543 u29 29) u93 93),Z1128,Z1128⟩,⟨(R u62 Z2364 62),(R (R Z6534 u28 28) u95 95),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3545,Z7669,Z3545,Z3545⟩,(R (R Z4971 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5118 u84 84) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1694 65),(R Z5697 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2772,(R Z6834 u68 68),Z2772,Z2772⟩,Z3864⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5249 u100 100) u107 107),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u38 Z1929 38),Z5842,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z3022 57),(R Z6995 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5466,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2244,(R Z6244 u77 77),Z2244,Z2244⟩,⟨Z3353,(R Z7314 u77 77),Z3353,Z3353⟩,(R Z4878 u76 76)⟩,⟨⟨(R Z1207 u56 56),(R (R Z5561 u29 29) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2459,(R (R Z6592 u95 95) u111 111),Z2459,Z2459⟩,⟨Z3619,(R Z7744 u28 28),Z3619,Z3619⟩,(R Z5001 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5153 u84 84),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1746,Z5766,Z1746,Z1746⟩,⟨Z2843,(R Z6859 u68 68),Z2843,Z2843⟩,(R Z4043 u76 76)⟩,⟨⟨Z696,(R Z5277 u107 107),Z696,Z696⟩,⟨(R u7 Z1997 7),(R Z5984 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7097 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R Z4799 u29 29) u76 76) u93 93)⟩,⟨⟨Z1056,Z5486,Z1056,Z1056⟩,⟨Z2260,(R Z6368 u95 95),Z2260,Z2260⟩,⟨Z3424,Z7518,Z3424,Z3424⟩,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨Z1355,(R (R Z5583 u29 29) u93 93),Z1355,Z1355⟩,⟨(R u121 Z2538 121),Z6660,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3707,(R Z7769 u95 95),Z3707,Z3707⟩,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5064 u84 84) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5627,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2634 u52 52),(R Z6735 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3763⟩,⟨⟨(R u26 Z446 26),(R Z5182 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1819,(R Z5794 u107 107),Z1819,Z1819⟩,⟨(R u57 Z2943 57),Z6895,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4395 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),Z5302,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2143,(R Z6063 u28 28),Z2143,Z2143⟩,⟨(R u126 Z3199 126),Z7158,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4830 u76 76)⟩,⟨⟨Z1108,(R (R Z5519 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2321,(R Z6460 u95 95),Z2321,Z2321⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩,Z4956⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u80 Z1644 80),(R (R Z5676 u100 100) u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6799 u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3830⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5225 u29 29) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1888,Z5822,Z1888,Z1888⟩,⟨(R u121 Z2960 121),(R Z6931 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4737 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z913 u84 84),(R Z5431 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2186,(R Z6188 u75 75),Z2186,Z2186⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z7250 u28 28) u75 75),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,(R Z4863 u76 76)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5547 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),(R Z6546 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,Z7708,Z3564,Z3564⟩,(R (R Z4975 u29 29) u93 93)⟩⟩,⟨⟨⟨Z162,(R (R Z5128 u84 84) u100 100),Z162,Z162⟩,⟨(R u65 Z1701 65),(R Z5704 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z6841 u28 28) u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3874⟩,⟨⟨Z652,(R Z5253 u100 100),Z652,Z652⟩,⟨(R u38 Z1940 38),Z5852,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z3032 57),Z7018,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z971,Z5471,Z971,Z971⟩,⟨Z2248,(R (R Z6256 u28 28) u77 77),Z2248,Z2248⟩,⟨Z3375,(R (R Z7355 u28 28) u77 77),Z3375,Z3375⟩,(R Z4884 u76 76)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5566 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6610,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3647,(R Z7750 u28 28),Z3647,Z3647⟩,Z5015⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5159 u84 84) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5770,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2856 120),(R (R Z6866 u68 68) u111 111),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R Z5283 u107 107),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨(R u38 Z2045 38),(R (R Z5992 u28 28) u68 68),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u116 Z3106 116),(R Z7118 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4805 u76 76)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z5490,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2280,Z6380,Z2280,Z2280⟩,⟨Z3430,(R Z7527 u28 28),Z3430,Z3430⟩,(R Z4914 u84 84)⟩,⟨⟨(R Z1363 u28 28),(R Z5591 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2550 121),(R Z6680 u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3713,(R (R Z7791 u95 95) u111 111),Z3713,Z3713⟩,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5068 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5652,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u116 Z2640 116),(R Z6744 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3778⟩,⟨⟨(R u26 Z456 26),(R Z5189 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1825,(R Z5800 u107 107),Z1825,Z1825⟩,⟨(R u57 Z2947 57),(R Z6903 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4407 u29 29) u93 93)⟩,⟨⟨(R u26 Z866 26),Z5312,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z2159 u58 58),Z6082,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3207 126),(R Z7204 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨Z1116,(R (R (R Z5524 u29 29) u93 93) u100 100),Z1116,Z1116⟩,⟨(R (R Z2347 u77 77) u111 111),Z6492,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3515,Z7605,Z3515,Z3515⟩,Z4960⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1659,(R Z5683 u100 100),Z1659,Z1659⟩,⟨Z2740,(R (R Z6808 u28 28) u68 68),Z2740,Z2740⟩,Z3840⟩,⟨⟨(R Z518 u15 15),(R (R Z5229 u29 29) u93 93),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),Z5828,(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2964 121),(R Z6961 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4743 u76 76)⟩,⟨⟨Z921,(R Z5444 u100 100),Z921,Z921⟩,⟨Z2196,(R (R Z6200 u75 75) u95 95),Z2196,Z2196⟩,⟨Z3321,(R (R (R Z7254 u28 28) u75 75) u111 111),Z3321,Z3321⟩,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2390 126),(R (R Z6558 u28 28) u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3570,(R (R Z7734 u28 28) u95 95),Z3570,Z3570⟩,Z4985⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5134 u84 84) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1712,(R Z5755 u107 107),Z1712,Z1712⟩,⟨(R u126 Z2803 126),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3878⟩,⟨⟨(R Z677 u30 30),(R Z5268 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u7 Z1984 7),Z5868,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z7082,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5475 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2252,(R Z6272 u77 77),Z2252,Z2252⟩,⟨Z3385,(R Z7491 u28 28),Z3385,Z3385⟩,(R Z4890 u76 76)⟩,⟨⟨(R u121 Z1277 121),(R (R Z5571 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u80 Z2498 80),Z6628,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3654,(R Z7755 u28 28),Z3654,Z3654⟩,Z5020⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5164 u84 84) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6878 u68 68) u111 111),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4227⟩,⟨⟨(R u1 Z814 1),Z5287,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2086 57),(R Z6008 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R (R Z4813 u29 29) u76 76) u93 93)⟩,⟨⟨Z1079,Z5497,Z1079,Z1079⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6404,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3443,Z7542,Z3443,Z3443⟩,Z4922⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R Z5597 u100 100),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6700,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3725,Z7802,Z3725,Z3725⟩,Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1577 u15 15) u29 29),(R Z5667 u100 100),(R (R Z1577 u15 15) u29 29),(R (R Z1577 u15 15) u29 29)⟩,⟨(R u116 Z2646 116),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3784⟩,⟨⟨Z462,Z5212,Z462,Z462⟩,⟨Z1833,(R Z5809 u107 107),Z1833,Z1833⟩,⟨(R u121 Z2952 121),(R Z6909 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4615 u107 107)⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2164,(R Z6130 u28 28),Z2164,Z2164⟩,⟨Z3211,(R (R Z7217 u28 28) u75 75),Z3211,Z3211⟩,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z1124,(R (R (R Z5528 u29 29) u93 93) u100 100),Z1124,Z1124⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6512,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3524,Z7623,Z3524,Z3524⟩,(R (R Z4966 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z5111 u29 29) u84 84) u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u1 Z1677 1),(R Z5691 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2766,(R Z6814 u68 68),Z2766,Z2766⟩,Z3860⟩,⟨⟨Z555,(R (R Z5234 u29 29) u93 93),Z555,Z555⟩,⟨(R u38 Z1925 38),Z5837,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3018,Z6988,Z3018,Z3018⟩,(R Z4749 u76 76)⟩,⟨⟨Z940,(R Z5452 u100 100),Z940,Z940⟩,⟨Z2212,(R Z6216 u75 75),Z2212,Z2212⟩,⟨Z3333,(R (R (R Z7262 u75 75) u95 95) u111 111),Z3333,Z3333⟩,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z1193,(R (R (R Z5557 u29 29) u93 93) u107 107),Z1193,Z1193⟩,⟨Z2404,(R Z6576 u95 95),Z2404,Z2404⟩,⟨Z3611,(R (R Z7740 u28 28) u95 95),Z3611,Z3611⟩,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5149 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u38 Z1724 38),Z5761,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 Z2816 126),(R (R Z6852 u68 68) u95 95),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3882⟩,⟨⟨(R u80 Z691 80),Z5272,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u7 Z1992 7),(R (R Z5968 u68 68) u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z7087,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4778 u76 76)⟩,⟨⟨(R Z1044 u29 29),(R Z5480 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2256,Z6352,Z2256,Z2256⟩,⟨Z3412,(R Z7512 u28 28),Z3412,Z3412⟩,(R Z4903 u76 76)⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5576 u29 29) u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2512 57),Z6638,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,(R Z7762 u28 28),Z3672,Z3672⟩,(R Z5025 u107 107)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5170 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1788,Z5782,Z1788,Z1788⟩,⟨(R u120 Z2920 120),Z6887,(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z4319⟩,⟨⟨(R u1 Z830 1),Z5292,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u121 Z2115 121),(R (R Z6020 u68 68) u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7134 u28 28) u111 111),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R (R Z4818 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1097 u30 30),(R (R (R Z5509 u29 29) u93 93) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2297,(R Z6416 u95 95),Z2297,Z2297⟩,⟨Z3454,(R Z7578 u28 28),Z3454,Z3454⟩,Z4929⟩,⟨⟨(R (R Z1392 u75 75) u95 95),Z5615,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u116 Z2589 116),(R Z6719 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3738,(R Z7812 u111 111),Z3738,Z3738⟩,Z5050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5060 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5623 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2613,(R Z6726 u68 68),Z2613,Z2613⟩,⟨Z3759,Z7829,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z422 65),(R Z5178 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5790 u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u57 Z2940 57),(R Z6892 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4387 u29 29) u93 93) u107 107)⟩,⟨⟨(R u65 Z849 65),Z5298,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2131 u107 107),Z6052,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7148,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R (R (R Z4824 u29 29) u76 76) u93 93)⟩,⟨⟨Z1104,(R (R Z5515 u29 29) u93 93),Z1104,Z1104⟩,⟨Z2316,(R Z6440 u111 111),Z2316,Z2316⟩,⟨Z3498,(R Z7589 u28 28),Z3498,Z3498⟩,Z4936⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5097 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5673 u100 100) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),(R Z6795 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3806⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5218,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1844 u52 52),Z5817,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2957 121),(R (R Z6923 u77 77) u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z909,(R (R Z5427 u29 29) u93 93),Z909,Z909⟩,⟨Z2177,(R (R Z6172 u75 75) u77 77),Z2177,Z2177⟩,⟨(R Z3234 u64 64),(R (R Z7238 u28 28) u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4860 u76 76)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5544 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R Z6536 u28 28) u95 95),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3546,(R Z7692 u28 28),Z3546,Z3546⟩,(R (R Z4972 u29 29) u93 93)⟩⟩,⟨⟨⟨Z159,(R Z5119 u84 84),Z159,Z159⟩,⟨(R u65 Z1695 65),(R Z5700 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2777 62),(R Z6835 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R Z5250 u100 100),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R u38 Z1931 38),Z5845,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3029 57),(R Z6996 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5467,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2245,(R Z6248 u77 77),Z2245,Z2245⟩,⟨Z3357,(R (R Z7322 u28 28) u77 77),Z3357,Z3357⟩,(R Z4879 u76 76)⟩,⟨⟨(R u120 Z1223 120),(R (R Z5562 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2475 u64 64),(R Z6600 u95 95),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3620,(R (R Z7745 u28 28) u111 111),Z3620,Z3620⟩,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5155 u84 84),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1758,Z5767,Z1758,Z1758⟩,⟨(R Z2850 u56 56),(R (R Z6860 u68 68) u111 111),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4055⟩,⟨⟨(R Z703 u77 77),(R Z5278 u107 107),(R Z703 u77 77),(R Z703 u77 77)⟩,⟨Z2030,(R Z5986 u68 68),Z2030,Z2030⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7103,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5487,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2261,Z6370,Z2261,Z2261⟩,⟨Z3425,(R (R Z7522 u28 28) u95 95),Z3425,Z3425⟩,(R Z4911 u84 84)⟩,⟨⟨Z1358,(R (R Z5586 u29 29) u93 93),Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R Z6664 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R Z7772 u95 95),Z3708,Z3708⟩,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5065 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u126 Z1541 126),Z5628,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2635 u52 52),(R Z6737 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3764⟩,⟨⟨(R u26 Z450 26),(R Z5185 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1820,(R Z5795 u107 107),Z1820,Z1820⟩,⟨(R u57 Z2944 57),Z6896,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4397 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),Z5306,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2149,(R Z6068 u95 95),Z2149,Z2149⟩,⟨(R u126 Z3204 126),Z7163,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4831 u76 76)⟩,⟨⟨Z1112,(R (R Z5520 u29 29) u93 93),Z1112,Z1112⟩,⟨(R Z2342 u111 111),Z6468,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3509,(R Z7593 u28 28),Z3509,Z3509⟩,(R Z4957 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5103 u29 29) u84 84) u93 93) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u80 Z1646 80),(R (R Z5678 u100 100) u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2723,(R Z6801 u68 68),Z2723,Z2723⟩,Z3833⟩,⟨⟨Z503,(R (R (R Z5226 u29 29) u93 93) u107 107),Z503,Z503⟩,⟨Z1897,Z5824,Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6947,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5434 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2187,(R Z6192 u75 75),Z2187,Z2187⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R Z7251 u28 28) u75 75),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,(R Z4864 u76 76)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5549 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2380 126),(R Z6550 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,Z7714,Z3566,Z3566⟩,(R (R Z4977 u29 29) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5129 u84 84) u100 100) u107 107),Z163,Z163⟩,⟨(R u65 Z1703 65),(R Z5707 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2790 62),(R (R Z6842 u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3875⟩,⟨⟨Z657,(R Z5254 u100 100),Z657,Z657⟩,⟨(R u38 Z1945 38),Z5856,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z3033 57),(R Z7040 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨Z973,Z5472,Z973,Z973⟩,⟨Z2249,(R (R Z6260 u77 77) u95 95),Z2249,Z2249⟩,⟨Z3378,(R (R Z7357 u28 28) u77 77),Z3378,Z3378⟩,(R Z4887 u76 76)⟩,⟨⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5567 u29 29) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6612,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3649,(R (R Z7751 u28 28) u111 111),Z3649,Z3649⟩,Z5016⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5160 u84 84) u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1762 u100 100),Z5772,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2862,(R Z6869 u68 68),Z2862,Z2862⟩,(R (R (R Z4135 u29 29) u84 84) u93 93)⟩,⟨⟨(R u80 Z800 80),(R Z5284 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z2055 u56 56),(R (R Z5996 u68 68) u95 95),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3117 116),Z7123,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4807 u76 76)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z5492,(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6382,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3433,(R (R Z7528 u28 28) u111 111),Z3433,Z3433⟩,(R Z4917 u84 84)⟩,⟨⟨(R Z1364 u28 28),(R Z5593 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2551 121),Z6686,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3715,Z7798,Z3715,Z3715⟩,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5069 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1560,(R (R Z5663 u100 100) u107 107),Z1560,Z1560⟩,⟨(R u116 Z2643 116),(R (R Z6750 u68 68) u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3780⟩,⟨⟨(R u26 Z457 26),(R Z5192 u84 84),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1827,(R Z5802 u107 107),Z1827,Z1827⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6904 u75 75),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R u26 Z873 26),(R (R Z5418 u29 29) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z2160 u58 58),(R Z6092 u111 111),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3208 126),(R (R Z7205 u28 28) u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨Z1119,(R (R (R Z5525 u29 29) u93 93) u100 100),Z1119,Z1119⟩,⟨Z2348,(R Z6500 u95 95),Z2348,Z2348⟩,⟨Z3517,Z7608,Z3517,Z3517⟩,Z4961⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z1663 1),(R Z5685 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2744,(R Z6810 u68 68),Z2744,Z2744⟩,Z3854⟩,⟨⟨(R Z519 u15 15),(R (R Z5230 u29 29) u93 93),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),Z5830,(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6978,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4745 u76 76)⟩,⟨⟨Z924,(R (R Z5445 u100 100) u107 107),Z924,Z924⟩,⟨Z2198,(R Z6204 u75 75),Z2198,Z2198⟩,⟨Z3323,(R (R Z7256 u28 28) u75 75),Z3323,Z3323⟩,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z5553 u29 29) u93 93) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2393 126),(R (R Z6560 u28 28) u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R (R Z7735 u28 28) u95 95),Z3572,Z3572⟩,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5136 u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1714,(R Z5757 u107 107),Z1714,Z1714⟩,⟨(R u126 Z2807 126),(R (R Z6847 u28 28) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3879⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5269,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u7 Z1986 7),Z5871,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z7083,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4774 u76 76)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5476 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2253,(R Z6276 u77 77),Z2253,Z2253⟩,⟨Z3386,Z7494,Z3386,Z3386⟩,(R Z4893 u76 76)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R (R Z5572 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6632,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3656,(R Z7758 u28 28),Z3656,Z3656⟩,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5165 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1768,Z5777,Z1768,Z1768⟩,⟨(R u120 Z2914 120),(R Z6880 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4231⟩,⟨⟨(R u1 Z817 1),Z5288,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2089 57),(R Z6012 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100)⟩,⟨⟨Z1080,Z5498,Z1080,Z1080⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6408,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3445,Z7547,Z3445,Z3445⟩,(R Z4925 u100 100)⟩,⟨⟨(R Z1389 u95 95),(R Z5608 u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6708 u111 111),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3733,Z7804,Z3733,Z3733⟩,Z5042⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5090 u84 84) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1579 u15 15) u29 29),(R Z5668 u100 100),(R (R Z1579 u15 15) u29 29),(R (R Z1579 u15 15) u29 29)⟩,⟨(R u116 Z2649 116),(R (R Z6760 u68 68) u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3789⟩,⟨⟨Z473,(R Z5213 u107 107),Z473,Z473⟩,⟨Z1836,(R Z5810 u107 107),Z1836,Z1836⟩,⟨(R u121 Z2953 121),(R Z6911 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4619 u107 107)⟩,⟨⟨(R u26 Z882 26),(R (R Z5423 u29 29) u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2166,Z6138,Z2166,Z2166⟩,⟨Z3229,(R Z7219 u75 75),Z3229,Z3229⟩,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z1125,(R (R (R Z5530 u29 29) u93 93) u100 100),Z1125,Z1125⟩,⟨(R u62 Z2358 62),Z6518,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3528,Z7636,Z3528,Z3528⟩,(R (R (R Z4967 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z1678 1),(R Z5692 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2767,(R Z6818 u68 68),Z2767,Z2767⟩,Z3861⟩,⟨⟨Z561,Z5241,Z561,Z561⟩,⟨(R u38 Z1926 38),Z5838,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u57 Z3019 57),(R (R Z6992 u28 28) u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4750 u76 76)⟩,⟨⟨Z943,(R Z5453 u100 100),Z943,Z943⟩,⟨Z2213,(R (R Z6224 u75 75) u111 111),Z2213,Z2213⟩,⟨Z3337,(R Z7266 u75 75),Z3337,Z3337⟩,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨Z1203,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1203,Z1203⟩,⟨Z2407,(R Z6580 u95 95),Z2407,Z2407⟩,⟨Z3613,(R Z7741 u28 28),Z3613,Z3613⟩,(R Z4997 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z5150 u84 84),Z268,Z268⟩,⟨Z1726,Z5762,Z1726,Z1726⟩,⟨Z2825,(R Z6856 u68 68),Z2825,Z2825⟩,Z3883⟩,⟨⟨(R u80 Z692 80),Z5273,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u7 Z1993 7),(R Z5974 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3069 u107 107),Z7088,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4779 u76 76)⟩,⟨⟨Z1046,Z5481,Z1046,Z1046⟩,⟨Z2257,(R Z6362 u28 28),Z2257,Z2257⟩,⟨Z3413,Z7515,Z3413,Z3413⟩,(R Z4904 u84 84)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5579 u29 29) u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),(R Z6644 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R (R Z7763 u28 28) u111 111),Z3675,Z3675⟩,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5172 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1790,Z5784,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6888,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4335 u107 107)⟩,⟨⟨(R u65 Z840 65),Z5293,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2117 121),(R Z6028 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4819 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5511 u29 29) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2304,Z6424,Z2304,Z2304⟩,⟨Z3456,Z7581,Z3456,Z3456⟩,Z4930⟩,⟨⟨(R (R Z1393 u75 75) u95 95),Z5616,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u116 Z2590 116),(R Z6720 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3739,Z7814,Z3739,Z3739⟩,Z5052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5061 u84 84) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5625,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2626,(R Z6727 u68 68),Z2626,Z2626⟩,⟨Z3760,(R Z7843 u111 111),Z3760,Z3760⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R Z5179 u84 84),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R Z5791 u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2941 57),Z6893,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4391 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),Z5299,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨(R u126 Z3197 126),(R Z7149 u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4825 u29 29) u76 76) u93 93)⟩,⟨⟨Z1105,(R (R Z5516 u29 29) u93 93),Z1105,Z1105⟩,⟨Z2319,Z6452,Z2319,Z2319⟩,⟨Z3500,(R Z7590 u28 28),Z3500,Z3500⟩,(R (R Z4952 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5098 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5674 u100 100) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6796 u28 28) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3823⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5222 u29 29) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1871,Z5819,Z1871,Z1871⟩,⟨(R u121 Z2958 121),(R Z6926 u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4734 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5429 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2183,(R Z6180 u75 75),Z2183,Z2183⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7244 u75 75),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,(R Z4861 u76 76)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5545 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2367 62),(R Z6538 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3550,(R Z7693 u28 28),Z3550,Z3550⟩,(R (R Z4973 u29 29) u93 93)⟩⟩,⟨⟨⟨Z160,(R Z5121 u84 84),Z160,Z160⟩,⟨(R u65 Z1698 65),(R Z5701 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R (R Z6839 u28 28) u68 68) u95 95),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3868⟩,⟨⟨(R Z621 u15 15),(R Z5251 u100 100),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u38 Z1936 38),Z5848,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z3030 57),(R Z6997 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5468,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2246,(R Z6252 u77 77),Z2246,Z2246⟩,⟨Z3359,(R Z7337 u77 77),Z3359,Z3359⟩,(R Z4882 u76 76)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5564 u29 29) u93 93),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6602,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3642,(R Z7748 u28 28),Z3642,Z3642⟩,Z5013⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5156 u84 84),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5768,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 Z2852 120),(R Z6864 u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z5279 u107 107),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨(R u38 Z2032 38),(R Z5988 u68 68),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7107,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4803 u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5488,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2262,Z6372,Z2262,Z2262⟩,⟨Z3427,(R Z7524 u28 28),Z3427,Z3427⟩,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z1360,(R Z5588 u100 100),Z1360,Z1360⟩,⟨(R u121 Z2542 121),Z6672,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R Z7778 u95 95),Z3710,Z3710⟩,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5066 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u126 Z1542 126),Z5636,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2637 u52 52),(R (R Z6738 u28 28) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3775⟩,⟨⟨(R u26 Z452 26),(R Z5186 u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1822,(R Z5796 u107 107),Z1822,Z1822⟩,⟨(R u57 Z2945 57),(R Z6898 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨Z859,Z5308,Z859,Z859⟩,⟨Z2151,Z6072,Z2151,Z2151⟩,⟨(R u126 Z3205 126),(R Z7202 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4832 u76 76)⟩,⟨⟨Z1113,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1113,Z1113⟩,⟨(R (R Z2344 u77 77) u111 111),Z6472,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3510,(R (R Z7594 u28 28) u111 111),Z3510,Z3510⟩,Z4958⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u80 Z1649 80),(R (R Z5679 u100 100) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2732,(R Z6802 u68 68),Z2732,Z2732⟩,Z3835⟩,⟨⟨(R Z514 u15 15),(R (R Z5227 u29 29) u93 93),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1914,Z5826,Z1914,Z1914⟩,⟨(R u121 Z2962 121),Z6953,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4741 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5435,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2188,(R (R Z6194 u28 28) u75 75),Z2188,Z2188⟩,⟨Z3318,(R (R Z7252 u28 28) u75 75),Z3318,Z3318⟩,(R Z4866 u76 76)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5550 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2384 126),(R Z6552 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,Z7723,Z3568,Z3568⟩,(R (R Z4978 u29 29) u93 93)⟩⟩,⟨⟨⟨Z164,(R (R Z5131 u84 84) u100 100),Z164,Z164⟩,⟨(R u65 Z1704 65),(R Z5753 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6843 u28 28) u68 68),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3876⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5256 u100 100),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u38 Z1950 38),Z5858,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z3034 57),(R (R Z7043 u28 28) u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z976,(R Z5473 u107 107),Z976,Z976⟩,⟨Z2250,(R Z6264 u77 77),Z2250,Z2250⟩,⟨Z3382,(R (R Z7358 u28 28) u77 77),Z3382,Z3382⟩,(R Z4888 u76 76)⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5568 u29 29) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u80 Z2493 80),Z6614,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3651,(R Z7753 u28 28),Z3651,Z3651⟩,Z5017⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5161 u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1763 u102 102),Z5773,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z6874 u68 68),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z5285,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R Z6000 u68 68),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R Z3120 u128 128),Z7124,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4808 u76 76)⟩,⟨⟨Z1076,Z5494,Z1076,Z1076⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6392 u111 111),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3437,(R Z7530 u28 28),Z3437,Z3437⟩,(R Z4919 u84 84)⟩,⟨⟨(R Z1365 u28 28),(R Z5594 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2560,Z6688,Z2560,Z2560⟩,⟨Z3716,Z7799,Z3716,Z3716⟩,Z5038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5071 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1562,(R Z5665 u100 100),Z1562,Z1562⟩,⟨(R u116 Z2644 116),(R (R Z6751 u68 68) u75 75),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3782⟩,⟨⟨(R u26 Z459 26),(R (R Z5208 u29 29) u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1829,(R Z5805 u107 107),Z1829,Z1829⟩,⟨(R u121 Z2949 121),(R Z6905 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4419 u29 29) u93 93)⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z2161 u58 58),Z6100,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3209 126),(R Z7211 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4841 u76 76) u100 100)⟩,⟨⟨Z1121,(R (R (R Z5526 u29 29) u93 93) u100 100),Z1121,Z1121⟩,⟨(R u62 Z2351 62),Z6502,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3519,Z7613,Z3519,Z3519⟩,Z4962⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z1668 1),(R Z5686 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2757,(R Z6811 u68 68),Z2757,Z2757⟩,Z3858⟩,⟨⟨Z548,(R (R Z5231 u29 29) u93 93),Z548,Z548⟩,⟨(R (R Z1922 u69 69) u102 102),Z5833,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4746 u76 76)⟩,⟨⟨Z926,(R Z5447 u100 100),Z926,Z926⟩,⟨Z2207,(R Z6208 u75 75),Z2207,Z2207⟩,⟨Z3325,(R (R Z7258 u75 75) u95 95),Z3325,Z3325⟩,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5554 u29 29) u93 93) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2396 u102 102),(R Z6566 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3609,(R (R Z7736 u28 28) u95 95),Z3609,Z3609⟩,(R (R Z4993 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5137 u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u38 Z1718 38),(R Z5759 u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6848 u68 68) u95 95),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3880⟩,⟨⟨(R u80 Z689 80),Z5270,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u7 Z1987 7),(R Z5956 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),Z7084,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5477 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2254,(R (R Z6284 u77 77) u111 111),Z2254,Z2254⟩,⟨Z3388,Z7497,Z3388,Z3388⟩,(R Z4897 u76 76)⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5573 u29 29) u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2507,Z6634,Z2507,Z2507⟩,⟨Z3658,(R Z7759 u28 28),Z3658,Z3658⟩,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5166 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1773,Z5778,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6884 u75 75),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z4313 u29 29) u93 93)⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2091 57),(R Z6014 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R (R Z4816 u29 29) u76 76) u93 93)⟩,⟨⟨Z1082,Z5502,Z1082,Z1082⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6410 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3447,Z7548,Z3447,Z3447⟩,Z4927⟩,⟨⟨(R (R Z1390 u75 75) u95 95),Z5611,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R Z2585 u58 58),(R Z6713 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3735,Z7808,Z3735,Z3735⟩,Z5045⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5093 u84 84) u107 107),Z35,Z35⟩,⟨Z1606,(R Z5670 u100 100),Z1606,Z1606⟩,⟨Z2658,(R (R (R Z6769 u28 28) u68 68) u77 77),Z2658,Z2658⟩,Z3801⟩,⟨⟨Z484,Z5214,Z484,Z484⟩,⟨(R Z1839 u52 52),(R Z5812 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2954 121),(R Z6912 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4643⟩,⟨⟨(R u26 Z884 26),(R (R Z5424 u29 29) u93 93),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2171,Z6155,Z2171,Z2171⟩,⟨Z3231,(R Z7222 u75 75),Z3231,Z3231⟩,(R (R Z4845 u76 76) u100 100)⟩,⟨⟨Z1126,(R (R (R Z5531 u29 29) u93 93) u100 100),Z1126,Z1126⟩,⟨(R u62 Z2360 62),(R Z6524 u111 111),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3530,Z7639,Z3530,Z3530⟩,(R (R Z4969 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1689 65),(R Z5694 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2769,(R (R Z6829 u28 28) u68 68),Z2769,Z2769⟩,Z3862⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5243,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u38 Z1927 38),Z5839,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u57 Z3020 57),(R Z6993 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z958,(R Z5464 u107 107),Z958,Z958⟩,⟨Z2242,(R Z6232 u75 75),Z2242,Z2242⟩,⟨Z3351,(R Z7267 u75 75),Z3351,Z3351⟩,(R Z4876 u76 76)⟩,⟨⟨(R Z1205 u56 56),(R (R Z5559 u29 29) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2413,(R Z6584 u95 95),Z2413,Z2413⟩,⟨Z3615,(R Z7742 u28 28),Z3615,Z3615⟩,(R Z4998 u100 100)⟩⟩,⟨⟨⟨Z290,(R Z5151 u84 84),Z290,Z290⟩,⟨Z1727,Z5763,Z1727,Z1727⟩,⟨Z2836,(R Z6857 u68 68),Z2836,Z2836⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨(R u80 Z693 80),Z5275,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u7 Z1995 7),(R Z5976 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7091,Z3071,Z3071⟩,(R Z4780 u76 76)⟩,⟨⟨(R Z1047 u29 29),Z5482,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2258,(R Z6363 u28 28),Z2258,Z2258⟩,⟨Z3417,Z7516,Z3417,Z3417⟩,(R Z4906 u84 84)⟩,⟨⟨Z1341,(R (R Z5580 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u57 Z2522 57),Z6652,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3677,(R Z7765 u28 28),Z3677,Z3677⟩,(R Z5028 u107 107)⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5174 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1791,Z5785,Z1791,Z1791⟩,⟨(R (R u120 Z2928 120) u128 128),Z6889,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),Z5294,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2119 121),(R Z6036 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),Z7145,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4820 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1101 u30 30),(R (R (R Z5512 u29 29) u93 93) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2308,Z6428,Z2308,Z2308⟩,⟨Z3458,Z7583,Z3458,Z3458⟩,Z4932⟩,⟨⟨Z1427,(R Z5617 u107 107),Z1427,Z1427⟩,⟨(R u116 Z2599 116),(R (R Z6721 u28 28) u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3741,Z7823,Z3741,Z3741⟩,Z5053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24746 ok24746)
