import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s13833 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 891802893152731172) (lf 155653) (lf 155653)) (lf 10994466657705893576714) (lf 57181383196708) (lf 102261292744758)) (node (lf 2214731789) (lf 531458844581576742) (lf 16712122552) (lf 116555749425228)) (node (lf 13745439023113) (lf 13893165251) (lf 981868287690637336) (lf 7453178234893030866952)) (node (lf 53328528777241) (lf 14698569875) (lf 85769423978524) (lf 855785093665898508))) (node (node (node (lf 2483134469) (lf 104465953521726) (lf 2483134469) (lf 2483134469)) (lf 4228259887) (lf 7584161893) (lf 119854284357686)) (node (lf 1204243) (lf 105015911211163) (lf 3244303) (lf 1008922873220038740)) (node (lf 6789122479188201341064) (lf 5436383241) (lf 837753102030815256) (lf 101164197412872)) (node (lf 123708011454621) (lf 135254024700054) (lf 105561572507692) (lf 7305631310497920057364))) (node (node (node (lf 581639) (lf 936853183077679166) (lf 581639) (lf 581639)) (lf 35737416605713) (lf 62129789796400) (lf 9150449853951027707962)) (node (lf 46732801155093) (lf 1581121) (lf 3260711) (lf 126451354222692)) (node (lf 981886983952621714) (lf 1695823) (lf 1008889886931681304) (lf 5534689831825006821388)) (node (lf 12013887651) (lf 122610245066907) (lf 1008905279020384308) (lf 765694405930991638))) (node (node (lf 85771571798148) (lf 12550824099) (lf 2023543) (lf 954868681635692608)) (node (lf 117110136348821) (lf 15235326147) (lf 7516553227) (lf 5903624711100845686792)) (node (lf 2214846487) (lf 62128917192781) (lf 7084387479601361141788) (lf 8781316788803793485836)) (node (lf 11879637157) (lf 123710025113761) (lf 9150566944242804670516) (lf 855785095008075808)))) (node (node (node (node (lf 286739) (lf 855775195645329446) (lf 286739) (lf 286739)) (lf 12550758563) (lf 127008828350631) (lf 105559827677238)) (node (lf 5435957257) (lf 136902151184565) (lf 69826907979838) (lf 1117015860944044108)) (node (lf 48929945346057) (lf 5436399685) (lf 810731500911099928) (lf 720650713075810312)) (node (lf 87046200935750735069642768) (lf 46734747664404) (lf 1116978477951549468) (lf 7674728317161321299980))) (node (node (node (lf 11074084997) (lf 936857586492899398) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 1663147) (lf 123153758814262)) (node (lf 1812127763) (lf 102816283967642) (lf 3277079) (lf 1117009263874408532)) (node (lf 1269787) (lf 7047159889) (lf 864774699795087384) (lf 855758701897170952)) (node (lf 8264866511433774596240) (lf 66526963769429) (lf 116555749425196) (lf 7231979442191768993812))) (node (node (node (lf 1630343) (lf 891820485338775620) (lf 1630343) (lf 1630343)) (lf 11216124826914795126800) (lf 974899) (lf 954865384040333370)) (node (lf 117108257235091) (lf 4362469408) (lf 3178801) (lf 8456634468)) (node (lf 15944730714125) (lf 14027448523) (lf 1116976278525476888) (lf 6124985642184786214924)) (node (lf 55528894341157) (lf 120410617757850) (lf 98964502659124) (lf 101165136936982))) (node (node (lf 385035) (lf 3557179428) (lf 8523800679) (lf 981890279399964736)) (node (lf 7822230220957885309074) (lf 1613893) (lf 98963563118603) (lf 666607517547266056)) (node (lf 10805829787) (lf 123159329751184) (lf 8486367050803601473564) (lf 7305604284502109274124)) (node (lf 12416508041) (lf 123709957996704) (lf 9150593965840568942644) (lf 855771897110446112)))) (node (node (node (node (lf 1335443) (lf 792726998811541546) (lf 1335443) (lf 1335443)) (lf 24741897609229) (lf 1108012517094375590) (lf 6711509046)) (node (lf 10805715085) (lf 16711688377) (lf 3211529) (lf 126451354222668)) (node (lf 48930482233353) (lf 5973352519) (lf 810731503327019032) (lf 6494019600652427411464)) (node (lf 106113677910173) (lf 14295908500) (lf 105557411676204) (lf 828744804740546580))) (node (node (node (lf 13221601413) (lf 7305793463174249873470) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 69826438291535) (lf 8456536118)) (node (lf 14161191059) (lf 69823350956087) (lf 3244321) (lf 119855223963738)) (node (lf 102815008792731) (lf 1663051) (lf 8265096191712208519192) (lf 882780299661443080)) (node (lf 2617548835) (lf 66526426865689) (lf 119855223881772) (lf 936830093333495828))) (node (node (node (lf 684626317392527492) (lf 107759119564868) (lf 684626317392527492) (lf 684626317392527492)) (lf 105564995960976) (lf 64877763379250) (lf 1035930177333149754)) (node (lf 86321931657349) (lf 106115624272048) (lf 3293511) (lf 1117019159881777254)) (node (lf 17594132365324) (lf 13893198023) (lf 85770363043868) (lf 7010429357724455305228)) (node (lf 12148056197) (lf 15101321423) (lf 9150449850652492824628) (lf 7305631313796454940698))) (node (node (lf 1302673) (lf 101716973740181) (lf 2023655) (lf 105560633278528)) (node (lf 10256524826167014998022) (lf 55531042086981) (lf 7822122132363240767512) (lf 6493929528659879837704)) (node (lf 10671579287) (lf 1745107) (lf 1116978477548535836) (lf 720652912099065868)) (node (lf 828759099600830600) (lf 15504007363) (lf 1116991671688265780) (lf 87967910264864)))) (node (node (node (node (lf 1089541) (lf 855780693203468336) (lf 1089541) (lf 1089541)) (lf 26391299260428) (lf 66528037642343) (lf 116554944118838)) (node (lf 11879456905) (lf 34638576050203) (lf 3244301) (lf 981901273710936148)) (node (lf 88520954929289) (lf 5973270537) (lf 864774695634255896) (lf 882806691161735176)) (node (lf 123708011454623) (lf 16577519767) (lf 1116994970222805036) (lf 7305604288900155785236))) (node (node (node (lf 7231862348606289805445) (lf 7674737351848366751806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 131407076245678) (lf 136347898544182)) (node (lf 7748434236364146507923) (lf 105565935583406) (lf 3309861) (lf 123152819322976)) (node (lf 120409073885339) (lf 119860593516738) (lf 954846692342661144) (lf 891787499989942280)) (node (lf 11476967587) (lf 12691900407449987481624) (lf 136347495727148) (lf 720658409657204758))) (node (node (node (lf 614411) (lf 936859780147445834) (lf 614411) (lf 614411)) (lf 3959873587) (lf 1859795) (lf 105559827775552)) (node (lf 117108257235077) (lf 5033746499) (lf 3252619) (lf 5903588682303826657288)) (node (lf 86321998758028) (lf 1712209) (lf 954848888547098652) (lf 7674512144379207122956)) (node (lf 88859811120685952352403462) (lf 1008928926708908190) (lf 9150539922645040398388) (lf 882790196339834906))) (node (node (lf 1433759) (lf 101167217918100) (lf 8121139288) (lf 1035933475868033088)) (node (lf 10671562903) (lf 116561454579844) (lf 9150287705672744402968) (lf 5903651732698609958920)) (node (lf 14966579351) (lf 1794259) (lf 8486511165991677591580) (lf 765688908372852748)) (node (lf 101166882275464) (lf 57731139018789) (lf 1116991671688364084) (lf 792723701350400036))))) (node (node (node (node (node (lf 286725) (lf 936838889426518052) (lf 286725) (lf 286725)) (lf 10994520702001000833034) (lf 1892455) (lf 1035930175722176566)) (node (lf 3288473613) (lf 531458844581576726) (lf 2039992) (lf 1117009263874179148)) (node (lf 48929945346069) (lf 15503777987) (lf 1008889885857513496) (lf 693629115311538184)) (node (lf 53330676293661) (lf 1744981) (lf 1116978477548732444) (lf 936849886958714892))) (node (node (node (lf 4630683653) (lf 891820490707484740) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 8121032805) (lf 1117012562409111606)) (node (lf 1543675923) (lf 104466155454634) (lf 3260687) (lf 116555749556308)) (node (lf 828750302635278484) (lf 7047159877) (lf 864774698050256920) (lf 7231979435594699227144)) (node (lf 106113677861009) (lf 135254830006422) (lf 116553870311468) (lf 720657310145576980))) (node (node (node (lf 1122439) (lf 104460584681534) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 62129386946608) (lf 954865381221695546)) (node (lf 46732801187861) (lf 35738356162593) (lf 3309863) (lf 1117019159478976612)) (node (lf 1286173) (lf 6376005711) (lf 9150593950447406153752) (lf 5682263784414951669772)) (node (lf 15235113123) (lf 122610245001371) (lf 98962757828660) (lf 7305703369191469744150))) (node (node (lf 9664831620) (lf 12550824083) (lf 8523817079) (lf 9150539929242110165056)) (node (lf 117110136283269) (lf 13624729795) (lf 98961147199499) (lf 828743704423596040)) (node (lf 6375612447) (lf 7584096337) (lf 9150422815860589019164) (lf 675616915825278988)) (node (lf 11208532105) (lf 15101313232) (lf 981883683269722164) (lf 101165807894560)))) (node (node (node (node (lf 1204357) (lf 7674728331454972461094) (lf 1204357) (lf 1204357)) (lf 102266259726498) (lf 135805189808295) (lf 1035933474257109046)) (node (lf 3288604689) (lf 12416622745) (lf 69826371108926) (lf 126450683117644)) (node (lf 18143619751945) (lf 5973270597) (lf 7822230218754297856024) (lf 6272631650169745866760)) (node (lf 87046201075363972919820304) (lf 48384216432660) (lf 1008905279020367916) (lf 936825695286984716))) (node (node (node (lf 13221568645) (lf 108864000032838) (lf 13221568645) (lf 13221568645)) (lf 11879702699) (lf 130857051963562) (lf 126450683117622)) (node (lf 10134659219) (lf 1564735) (lf 3195163) (lf 1117009264277127252)) (node (lf 50031738724379) (lf 5973352457) (lf 954846689524023320) (lf 855758702970912776)) (node (lf 8265006124671624773784) (lf 53332287332377) (lf 1117009263874179116) (lf 855765300040679444))) (node (node (node (lf 9739988966106397196292) (lf 936856480538820676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11216124835161333678096) (lf 811091) (lf 102262098395194)) (node (lf 99516339626131) (lf 106115691389105) (lf 3211569) (lf 136347898544228)) (node (lf 18143888187405) (lf 14027448519) (lf 83571340247064) (lf 6272559594774731063308)) (node (lf 10773132750418740527108) (lf 1826911) (lf 9150422829054728552500) (lf 936831192845123606))) (node (node (lf 385055) (lf 3557179412) (lf 8523800631) (lf 1008911876358930496)) (node (lf 7822230218758660702340) (lf 5704884293) (lf 6711509003) (lf 5682272789415183171592)) (node (lf 10805829783) (lf 15034097808) (lf 9150449837458353291292) (lf 7010483400919983849484)) (node (lf 11879620745) (lf 15101198496) (lf 1008905281033994292) (lf 7674728328156437577760)))) (node (node (node (node (lf 1597587) (lf 792726999885283370) (lf 1597587) (lf 1597587)) (lf 26941055082509) (lf 62129454243941) (lf 136347495530550)) (node (lf 11879456909) (lf 16711622809) (lf 3227913) (lf 1117019159478976588)) (node (lf 88520954929301) (lf 7047094343) (lf 9150395792063801491480) (lf 7305703361494888349704)) (node (lf 123705863954589) (lf 117112082825364) (lf 136347495350316) (lf 675621313871790100))) (node (node (node (lf 11074183301) (lf 7674728344649111994430) (lf 11074183301) (lf 11074183301)) (lf 11745452199) (lf 69826438291503) (lf 1117019159478976566)) (node (lf 10403111059) (lf 69823216705591) (lf 3277089) (lf 1035947769519194202)) (node (lf 120407194837147) (lf 13893198019) (lf 954846690597830680) (lf 882780300735184904)) (node (lf 2885984291) (lf 8120967257) (lf 1117015860944044076) (lf 693636811892932630))) (node (node (node (lf 106507) (lf 936857580050448454) (lf 106507) (lf 106507)) (lf 1466419) (lf 2023651) (lf 1116994970223247418)) (node (lf 99516339658901) (lf 106115624272032) (lf 3227993) (lf 136347898544240)) (node (lf 88521223397525) (lf 14966972619) (lf 9150395794262824747036) (lf 7231790286609372577804)) (node (lf 98967120789636) (lf 15101321375) (lf 1116991671688069172) (lf 855785094605422618))) (node (node (lf 1433745) (lf 99517816152213) (lf 2039929) (lf 1116998268758032448)) (node (lf 10256632915856673923078) (lf 14228693186) (lf 702645111464624152) (lf 828744803935240200)) (node (lf 12819095707) (lf 14698586323) (lf 954848889621086236) (lf 7231862344203410636812)) (node (lf 101166882275492) (lf 15504007331) (lf 98964503035956) (lf 765702102512386084)))) (node (node (node (node (lf 872488965) (lf 96764003287088) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 7584161895) (lf 1117009263874179126)) (node (lf 14026940553) (lf 34088820293674) (lf 3260685) (lf 981901275455766612)) (node (lf 88520954912905) (lf 7047012361) (lf 1116976278525100056) (lf 891813890416492552)) (node (lf 106113677893785) (lf 135254830104774) (lf 102263037575212) (lf 828750302298767380))) (node (node (node (lf 73735) (lf 891817185730150462) (lf 73735) (lf 73735)) (lf 16040452263) (lf 62129856913489) (lf 7822284280641524072506)) (node (lf 1220629) (lf 105565935583390) (lf 3162407) (lf 1117015860944076896)) (node (lf 837756402579759250) (lf 43985633099844) (lf 981868290106933272) (lf 936823495189987336)) (node (lf 12013838499) (lf 1794139) (lf 1117019159478976556) (lf 7305649325995941199894))) (node (node (node (lf 1155085) (lf 114356189331536) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 1859763) (lf 1116998268757835840)) (node (lf 117110136316053) (lf 13356277955) (lf 3187075) (lf 630578720528236552)) (node (lf 87971467526284) (lf 6510223439) (lf 85768618295324) (lf 666609716570521612)) (node (lf 15503515811) (lf 1843297) (lf 954862085505450036) (lf 936833391868379162))) (node (node (lf 1695903) (lf 99517749035156) (lf 8121024600) (lf 1116998268758130752)) (node (lf 711652314142883974) (lf 116561454579844) (lf 702645113209454616) (lf 6051225685288554807304)) (node (lf 14966841503) (lf 1728707) (lf 9150593952646429409308) (lf 765688909446594572)) (node (lf 101166882259080) (lf 57181383442500) (lf 98964503134260) (lf 7231979450987862016036))))) (node (node (node (node (node (lf 155659) (lf 90166933520420) (lf 155659) (lf 155659)) (lf 10994520700901422022666) (lf 61029942616103) (lf 1116994970222805046)) (node (lf 2214731785) (lf 12953526453) (lf 69826908110942) (lf 116556688949324)) (node (lf 18143619768329) (lf 15503843527) (lf 1116976278525018136) (lf 8781343808202534502408)) (node (lf 53330676293657) (lf 48384216547396) (lf 1035913683719208988) (lf 7231979437793722482700))) (node (node (node (lf 9463472261) (lf 936856486981271620) (lf 9463472261) (lf 9463472261)) (lf 3154468903) (lf 8121098345) (lf 119855223881782)) (node (lf 1812111379) (lf 104466155454618) (lf 3293455) (lf 1117009263874310228)) (node (lf 828750302635278472) (lf 5973254153) (lf 8486367048604578218008) (lf 7305766411889671651336)) (node (lf 123708011454617) (lf 1108007568218308758) (lf 136347495530540) (lf 855785094202769428))) (node (node (node (lf 1237127) (lf 7674737355146901635140) (lf 1237127) (lf 1237127)) (lf 62126769446929) (lf 974947) (lf 954865382295502906)) (node (lf 86321931657363) (lf 4362584112) (lf 3162411) (lf 126452293746788)) (node (lf 18143888236565) (lf 7449731147) (lf 1008889887871205400) (lf 5903624713299868942348)) (node (lf 8338730055520019054755) (lf 122060489244874) (lf 98963563135028) (lf 792716003695263766))) (node (node (lf 10470162573) (lf 837768498751226002) (lf 8121147495) (lf 954868682575216704)) (node (lf 6641530511650192507012) (lf 15235342531) (lf 1008905279020367879) (lf 7231790284410349322248)) (node (lf 2080595991) (lf 15034097870) (lf 837755301054070812) (lf 7010456379322219577356)) (node (lf 12416589991) (lf 123709957996704) (lf 1008905279289163828) (lf 101165808025632)))) (node (node (node (node (lf 1335429) (lf 936839988938145830) (lf 1335429) (lf 1335429)) (lf 26941055131685) (lf 1108016365720846534) (lf 1116998268757737526)) (node (lf 5436088337) (lf 16711622837) (lf 3252619) (lf 7517012044)) (node (lf 48930482233365) (lf 7047012421) (lf 810731502521712664) (lf 738665111585325064)) (node (lf 87046201075363972919787536) (lf 117112149942421) (lf 1116991671687872556) (lf 76972793987084))) (node (node (node (lf 10000375941) (lf 114361558171728) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 1957999) (lf 7517012022)) (node (lf 10403094675) (lf 35738356244535) (lf 3178785) (lf 119854284439642)) (node (lf 85231410240267290920763402) (lf 7047094281) (lf 1008889885857775640) (lf 7305793433487435923464)) (node (lf 8265006124671624773776) (lf 8120901717) (lf 116556688949292) (lf 7674728321559367811092))) (node (node (node (lf 10268778629) (lf 8191291225207982391364) (lf 10268778629) (lf 10268778629)) (lf 12953460911) (lf 811059) (lf 1116994970223149114)) (node (lf 117108525670547) (lf 106115691323553) (lf 3244337) (lf 1117019159479058534)) (node (lf 17594132414484) (lf 14966989007) (lf 1116976278525575192) (lf 6493920523659648335884)) (node (lf 88255274414894044026257412) (lf 69825498701915) (lf 7822284277342989189172) (lf 7010483408616565243930))) (node (node (lf 81605370723245044590002182) (lf 3557064724) (lf 16712130791) (lf 9150593972437638709312)) (node (lf 7822230220957885309060) (lf 6778626117) (lf 7517011979) (lf 5903633718300100444168)) (node (lf 12819112095) (lf 1728595) (lf 864776898818342940) (lf 7231844329804901122060)) (node (lf 12416491657) (lf 6913040483) (lf 1035926877187637300) (lf 882793494874718240)))) (node (node (node (node (lf 1597603) (lf 7231979454286396899370) (lf 1597603) (lf 1597603)) (lf 26391299309580) (lf 66527500755045) (lf 981901273039798326)) (node (lf 14026940557) (lf 1116998273120764056) (lf 3293449) (lf 136347495825484)) (node (lf 84122774184073) (lf 5436399625) (lf 810731504266543128) (lf 792708307113869320)) (node (lf 106113677910169) (lf 14967005383) (lf 8456159276) (lf 7010456383720266088468))) (node (node (node (lf 13221666949) (lf 882809986475393086) (lf 13221666949) (lf 13221666949)) (lf 12819226795) (lf 16040911055) (lf 126452293746742)) (node (lf 12013756563) (lf 106115691405487) (lf 3293473) (lf 119855224062042)) (node (lf 102814874558611) (lf 14698537163) (lf 954846691403137048) (lf 7674737322161552801800)) (node (lf 2886000675) (lf 6510288921) (lf 126450683117612) (lf 693636812966674454))) (node (node (node (lf 221195) (lf 936857581124190278) (lf 221195) (lf 221195)) (lf 3691421747) (lf 2023635) (lf 1116994970625966138)) (node (lf 117108525703317) (lf 106115624206496) (lf 3318163) (lf 5460866824533992112136)) (node (lf 87971467575444) (lf 14966972615) (lf 837755296490635292) (lf 7305577262904345001996)) (node (lf 10847144907794593103878) (lf 14967070927) (lf 8265096207105371308084) (lf 7231979445490303877146))) (node (node (lf 1695889) (lf 101716973625493) (lf 66528373178456) (lf 105561572802624)) (node (lf 10256632915856606773254) (lf 116561454579844) (lf 8486204919017992585240) (lf 675614716802023432)) (node (lf 14966579355) (lf 14295916739) (lf 9150539909450900865052) (lf 738667310608580620)) (node (lf 96768164659336) (lf 1859779) (lf 1035926877858742324) (lf 765702103586127908)))) (node (node (node (node (lf 1409359877) (lf 909831590682116158) (lf 1409359877) (lf 1409359877)) (lf 3288719403) (lf 8121032807) (lf 116556688949302)) (node (lf 14027071633) (lf 34088820293658) (lf 3293453) (lf 1008922871475208276)) (node (lf 101715094446217) (lf 5973352517) (lf 83571339870232) (lf 936849886690279432)) (node (lf 123705863938201) (lf 122059885166742) (lf 954868679756480556) (lf 7010483405318030360596))) (node (node (node (lf 188423) (lf 891817186803892286) (lf 188423) (lf 188423)) (lf 16040583343) (lf 62129856913457) (lf 864793389747929146)) (node (lf 29139004497941) (lf 105565935485086) (lf 3211559) (lf 1117015860944175200)) (node (lf 981871590655615122) (lf 43985633099788) (lf 1008889886126374936) (lf 936823496263729160)) (node (lf 15235063971) (lf 52232909840411) (lf 136347495825452) (lf 738672808166719510))) (node (node (node (lf 42334217805837) (lf 1071971067906293840) (lf 42334217805837) (lf 42334217805837)) (lf 12148170915) (lf 1728691) (lf 8265096213702441074752)) (node (lf 99516339626117) (lf 13624713411) (lf 3219847) (lf 5534689829625983565832)) (node (lf 1302559) (lf 6510223437) (lf 1116978477548355612) (lf 8191020978444014092300)) (node (lf 15503581351) (lf 53332689952801) (lf 981883681524891700) (lf 738678305724858400))) (node (node (lf 1695919) (lf 101167217803412) (lf 2040054) (lf 1116998269160849472)) (node (lf 1253401) (lf 14228693124) (lf 83566507950104) (lf 6272586614173472079880)) (node (lf 1318945) (lf 1728659) (lf 1008892086894460956) (lf 792710506137124876)) (node (lf 1400875) (lf 57181383442468) (lf 1116991672091082804) (lf 855774096133701668))))) (node (node (node (node (node (lf 286731) (lf 7231979452087373643814) (lf 286731) (lf 286731)) (lf 12550791339) (lf 61029808136231) (lf 954868679756480566)) (node (lf 3288473609) (lf 106115288703129) (lf 69826908110910) (lf 1117012562409111628)) (node (lf 48930482233367) (lf 1035941177349128326) (lf 83571339788312) (lf 828750301493461000)) (node (lf 87045020344130017658339344) (lf 48384216547348) (lf 1116978477548830748) (lf 855760901994168332))) (node (node (node (lf 10000343173) (lf 107764488405060) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 1958059) (lf 1117015860944044086)) (node (lf 5570207763) (lf 104466155389082) (lf 3227927) (lf 116556689080404)) (node (lf 828750302635262088) (lf 7046995977) (lf 864774698855563288) (lf 7674701293364533772296)) (node (lf 123708011454609) (lf 6510288981) (lf 1008922871206674476) (lf 101165002588180))) (node (node (node (lf 1368199) (lf 891820484265033796) (lf 1368199) (lf 1368199)) (lf 11215908654132681342992) (lf 974931) (lf 9150539925943575281722)) (node (lf 99516071190675) (lf 4362584096) (lf 3195179) (lf 136347495825508)) (node (lf 18143888236557) (lf 7449862223) (lf 83570400722968) (lf 6051198665889813790732)) (node (lf 1351717) (lf 122060489244826) (lf 1116991671687888948) (lf 101165136805910))) (node (node (lf 10470137988) (lf 1482805) (lf 8121147447) (lf 981890278594658368)) (node (lf 7822122132367603810436) (lf 8338874188302428700867) (lf 1008905279020367883) (lf 7674512142180183867400)) (node (lf 4228112407) (lf 14027440272) (lf 864776897073512476) (lf 7231817308207136849932)) (node (lf 11879637129) (lf 15101313184) (lf 1008905280094470196) (lf 855771896036704288)))) (node (node (node (node (lf 1597573) (lf 91266445148198) (lf 1597573) (lf 1597573)) (lf 26941055131661) (lf 1108016365720846502) (lf 116553870311478)) (node (lf 9731940489) (lf 12953526425) (lf 3318163) (lf 136347495727180)) (node (lf 48929945329673) (lf 4765294601) (lf 8486313005409049673752) (lf 738665112659066888)) (node (lf 87046201075363972785569808) (lf 14295908548) (lf 102258474139692) (lf 5903633724897170210836))) (node (node (node (lf 11074117765) (lf 12348883032) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 69826572574823) (lf 136347495727158)) (node (lf 12013707411) (lf 69823350956091) (lf 3211553) (lf 1117012562409193562)) (node (lf 85232590831888008332066826) (lf 7047159817) (lf 83570400526360) (lf 7674728314962298044424)) (node (lf 8265006124671490523280) (lf 5973385241) (lf 1117012562409111596) (lf 882786897804951572))) (node (node (node (lf 10268844169) (lf 936856481612562500) (lf 10268844169) (lf 10268844169)) (lf 12953460881) (lf 679987) (lf 102263037919290)) (node (lf 117110136283283) (lf 869299194036617376) (lf 3309873) (lf 126452293828710)) (node (lf 15944663597068) (lf 16040730831) (lf 1116978477548273692) (lf 828743704692031500)) (node (lf 12148056227) (lf 15101321435) (lf 8265006135112823734324) (lf 7231844337501482516506))) (node (node (lf 1187975) (lf 101716973740197) (lf 2040055) (lf 1008911878103760960)) (node (lf 84022336846697872777953286) (lf 6778691653) (lf 7084252369413516525592) (lf 6051207670890045292552)) (node (lf 14966595743) (lf 6107603027) (lf 954848888547278876) (lf 7305631306099873546252)) (node (lf 12416589961) (lf 1892579) (lf 98963563511860) (lf 936836690403262496)))) (node (node (node (node (lf 873787397950718084) (lf 7674728333653995716650) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741830492172) (lf 7047274597) (lf 1008922871206674486)) (node (lf 10805715081) (lf 1531963) (lf 3195149) (lf 136347898544204)) (node (lf 101715094462613) (lf 7047159879) (lf 837753097467379736) (lf 855785093397463048)) (node (lf 123705863954585) (lf 16577716423) (lf 864793387331960876) (lf 7231817312605183361044))) (node (node (node (lf 13221798021) (lf 882809987549134910) (lf 13221798021) (lf 13221798021)) (lf 16040452267) (lf 16040911023) (lf 136347495825462)) (node (lf 14161240211) (lf 106115691405471) (lf 3227941) (lf 1117012562812010586)) (node (lf 120407060603027) (lf 14698504387) (lf 9150539907251877609496) (lf 891787498916200456)) (node (lf 11208532131) (lf 8120901657) (lf 7517012012) (lf 828750302432985110))) (node (node (node (lf 352267) (lf 108858631192646) (lf 352267) (lf 352267)) (lf 3959857203) (lf 2023603) (lf 954868679756578880)) (node (lf 99516071190661) (lf 106115221553312) (lf 3285391) (lf 5682227753418909384712)) (node (lf 87971467575436) (lf 16040845519) (lf 864776894657511452) (lf 7453151215494289850380)) (node (lf 10847144912193109417990) (lf 14967070879) (lf 954862084565925940) (lf 855768598575562778))) (node (node (lf 1695879) (lf 101167217918116) (lf 8121139304) (lf 9150620994035402981440)) (node (lf 10268893331) (lf 13222035588) (lf 702645112269930520) (lf 675614717875765256)) (node (lf 12819095703) (lf 14295916691) (lf 1008892085149630492) (lf 738667311682322444)) (node (lf 101166211170440) (lf 1859747) (lf 9150620987438333214772) (lf 792723700276658212)))) (node (node (node (node (lf 1409392645) (lf 999903583229689918) (lf 1409392645) (lf 1409392645)) (lf 3288719399) (lf 66528037642341) (lf 119853479051318)) (node (lf 14027202705) (lf 105015911276699) (lf 3162383) (lf 9150593983432754987092)) (node (lf 101715631349897) (lf 7047094341) (lf 7084387477402337886232) (lf 101164197281800)) (node (lf 123705863938193) (lf 135254830104726) (lf 1116998268757737516) (lf 7231844334202947633172))) (node (node (node (lf 319495) (lf 936853182003937342) (lf 319495) (lf 319495)) (lf 1450033) (lf 62129789796432) (lf 8486367067296275890234)) (node (lf 46731190542357) (lf 105015844126878) (lf 3227943) (lf 1117015861346893920)) (node (lf 981886983818403986) (lf 43985633050636) (lf 8486511163792654336024) (lf 74773770731528)) (node (lf 11476983971) (lf 51683154083866) (lf 136347898544172) (lf 7305676347593705472022))) (node (node (node (lf 80999653353768227677749252) (lf 130849266532440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12148170899) (lf 135255098540210) (lf 954868680830386240)) (node (lf 117108525670533) (lf 14161584323) (lf 5100634123) (lf 5682263782215928414216)) (node (lf 2214846491) (lf 7583965261) (lf 85770363125788) (lf 666609717644263436)) (node (lf 1035923583015338118) (lf 53332622901328) (lf 981883682330198068) (lf 792721501253402656))) (node (node (lf 927837191354318982) (lf 34638307581975) (lf 16712122552) (lf 981901273039798348)) (node (lf 18143619768341) (lf 12027736546106338197510) (lf 837753097467297816) (lf 6493947543058389352456)) (node (lf 35736342732825) (lf 14698569923) (lf 1035913683048103964) (lf 792710507210866700)) (node (lf 90067113590792198824411146) (lf 55531914428452) (lf 954865381221548086) (lf 7674728330355460833316))))))
set_option maxRecDepth 524288 in
private def p13833 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x41c379494181fe1bca3cdc79b020a042c3c8479b8f3604043db40f581ea0762443c2b1110d129610f84a4927f10d41f7840c86730b7419c48f191e20fa249ec447070d24ee176842307f524e61fe844508ed24de2318474926b055c0aa802d00c524ce20b893187da0fea481c90304d524be12f80cf04f5127e0188066844b089424f47cd86c20f7a3cec1a505ad1e5605d83888ed7119c23b476584aa09aa1a2c3730791070e0e187d285b30d1416c879d02921daa1a2c7cd0f2a052c3b242d9828a051c3a841c38f02051c3f041c18382070c22f4041868a0b64203804081af035c13e492d805a247a495c46508ed24a62038856924f107c20042e586f60e5c172845e924b0dbc1c3490f84860b12450c339085504b60b280a90259028e05180a90e85225e0b6807e898f00f444b41ff843a091c26381fe86a30d4448740f382c22284079492385420d92490c05d067d247e0498062923b247416b445586ae1152486c1a51219247646c83ea92370fb41fe49198522120a48bc0d304f1245606d828704f103b6056813a81d303b400580e8922708d415e491186e60e3a487c2e3060d24361f583e705ae2364169490b80a6015c0e4821685fb11341ff42f385e6003c17e4909812a018a483c25504d124161b98390920711341fd428384aa0ac4141490186e20e4247fc1a105a523f6174838e91f7094c135447988c611e247cc44507f523de1b983c491eb04e4479c379078d23c60cf819300fd23be070827a916708d415088b287ab01641a2849e835b02740d643c187aa0de41e240b7878202da476c07507de233a475c0b504b604ea474c379079e0f12473c12701f5132e1fb84ca91cb08bc12848e386960c1a470c371071d237e024807e91bb05e407d43e1803600ea0d6c3e10359236e15b807e91b308bc0bd856090f305ec43c48d781ce03b4057827691ab0d5c4674879847a21e214dc2570535234e0e988d1802a0bda124c21f080a10f412481d48313127c0c448cf847a10e2462c1bd03a5229e01484a2910302ac07d44db815203c226cc4930075135e16d82f88403015c10681b304010b7e17082df08bd130611e82bc8953020c010821309ad03d626084a901e9080610e820089af014c45344a5807e129226ac0270945092e110824a85ff012446241b5844a06d2025c32b110100ee01d804a825b0154096420580ae0812097c055025d017e029805e8083010417f41d9807e07620ebc03f03ad03d601e80f481e300f407840f3807a03ca077c03d01dd080e02b820289a7136426944b789b212da24fc4db093d12e626a84b88967135c25944dd810a00ec26e489588de11fa437c09b10dd21d604e887483bf011c0ef430780920c1a07dc04501f5218608b88be898b011c4304201898a080226ec4dd0095044e0b5804502262252265c3f5002d131e26584c680a30094021808f00a1233604e8368919702741b348c980a6020c109802100bd075601f81d4918f025c251c04300a101b6251806c8b4300fc13f85a0918b027c1a5807e8ac3027c1a6807e8aab155415885609187093403f48c1813201fa45dc09500c9227e45d818c8b43227c0364597845e0afa017c02f00cd127e24f806c8b23165c2d082b30b21129625281d484970b0c125489f913e075a45fc0ab1155137626e818683ff015c0ff48bd855e0b1245dc8a3096122e60d283ea8993095c13544c5898a132412348b785620b1245ac1a105a922ce0b982be84b30964159829c9163095c14e48a991520b5a030c08f00c122ae022817701f512fe26c84be89bb12c4249c4d90925123601e848c897b095c13444a780f60afa250c17b0749123603684a1091a129c07a411b804e046a24bc4dd092d06d602b803f036a22ac10084bd115f1374263489f913e12fa456c03100c50186012806089a3128403644c38986135426848ab836a0752454c16d057d229e02f8247092e132e26e84ca914b0d2403f48a1914201b2267c4cf00d9228e26c84a69143129c44fc4d90941133e25184a901dd123e24784ce913300f444c489d84720afa255c4dd09550626256818891370afc11782d6913302a444bc06d0942123425380f0912b02ac07d44a5898601b424784a4912702cc0a0489180e2223e03982be911b11a424342bb88c611da15cc2bb00f20ae2445c42508e9068e0d18889849e0b5a442c3711109221e2358488910b03841c8488386e203541c8469384b6036c13c436b83420faa1b2c23504150a061b2807506d506ee23582b1050106e60dd81b905510e8e17183a28d23044c05580e48d171a2c3488413083e1a4a348c695082a1a42345c68f0d1a106434544bb89761cec18987368977220439e83170e69092612484bb0993136c264488186520c4439c487f809211c4183411b8086025c08d80508953135c254487d84b609da0dec1bb037a117a43dc46f08f921e61ab807e90ef114c22c839e835311b42404119812e05ac08c81a8835f02ac07341ab835e01c40d5487587c20d341b44455846210e21d1c35106710e761d18455073921ce1cf839d08e221c2435c2dd10d521c61a5804905b60c1a437c34b06d121b60b783e1069a0f62435c349067106fe0df820a816f02dc09e486988ce11e2433c37506ee005a432c2430885218e12c82ad053521860df823303bd1a261af83630d11) (q (ReplayFast.packedGroup 6 0x99600a801304ca0b7a077c161113e03ba1cac17d072a0fac14783e705ae0d34021824d07a601fa27ac57909ea06142b4418189f619bc29481810ad913ee27d857d02fe151227dc185030613ea26fc03703a5133e4f88017018e09e2208c3f106061042261c45d08ae0e7a1cac02b0945057e01b8792825f0e5c1ca81c0814b02940af812e880f04143de401f803e137a0ebc03d099d010620380410986075a0b2c05502c90bd601a82f48f4f097c13c471f817e0e1a080c7a70e3e04043e349a9819a226603b801686fb0cf444c40b980ee265400b80c5026a0df405c408f811e018a248c4ab0921268e0d0815a8a2f0abc28b43c1878a0f241e0817500fd189e4d88626928305a40a0481193ee19f2173c017026a26a207bc37b05cd02e607b80b88f371e6c38389410dc51fde1b889a28fe7083416244bb88e212ea3bec14102ad1de60bd82a48eeb1dd4408877d04221fda3bac775041a084c3bc47758eea083c3f9458f85620abc2c7429d855e0a72115c22b041527e612d8278816705c405980fa8f7305cc0a047a384b627123c9c2dd002d1ba63dc87a30dd204143c947b98e121bd408587b88e1303fc080870893630ecc4d8428388d60a0a4fbc655055a18e24f6c133078d26d64f689b493eb0b6c4f8471b86260cb438d49f38196005a4f8c25d04be005a4f7c5b3074e16aa4dac641056618322a1c9b50a860ed434f46bf81c209f2350c6bf075a1a82336c0d304f9189e313861a8cbb197433183a70cd919761d6865c8d7f1aac1d386be8a430ab4290463b8c760acc30349ed85620abc30249eb815e02c422f49e9815a055a4f3c35d05d60e9c42548db856a236a4f2c3af0a75103e238840e93c70e8446e839a8beb105420f85f493c3064c0a98912857b01cc03882bc8d9b105c36649df93a609da47ac3cf11e927762de81c90bf1276e158890e93b321a423c8630881b0c0c20649d788e2117c4b3c3f112cd27560e489cd84da09a405d844d139a0e4a4e9c1cf03a2005a4e8c46b1349085e0e48216939f04a40aa454b9106152a276c447077d0eae1d580c109d9120623782930901273617483fe8893112424449cb884210fa1a2c139068927260608764938f0e7c1d0835507b127161438916938701c448949c190d218924dfc28d08fd00c6018815892270aa448982a4937b10bc22049bb84560a8a2e2c8690b89049e1478126937305540ac809100c526de01581f4936b0ebc2a146a187661a82313c3a70c4d19761d9865c936726cc2f483a70bb126ce1d983ad0ba926c61d686168a87150c1d38536935f2654151446588c611924d6c46708e926ae0b6815493530a944cac26104c6005a06ac0d51329269e226826892d3005c1308968934b0f3424449a388e225a24d0c32906460c5c422499f88461daa4cec47108bd266e1b9838f120a0b744ccc03505ed265e3b280bb072126560cd815a85fb0bf4134446588ca119c31a4993924a1aba4c8c2f1089d263e3b2862e930b0eb44c2498d875a21a24c5c1a507cd26260e48906930f12dc0e548f3825223ca227c44f0711261621189369307044c1ce453d830605fc29e45238a46159a4c0c07b057925fe05680e492fb02ec264497b86f6005a4bcc8690c6125de05d826a92eb11ac158848692e711c41cd4971818613222fdc5fb075a11e24b7c9250d592586224847692670fb420983fa925711bc22f44bb86fa117a025c4bb0095249e157864c9237030c3b2490b81860e1a473c58701861aa2446c42f111903ce01e80f2913b030c13647d1855e0b1a39cc2ef124d148e0c085228b93060c33d44ed870e113e227826a89d7118c23385c889c705e447344e1882a24aa26fc08b12c1135617689328983026c26a433d8e721f42125c08b049508ce0bb889c842f104c48d41ad82f613020b7c16f035902de0ba80b6837f08cc0df4053867a13b427184e10392014c02b821709c10cf627184df00a6016419e44e983420fa226fc4eb1216137a271c4e300b2014c274833d86be0cf24aac3e307ce044c439476f88b610421abc35702f60f6220dc4210836109436144bb8ede12ea025c76f0e7a012c39f476f92aa1dba4b6c02701560454073496b82ea03b24b4c45f05be259e1f98016836f06dc0ef445184aa11424b0c14b12c1259605d8900898f058404584c692c7058407849618426017a164c2430591257e163824687ab088c1ea44d989b212c24aec3cf0279011e024804708e210424adc42f056222324abc31706461cb23e8c7d1108e0cbc42447d1864a1f4239cc30f06360c64428407780ee255c39c4959839209b24abc06f12ab0c6418d831510b51ce603b804900de1dba03bc049008601bc25d87390092010c25d873f0092010c25d83110e7901be03b806f06cd21ae1e7886a92a71ce418587329133226439b4951851e03924a7c48f048d253608381610319252e10782130e151c46108871091331cc4186873e8fa30c9c42b4449889209aa3b7c76f06560cb442b476f90a60cbc42a445388b2114c1d04769861e209237cc6f90fa205243b746f9829605143b4448588c61212252c1b1094905960b288988dbf0dbc1c246d98dae1b8436a81470dbd1b5e36b86d902921be236bc14b028a1b5a4a4c1c90801251e38d8823862a0c8441147dd8f7a1c3408287dc928b10bc24249438e3e) (ReplayFast.packedGroup 6 0x147a01ec03d102608443fc403d8426083c3fa400984620942003c25b04f500163af800501ea1b52002c4d9097201b43b0804300d21d6404d8005007a0d2c03f874700121d7c21e821b010e001c3a284050362075412484bf041a13343a5824b046a1d42036c04300d21d6404d8005007a0d2c03f8087047e001c3a28237047a1d4416184b9040101a63ad83290ebd016611681de801300243a440558812102c22f403d862e1d52002c15d007a1d242bc8759011203bc36a80070e8a00143ae817902f605d43a087510e86028c113827f00aa01640eb835b01190166002875d02f21d0407786d5000e1d14083875a800b03bc36a85790eb201c400280fd094600ac3a9831f0ebd00162bc875901de1b54003874507ba0d0c044803d0e9200fc0ae80050e8205dc0b887510e86089c02a806d096601a40c640058af21d641a180ef0daa001c3a2808902ce1d5401e8749023e05cc3a8822704fe001420183510eae0164079411f81de1b5401e8749023e087c26c411f8e8615e43ac834301120592077c5790eb20cb43af408d81de01a616184d8800b00f43a485790eb20224002815d044e1682002c5790eb2022401e874900aa01a43a1817102e61d04002875081130224046811e82cf15e42698758810f022c043811f8e8a001c36a403d807a1d7c07ac32f0eb500f636a800983d21d3a003c007023e00ac46340078ebe1d4c191875a800b059c01e827f000a134424684bf00120762002c005000e03d226dc0431181047e08f874e89b31d340f7874e89a70c443ad44b983da1d3a18bc75b062e1d7a25ac4b50e620c5442544b586120c3c39d44b18a860eb41db83b30a6112be4938672813b027432882ad0c6912ae3188675055a193a254c4a90c120acc31e44a985620abc300449d813a0ac41578602893716442c78595055a166a24bc4290a4214a20dbc1b703f510a6214851c892b1f8c38381090f6d124e4da88108223042408781110f1d123e331856b018617420cbc19707c910a628b8518827702d409d44278c3a19241568664880f06143e843e1863e214a1eac37113390eee0bf814c80b71be402d43b988ae1dba1cac3c909f60f121c1c16309b9025e04b88a686a717d42f684190bdd0b860d083e68597077c0f842638af6030c34f42218d4a0e9c35d421d875a0ecc34e420588d60acc244420388421aa20d9c549084215320c7c513039215220c5c5750182154a093c19b024d05861e4896b078904be0e48938825b003446840f182ea1de2075c2a904e2098c07540a985860884254408f883e15fa012c025011d02864808035071d027633c863f0566182a037c3e3013a0f9a02fc05f029205143b6405f8ece052c3e7405b8eaa1e840a38798800712e424e400185820f6c1ca821d12020d4c000806b00be0384037800313f60b2c02d801a80df00d4469406b9286044408287c680bf27dc0008353043a0e5416083db0036017c0be82d71202000407e803504ea039400884de8037006c08881050f89006e00d86f080bf016c001c0030222101a02dc081119212a424d806b0966062a00dc1070e29000e38681070ddd0006037800105820f6c10e8081031e12bc24b84ab06a605f448083eb07ce0d341ca866f05ae0b5405082970036000c464805b025a080c05682a103660eea02dc7c50de20c643e14003852e12ac04080031166080c09687bd0dde0c643dd401b806a09d44a84003852e016c24b88af00be000c00d82050e1502861f383eb069a19bc3da82d480b7016c3ba80a10e1e0c64400406f87aa05f448083eb07ce0d3401a805b019a055c0ba866f00de22d417b8367002a01cc49182e1119e0afc14f87f681430c5c197894b0e2500060008081043a0b041ed818f00361362000c17d12020f9c1f583cf07a621c416d834d10fe012416083db043a02040c784af092e12c426988a306a60e341ca805b07060f840ab84270772000405080c912c61bdc21184f280030b6c1a6887f009200d404080170152058400040a985b6012401a8017069a21fc09781bd0dde19bc1dd400181e20004054805f025e06f437e82110df5109e37a870302c2136a1f0c035015a25a40a043d582fa0f9c43583ea86a705f448083e706a602ac08bc11711b90d4e16983e702f201141a943bb80422324388805e86a70fac1f382d7045e15820e0c1c104150ce61a98338843b08744804247877604f210ec9fb072a050c0a3856902fa0b041f3834d02f619bc4fe829705ae080c056895c8367218401a821d003602040d981110632253401d818d0f861efc24a806b041e253a0d9c01b010206cc01d818d092a01ac0b0848f0f8a1f041078246836703f408280e50f8a1f0413a81b30f79087600d8861010212c425a8493091e00ec08881050f821f14107821d048d0b8621582e105ed080e430808107b61bac2be803d02c2063425884af095a124c45783e10dfe080c37e8429084e1c041ea87048407083c10e820293fb05f41f3856913f61ed60bd834d0f670afc03983668dd71ecc375832f0f6915f62be8703020a1eca4fdc17d07ce05f42b4834d0cde0b524a8c2f7002625424fbc56902fa26c61f3889f869a19be04f83668afb044408386ea8af301c403d83668ad305f41f544fb82ea04ea1cac17d072a07fe04d83ea836706cc10681fe84031d343a382010e95))) (q (ReplayFast.packedGroup 6 0x2ae238837101550dde1bb848c80f701e403d4185830a14f4291866a877b096c1de419787a6065a161c46f058507661bc81d88acf19444f741858ace13cc0c285768ccb209c4158309105919461d683b30b4d193e01a88d68c9720f4395830f106d14e615d85388a570bbc176852a81af074406b46438562208229cc3ad076e14e22cbc2ef0c1d161617782ed0c85150e1b8890106c2033c2a1455f84b627e406785688a6b0eb41db85348a3b0de42a144d183a200d413e44cf8b92145c13e4475860618a2223c93708ea111c233851d0c3a13442af41dd83ba0942008c28b0a3200421bac375095112ae0d089e9134504ce03881328023133c00884a8882b1b2420a86ce893b05ec2cb43bd851612ac4fc408f877a106404743bd8b0a10542c0401d8fa6207438b881f0fc21e941de801c813b127404e40ed81da09e2324c64b03a2073c324462988ba097c4f143a98c520ea430e464b84ee09f406e85188c93125428c82788c7f08bc4dd463d92020394300409381260afc45a460387a6086a1ebc71b0e3a0c6c414413b86e20f141e4860307ae04ea055c9010c020c0c055463581d20012305c2eb0d191686145825b10fa27e40e781d1018e15542d04533876e0eb4299453f93d6039a27ac2d307ce13741f5418380b60c6c18986d70dcd05fe27a817f030614fa304c00b00c50e961b883a482670644099893482c30dcc0b0460386e6117a2e4c0e30b9118061b082f711c117d601b89b68bdb05ec03f45c9819e22622d4c243117916860ae899c8b370dec2a141a7834e22222c8c0ad01cd163e182893e8aff0a3c0b8457d851e1e7208bc471022d137e14784de8adb0fbc1ea4001800224022b5c2b313a1086e1b8821b1201000647080bb029a00040a74453879e114a125c977120105c60d0824b05c1048e069819d02aa05c40914435886a10dc03f456986e2150a24bc4b50855056624b8158868b266c1a2456581c227e2132c26505ed006e00d87de8ac3266c47b423183ee07cc04c84a2841f08c410744db83e6136c0fb455782e626aa294c24f0a5101de0498064802f01dc00b40c980ee03221bbc07706ed021603b808483b301dc0ec424b80ee092a0aec07702b9155603b89668a8701dc4eb453180ee22920afc07702bd01a603b80688a5301dc461452780ee26ba267c077099d0b9e03b82e6845301dc114452180ee1e4a28fc07711b5146603b89f08a2f01dc4e944fb80ee265226fc0771219137603b88d880ff01dc03f44d980ee219a03dc07700f615e447844d3876211ea268c3b10e3d132e0e480488493092445844bf91f211da19dc331067510ee21d833a897302541b344b580ee132a259c37f078912ae06384a980ee277a24bc94102b5125603b80dd13e50a1e14381a505a51246231827a891b03841c9448b855a1fcc431444f8182113a242c0e10726117413c42a984120aa2018c0350061068e14781a288fb036c48a846388ba0e420a2c7ed0fb205143d743e18d5e0f3435d4381861a0f8208ec85110ae0c2442d40c981920e4a00bc38106fe005a052c11d10590076052849100391076038807b06d1103620e840d0ac9114e1bc839e888b0424417443f87ea0cdc215410b8da21b4c20986ca810b0ae44ca8912807716ec2de84130b71007600e8085021600ea21ec09f06d10dde22e837506ee274c477431788460c5a214c12b04b1041e08386dc8203040423b441d8aaa1036206856d0566155a20dc86d06e221cc1c7418b8836062c05f80bd0bb1106e29b84f90186144a208c45b081d103615782ad0abd101e1e588f2880b19c432584070d910f8e2a08527030613da1eec6bd0b92161a1e0c4a90955036615788b0816b02d409f40c98192036400b40f388e203ca004c09f00110efe2388410814b0514052410f82a6043a1b0c371014105c60b8889284530de41e04041845201021adc1030e1106de0db81f8832b06541674343823a1302044c089096a0c64188830b0e5d02260448343064a0c7439a4343908a0cac39640898112211a19ac94710510c5e23a844512750b0e08b88948497247447f42498176273a11bc42110c908b64c38498844f11b423e421b92aa0e3a107c23b03f10836174892081130224429406f80de0d9c1f14201835a131415141f188e20e820ecc3c1066a01fc1eb89ec810f10bc04340ab874202ac4f141c5841207120ebc1f1035b08e40ef411786e224041c7803505ee004c16d839b022e0e82024c9a707f9011e177838a808b011443c823d02f6055c0d6815b02520aac21683cb057e04e414f835711aa11c4476845f07aa0db41f58359013e0b5c02389cb09160efc3584047808e01241df86ac809301240eac2ef05da1a02024c48501761e542d486a9051225642eb4047877e1ad2022c049008a114c02388d4831b041408386da82ef01244fa4167801a00440734091812201920b2c157005a05520aec0b112f5047e1e883e506960e72087c0ad02d204f2084c41b0212108c20e86c08213106c363841b0d99040623384630c4903d61bd8303074103ce1f8840c81df0eb423d40e58026003c07240a38b7a16cc1b085a4807b00f43bf8777041a1dea046c101011a1e4408786f2811b042408186e2811312d41908736810f104c21f406b80d61252036c423080101a611e8896808710a424b82b10566) (q (ReplayFast.packedGroup 6 0x148400e800505d20f0420681830801001615c8005081a0c3a0a9c61107ea004c26c81ab04e6054c02f845f08de04240ae8171013201a404d807300ea082c21c8105074614bc3324171857206ac02187e903020f8c446817f0a49057607d839900e210741f9804a815f05742bb827d11ae009c007802904ee097422d80af02e201c403a80fb032a0c1c1408334832b00a443e82b9035601ac021846d034905c60b88194834b0a04258852d107d06561408195034a01f41838334834b09441654195886a103c0ee81fa82e301e412881fa82bb09dc13e80af10fa09742e4815302ba01cc0388075041603ec0afc3d908b6115c1d282e3060610e4215415d84fa0fcc13b825d0b9209f4071827704ba057c181815c82bf09dc22b862882bb07341184153866e058208fc4150832107c3624119866e0e52082c3f50855034e4b786a281331c843f281050f9102261ea86ca80ff13f427f85030a0215ac2834029805201fc14281a700d211f43ce81a503d6079c126817104fa09dc4b684c3023e0f4c26d4069914e128c013827c80530a14014404190ba203442c804110a900a6014807f0c920054009806903361e8c069866d03d6078c16783bf06ca055425387b9119e10fa034c649001e01fc04b8889094500a603f808903c607ac01481cf013227e413c845d08ae116c12f8519077e054c027815d00d20b5c08c83a082bb0b3c0ca81190742271c1a8839482a701fc0f58029012e128c44882ce813301fc04481eb02360b5a034c30106a201a2044c27700fe09f4013851904ba115c22e811b10fa02240f982cf035a08e411982bf06061282044c87d04ee01fc13e80270a32097422d845708ba02640f3822b09460efc08a84c3074211541a8842a80ff01fc14281710111049e009847109190226044807f050a049c4e2827904ee032c07080dd02be12d402d80dd08de0a2422f8153037205720afc07f050a049c13c80dd01c202241948369119a21d41a58982824f01fc093828502be120c02dc4b100b5057e12e825b08b6022403f8285090a14bc0fc81bf0a8208ec215408983ae022403f828504f2037406589c50c92166c24184b1088902260af81d7011108a630586a2811309cc12f845700fe0a140e8847f0112066c48f815a83af01fc14280e1090a159413c84d105ee0b74126824f04be247c114815883330bb417785a282bf0a1403f827708ae1afc336827d019611fc044c45708ba12c44f1866b06fa1a0203fc1d701120a1403f879d05ae066419e815f04f2117422b825f04ba0e841428517060619420afc08900fe075c01982850f3a0b5c0cc833d039e0574328847102bd01fe17c8285011209e40d3824d03ae097c28b807f059a27e4117849c80ff115c22e828705a6066403f833d06020e8217cc1d705f20b34044828509e90be61268089050a069c019828705a6044c0cc807f07a2086c073801305f20e7417f8606860b238416d860083af0a14182827708ae117413e82d703ae044c0afc15f07410c161428089060a0b34126869f0af20f4c1f44305849a0a1413e82770112069c22b845d05a6044c0cc83a100fe0c141ab43d58b061abc32684290c5d057e0fd803304e6073c364840903f1022614082d107aa0a141b88089039e074430882db071d0226044815f049a0a141ab43d58502012a1abc27703ee09740ef408985020a14044830305a20fc41ea825f04ba133a044c28106ae0bcc0444357850a0fc41ea847108fa18a20afc15f05020b46179832282bf0a04142857b04fa073c328827d03a209e428c830304be116c22b81cf13f211f4079808902be04ec168835711560e922bdc57b050a09cc0fd457b819e038c14282770ad2073c328437d89a205da19ec1130f4e03ea197c9b107d50cae1da83b70af50ca602584d706470cac340832f06460ca4397431586fa0cf44ab8614861f0c54327830f064220e218ac8330e460c54418405f87de1b2202dc2810d99001602d86d9061e017c00286c1028e1e5a366c2f30d011b2625d859b11311b063cf830f0f410cae340832b064a0c7439e432b8e660cac427468d8b560ebc2824097812e1a3234fc87d057d073602c81fa8007008410988c9000607320c6c763031a1dc2093c0d3024d1a06340869f063e0c8439f469f8e760c9c42d464f8e4a0c24393454191520b42297c4d105ba1842296c52f0a820d7c29646118a32193a297c35d06c614ba034c51f06ca10ac03482d6892f0d9c1a78531092d165e34486950d52279c35e44f98b2e1842278c4f709e613e439c84f085130a2416b468d823609f2340c85110960cb439841d784ee09740eb436986d20b3a33cc2db009519d6009800f01cd0da6253841d111e0da2117c22f0af20afa335c34b087919460fc81ad05a1127624e83e883af075c1684615867a254a303c6070c2a0cb418f87188c2b1c84190882687e7229c25180e304f90f5e1eb83f2866b0cd430a87690e39153635e83b50a990fce390882d062a20aa1f8c45b07e20fcc327c5c904f118761ae86948c2b208c1848718894f01f425341af84ee09e401981ae8c0f20b438e8327104915de327827c8ab30bbc2abc38508960fea236c46d137d14f617484be853b181c2ac85ff0c2a1874095829c81db23ac076408585ce021444c452385761872246c30313c5021609a85570109) (ReplayFast.packedGroup 6 0x80448b802900da27842b2848302120bcc04d84c100b2199204dc029036e094403a809a80b30b941f2404f8906001402c827704f200a407081c70572035c084804f1041033e40a87fb04221e1202cc0050c92003c22b845d00da033c073866d000a035c324800f04ba0162073c27304be05644dc806300e2050202cc059046204f403440d7800a035c12d887d13f219240e880cb0b35035e06b827701c7073c0e8805e81af11c4036800508ba033c091800502be1922067c8e9079e1924171839a811304e41bf8337079101b6044825b000a19241fa80cf0aca01b448b84b101e61112069c07d1301033e1bd892a80db0014044864904b60fd443e81d1039e245c01486c9012e01a403640b5919e08f44c04089800a0224324409d878224c404e4089816a022416d8005090a00a415c887b02121114313865d0c861a8205ac3030111026605a809910620c7c41c40b5907a033c42040af907620fc1898842812f01cc03a843881130014442828105e6023a036c20f015e10e2027c3c1092603ec177806c802308741104005800a0044044804f04b60ef417180130052025a04dc3290cde07e204bc8e900fe15e40cb404f800a004434982f3077a004c12d8029062a013c047857906ce01fc1a4834d0965023e04b89a1011e213c1888848812f025c08e4089912a022204bc38110960c4c423408f863a0c2c42a408980220014044869310fa071c08484450c4e05843b58220811300142d08010808f0f0407d80e3008d005e089811f0d490046241800501ae02240088015002d022601482b9000a035c03380b50782026c04480d30d16025c047878100ba16dc44685b481a7034c06dc76b0c61034e3b5862b111a18b2063c0c707820ae4179810901a620dc1d6811e8137120c00280d7016a036c04d81cf002e00a41e080c701ce034c0448425131a18b2073c3ef075a18bc36586c908ba115c09f40d381a625e436540d3926e0f5204dc00501b6035c05a827d04ee02ec22e845701ce026c063c6450ae61a9c34c84290c31026e01483c101360eb4317813f0d95026e0698992802f004400b809a816b120c00280db016a042406381c701e1038e24983ad01f5031e01480b50212001406d82f301ae0ae413e82770176031c12e80e700b2038c027811902e220dc18e882c81f7109c31d82af056217fa05ac00501b606a406b82f302a602d40738279018e1472078c40102c2049a073c45d04be03ea05ac1c70052001406b8067057203c40ae844d0276051c13c845d016a039c22b814481cf0eb417784010f0a1ea43ea842101cd051e0e3815d089602ec0a382ef0711051e0ae844d053a051c0b0c4010ed6044a0a9c0290352001406d80d704fa09dc05d80c708ba094c22b80fb01c604ec0a283ad05de0e241b786b7027e188a0a2c02902760a740a281478846080a0a2c13f0ed61aaa09fc46b09120f2c1cd8303002104ee2498423075a1dac14e40e385e60ae40698493022620d206dc0db01c503c6078815d0226112c2008385040501660fd805903ed04661e0809d023204fa08fc2eb05de1a3a089c2ed05de1a0a085c4250ed503ee1ca83370021034e07880d3084a222c49b893d0d4d03c621183170ab224dc34240e78292161a04bc11f021501ae3688633110e19da002c00500d6025c0ff8068819f0c2441b409986260c34419408d8b22244a03cc113036501ae035825b13f2007443e81d1000a00a403c80e70cea02b448982a501e205b40a983e480f301ac4fc80cf10fa073c12d800503a213641c785c905b614bc014804b0af223a403f406b813209e422b847f013209e413e81d104be115c22e806b00f2135c4f14079813209f413c81d10a3201ac0028029038e0ae41918079011a010c278845702be114c2618109016a21d40a2872b064a03b203cc25f005203ec03c813b02be06da04cc06b0cea0bd4241802900d619d41918099028e05bc0a9c4c310ee0e7425484bb11c503b641a8729064e210a04cc0050132074419781fa81330c8c2bc80ed005201ac0a98098828f05ac19e413f87da0fec26a82ef0b0a183c15686568227109421185468133059c15c88d700ce071c139805f0212026409f87e90f0e1f5c0a384f080d701ac071c46304f101ae06780e302fe0e3c17b82db00d6044c0b0841b009505fe22e837480d7001401482b909060c14055817f00d6010c0c0c1090e5620f418c884282ff180c44041718af20d9c03e820b092d05864cd816082bf115c23a415d87fa10840ea83fe82a700a40d7888104e604ec0fd413f8086046404c413d80e6077a093c2ed09f1001624180048233027420b83c0815f01d412881b6800b02bc00281d1039e12c422281190a32017a08cc4b106f6049c222409b80260462002c029015e073c0e8861107ea13640e3800504b627e42af845f017611bc084813d00d2026c038891302520e3c174882d0a5a04fc195882e827f14b41dd84010ce20d7c32c413d815e073c0e884d90c220a0433c838e827701e4038825080ff04f4489401d816622fc15240058c22004c0e381ab02a609e422b8067000a01fc00e879b00d201cc03880750416057a03fc3f5066e04ea00ec043057206ac09f807f05b213bc27b84f30a5a08da002c61100ce0a0413c801309b203ec05988dd00e20fcc00281770725001615c81ab000a)))) (q (q (ReplayFast.packedGroup 6 0x13c02c82bb0d4e007c2f940598ed6156a00ec423097e0ba4470801c80ab0fb40e483fc80a3072402e8772809f012c21286a30b02246c316404b884a17ba00ec041003a04bc15d89610b5a030c2a8401d80060072023c51509a6176a01ec12f0079010e00188c480830aec06d403d8a0e16542d683b1135900ae013851f005500e61b880c8806b066c16b402d86d6227c170402b8f72008e3048022804f068449a4023834212ac3be402186e604cc1c989a3115a01cc049401f8186258200ec4eb08ed006e2108558802b12bc36540098b561a0c02e8574800f18b420c862a800b0edc1d985448007008400d8143000a0a340048109051600a4133801500a207bc0f681e9003a056c003819f0572128c015837702321ff441b881910121e1c10981b10332000a00ec27101c2037408d834309460bcc03a82bd003a046404c8059060d007606e80cb096a038417981c5092a01640474015802a00f400d8377004200540148005051a0024084801d039e0744137801f010a0ae408c80e711c6009a00fc323062a0d2c172806e803b042400382b90232039c013834b0039005600d80e105e6006c0708005051a00240848029002a0ae408c872b106e0c94421401581960374070800504e209d41458029096a0c8c01c81f5098a080415180eb002a02d406981391141006e002828d00120424145802904ce006c01a805103de07b40f48007007a0ae401687fd0f561e1c40c8809106e008c10980830362087c0e584b70932133400f895e806b006c01a803d92020bca01ac01b000a0a340048021051600a4191803504b615e418a835111c623a407d4035862a0ae40848351120223a402188370136031a016c9010085009e39588370642210200dc005051a00240848021051600a413a82710036009c08d8343094601c403a82bd005a0ba406b838d125e12d41f2845f072e0f3c03f809d107a210418880ae805b042401688e1011a033a016c307060a19d200dc00504e209d41468009051600a400d81e5006a00b40334035898a042401e803501ae0c14025812d009e080424d8180806b131401a804b009e0a8c24d80e6806b238433a8167060e01f40ef401b800a09d40fa8271051600a400d80d7006a24bc09682f705b6012c01c809f02e1006e18a8323069619ba004c021000a0a2c00481ed03d2006c028804102b609ec0c9819f086a1042020c11b06860faa00dc005001207a40f6828b051a00a400d800704f6117422b8411077210dc0e0804100560b6c17b404180a2100c15c8901008601b405f88068037009c13883430946006c2a182f2803701d42a183ef0cea14fc43f808e8013006c44282f3001100e604f88e513760942004c01b000a00241918039039e0744137805e807309ec00e8457069624fa00ec01d1212232c0ad401d897200e2004c00500360c8c138827507de00a4238845f06f600240ed8494801307d4004840e8037006c00280f11201006e17982d10052007415c8005051a0a2c00d804300820d64076868d075e1a9435482370cc5010603c805b106d0076020801c8037006c48082f3003600a4002828d051600740218054803b096c071800680370014138856d000a09c413a80bb00520a34010828b01ae01ac1558047054a007403481e50b2200b406b83150816114c087801a80d70014145802901ae010402ac2b901da14d42128538808300a4002828b01ae09c403480d706460c5402a80b106f215e403f401b808201e42128423076e006c2db406984ea00a40fa806900120c8a034c3ef081d006e0c687dd0426006a02dc54905de14da027c2bd01a60d9a020c53908f50086002828b051a00a4034810900b601440f781ed03d201040a18267110a12c4402878d1036203c01088c9042606c411640418152124402082b902120d0c03584931086013c420406b88ca02b2020c0a904b6001c497802706860074251807100fe025c15e81091222266c2b082f707960b7c16d8461008202b4027806a80830104420880d04fe1f2a035c85f101e24a403540ad821211da054c11304b6001c01384a30b22270a034c00505160a34014805b03de07b40f4811f00d223bc1bb8123077101a605682b900a212c4054827b077221bc17980f3023a01a4402881b0f1a084c24d40a98962050c15c805102360d0c17980f3023a01a440287f1103602a43c6411f80520014146828b00b607b40f480ad022624bc08f827b08ba09741df889900560e4a091c02b02ed047e0568113125e009c1388568822706ac15c84b100861f9c4218185023a044a056c25b000e009c2518071122602b42aa81c500bd047603c84250846101435c411388420f7202dc05b0502044c025812d05b61724480411385020c8a07dc01300fd016e002828d0516016a079c597002e212a078c2710ad9039e32580e70e460c6c41840e7864e0c3439240d78cea0bd2067c2b90176011c41b883d0616210a021c40d01f6010c02340bf819e06d440a409b85da161417784f90ade1a14214867e80db005c03682290a661094223406d8a560bb421183b70ed611ec30940698962210a021c0bf0085013e344854c800b01b4002804f04b6245c014856501ae120c084809b00d20af4410409b90fa096c0e7820103a207e431f809a80db013c12d82ab0546081c00289f910fa074432480d7039e) (q (ReplayFast.packedGroup 6 0x154a01cc0070ab900ae00385748047001c354401586e60012008c3c5000900360ce802311fe05ec0b9808309d10006006864d0d9618bc102801100f2000433983cb05c100062c180570082015c00a85830022003432680790ce600ac00080048057160c2dc801100f219cc45c835912220ba4490868e802b005402740118c5e00340088095000a160c326805700be25f44824011801a01e4339802b012d00360068010802b00542c14011800617c4008804f0c5e272412a824b0d49004600180790ce600442bf86cb002201e4339819b0c5e11ac0444011800a160c04680390d4a0dbc35285f10022242a046c07909be19ca044c00500f219cc36586bb134a0aac14782d280f3015c04686ca80bf000c02085f0802b02f44c7400d800617c44c7805f005619cc00185f10d9601e43268015001901e6015867311ea01e2015c003005615fc04e402b8d7602dc32681390112022c04d819b0056059444c409b8d76013c04d8373017e193409c80311372022404f40bf816e1aea04ec5f10c5e095402789c904d6027435240b78d9618bc23582b307b60a5c12c8097080e1222057c48b097901e6317800308d601e435d89a500f20b04002888706f20f2c1e386bb0ce617c409480af000a04e406c864c815f0f3427689a481371a9400183ab0be100e6365862f08d60f8404d807108e2220c2c183710d7602bc1f7856d04c21a3c1ae8039060603d44b980f907b20ccc2dc820d01ed02be36583e100e2026e4a286c680731a3c4418583007208342dc408d8d8e014c3174079856218ba02fc5830176030c48286a480af000c2f840418d4a030c4c740078082001c211899f0136148a020c05f000f0104003805713b20edc2a5405780ae001c020847310d20aec1db888300f1015e02089010176000c2e1862d084a2582020c9d9075a186408586a2800304ac000400590f602dc02086ad09c20104002808d0c4219a400180570bbd010605b8101016e107c30f80030bba00140578666800b02dc0028041016e001421286ac816f000c2f086870d5e16bc05ac1c900e502c60e482fc814f029c02b40af80a60232053c46907da11444ba876505620a0c16388b7014e10cc21880ff015d014e4ad805281170984154406b8c9a07242e5402180d6008202bc975110e0d1c1588255058a0b1c48381bb0116058c058403780061734330865f0842132c2ce402d837a00dc016839280a7014c02b40b180a61292057c053098d02a63cd8121009d025636580950d75023643d86b713821ac4046853b13ca0edc34d82c30d6d023600185e301520a4c0d486b30d6a104c00185e301520a4c0d4808d0d661a6c49880ad85d22382054c6b7084604bc2d8408d811a026c35b408d811a000c2f1408d8c4a1d9406084810a7501f6098808d02aa24b40ab404f800601f402789070a3502862e9855300ba163204fc0cd09f60aa444c409d81762412029c00300a5026e21180ee81330b6c4cc40978c5e1aec35786cb012b15ac3264045808a1632049c0b7014225fc1c84043800601fa01bc0370085019e001829480af0ac445b82c7048a019a01fc03f00ad01fe03f85f8811f0dc448083e706c20b84348839e80cf09544ba8887120e06ec1a381630949007600e80670b9d007600e85e90522007424185e880cf17ac2c585e713b6170200ec58b09ca139c2f285c1003a001423381430b9e17ac158805f00ee11e424488b7090e0b1c1d88066810f0724121821904da052c164405b80b6164a03ec50d00fa144c28a85090a220d7c04382270a1d01f603e8514811b0adc16a405b80b618ba042c18b0c69020e0ab8165121101fe03f85fb0bad01fe03f8883000d01fe2e283b70a2101f602f89850a1500d61a9803480ef169c00185d50c2e262434e407591ce17e2039c269089a0bb41ff400d858e05f400640718b76000c2fb863313121b0a037c55d0186186a036c34d0bd900d601a85f080d70a3c037806b00da023c01280d505e501b6126824f051e01b2035c06b051e0f5c037c34d09ba23fc21e406d86aa01b40bd88de80db066c169406b83360a3c1aa852902f20492034c0470b19019e1a3822302c609040c4405f88460dc429e838e80b7072400185c680af015c11240598dd2044402c835b021a1bb202cc111020e1b82027c18f0a0900be0308077005e07ea025c3cd07bd011e2d580c30a9d01162a780bd0a0900f6258801705e600cc140884a8063037c0188392806b17e420985f680671a2430e86bc805b00cc0e9402b801604dc06289b8800b000c21180048047226c1694021851e00d2006c2490991001600682bb08f6008400e8883000900863b583a8803f007c173400d801a00b400e400d804200740d0857d116a008c006834507d602544d184ab02ae037c15084b5005601144708339085500ae170801c801b008400e857d116a008c15a82b70a3e009c09a82a106d60d3c29884970856003406f845907de06b42fa839280470aec01e4021803a0084127824d03b2008c1e9807a8047009c0118140804300742be88b5094e012c0bd82bb057e00f40398235047a009c01583c3004210fc09b842b01be0fdc44c403d807a011a025c4a709d201ec3d9401f8412149a003c003003e012c48080bb003a258448080bb06e2265c135800704a615b2025c01d0be6012c15d401f803a) (ReplayFast.packedGroup 6 0x4c00880ec80272384174801311060b0c00880a1067d004e01d863c80232384174890101760b0c4818000801f200c00780111202238442d809910aa0c64052873c80230b0c0008371009e20b40338029004e18040098031002223743e5885b076a040c00f40318586000416e803305da213a007c00310060b0c000810f001e1804009880305860004176884f05b6220c42d885506321cf4030878b058600041b880a10392037c01887b1022a07c4097400f8c02003c40182c3000220b4033802900660bb4427803d001609940838471126601c201ec2c30002200c01982ed109e20b4033802901ca1ec424f805b008a1e2c4c480a080670b0c41680670052043c0004031829605243f787db02d2091a010c11d01b9007e06589590039006603f813100ae243c17080dc8017000c01880010016007c0008017003211341ff813307f5007e1b8804a8033015402c808d0392043200ac0590001002e00180310002002c17680f1131203b2005c01900ba007c005804f00060074076807f002a02341e683b50f99007e005805d0079006600080b10061002e02e82c1028603f414788830336007c005801901a2013405482f300660a0400b84e30fd621341c1872e803f007c1bd83f503360a3c00082d700fa068c169823f0a5224d415582a1053e0ccc082845f085a1184020401f80ba220c0cd828f01fa0b0401881430172007c10482b700c60bec16b80210a520d040198281002e1fac42688170f12058c1088081030e1ffc25681e1007e202a031c1a300c5017601d800300ba00c4000806500b302d402c807e80cb03b4087890701e10176001808d000200c40e48073017d0126210804880b3037412188b701b10156076810f04d1012e4ea807f01ba04dc11b403780060372018c089018e000400180570062029c0644031807600c401b80ef0002033c17885670dbd00de0008031019e03bc17880a30246047c19d81268063032c0518883009e00541da804b018d005609180150062048c01b808b135226e2020c04108421104020c487018100de0908125024d008e04f80370046014c069403b8afe009a01ac0c1018a03ec48740278082246400480351176009c01d804111760154013c041004e246400180a10436021201ac0270436010448c8027006a0fa4048817d00060024042812b0eca022402e80f08083009c1704035923201d2013c00312320f2c01382ab00b2009c155891900020f2c004844912b2031a013c041000624640008027001222d416a817d006a01940948093029a00ac4c880e280cb23ec15240419232000c00480410166023406c82b301b5010648c8003079600240208059811a046c24440418992112405e4035808202840a8402780062464004823f049e093403d8035011e015c03f802700ca0104050821503fa05440a7817d025201640e182a70532036a02cc06500da04d2013c24f004e05d402c408f923200243b280090077016c13640358006246401a8471011e013c00480e901da00ec06b40e9806a11c4001808f1232013c02a80f101a60bac227407b806a11c403d858f0a5101ee0f780031232002430183d305e615e403d801701d21ebc372832d0f5902ce088826a80eb000c00480410eca00e202ac0090ec900ee1d782eb071500d648c823f00060004038800900aa00ec4ac803480ab01d40008055018e085c0604055800201544de80cc80eb02344de807e801324640044069800604c2012c08d0186017a004c00312ca009407f857d047e01d400481310186038c1af844308420002004c965004a000c03480b300ea08fc079800906be046422140b380062594012857d01fd009601282e080b30f442944025804202ec0d08155134602cc48c804f004a016209bc07f06be03b209ac0ed01420d7c3c141338842041a096c36100021084001807f025a13640008107139904ae08e80dd1316086c027804101ae03fc1d78387124a05341b6812a826303b402b804100fe0d7c49082e911c203b417580d6823b015c03f890f023a0232097c93100e104ae0948005878e0012093c3c90009049619b8004824704e4002412186fe001208fc379000901f60c8807c823b0ac406c411b88d6036208cc33f04320fe40004113813e034c15980948223095c12a8096821f03b40e480ee821b09a4046410b89960002003c00704c50006003800080d7001c035403b800e00ea050c0070141011600380448013001c00440a9800e02a2027c007009d016e003805a810b001c0424069800e01a2037c00700dd01d6003807480e3001c0384107800e2772023c007008d00f6003803c8203001c4734033800e00ca00bc007002d03fe003818a8147001c05140fb800e124a07cc007091d03de003864081eb001c33d40f3800e1a0a078c0070c2503be00385a481db001c2e940eb800e196a073c0070d29038e003857081c3001c2c340df800e153a06ec0070ba1036e00385ca81b3001c2e340d7800e176206ac0070c19034e003861a819f001c2d540cd800e16f2065c0070b650326003859e818f001c2df40c5800e19f2060c0070da502fe0038696817b001c32a40b7800e18e204fc0070d55027600385988137001c3294097800e181204ac0070c8d023600385fc8113001c2c94083800e18da03cc0070ac5017e003858880af001c2c64041800e))) (q (q (ReplayFast.packedGroup 4 0x8c00a8031113a017a018c015005e008c029806f04d900be015801500460044133802f12e201ac04e402f80be01e42d480de8057008c00a802b019e021c0004023806e000c08e401b874e006a00ac00b005e008c07d8031005e00f400a803301050056018802f04ce00d405b8089002a03c201ac0fb007a014c01a80c6807b03d406a80c5019211ac075803b890e10b4217829b00e207f41f7842b00020cc4178843b129100ce05780cc806300bc04d80f7012e014c05e402f805e002c00180da805f000c06e80d900fe0ab44878056800b081408f812907960012016c09f01a615ac03b40178002005c21085568053025c03c891b0129009607c876501a9004600580110106003c03481010ec9007614780268023004400e8069004309b40e48000803b01a4007801d008d007e07980c301c5007600780010842000400b89488027009404f40118112003c03480470ec9003e1b888fd00060dc4161800f021211c4016801100021084009802f00fe039c06680e1025a0142009c2c3001e042444180aa80230b0c00781170211003e056800f0586071c009400f8586003c1ac80030022007c05180030586003c1ac8011003e042c00e836300fd007e45c802680230b0c008401388020002007c003001e0a0416180130023004401040138586) (ReplayFast.packedGroup 2 0x1322002c3db052e002c089802d01a60014458400b804600044b880df007211ac15980210076007a000c00b00460124000400b8016005400d801d001a009a00dc0010392008c067801b0195008e001807f0022026c12b8001020e09a200ac0150046010c08084c90022026a011c02304ce0054012802f0056)) (q (ReplayFast.packedGroup 1 0x406c80010046004406d80d7011a0acc10283cb003226cc00b4001802200140008028800b095c002826b000200540048006800b000413380050026) (ReplayFast.packedGroup 0 0x43d800f0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13833 : (runProg 6 (evenMask 217) (s13833,get4 s13833 0) p13833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h64 h69 h84 h91 h94 h100 h107 h108 h110 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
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
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s13833 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7550 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1046 u53 53),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z5425 u91 91) u114 114)⟩,⟨(R u7 Z336 7),(R (R Z1363 u28 28) u155 155),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z5714 u102 102) u120 120)⟩,⟨Z548,(R u107 Z1802 107),(R Z4776 u86 86),Z6773⟩,⟨Z771,(R u121 Z2128 121),(R (R Z5044 u114 114) u120 120),(R Z6992 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7739 u28 28) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1137 7),(R u36 Z2678 36),(R (R Z5485 u91 91) u120 120)⟩,⟨Z387,Z1487,Z3385,(R Z5773 u127 127)⟩,⟨Z593,(R u36 Z1831 36),(R Z4825 u127 127),(R (R Z6846 u28 28) u116 116)⟩,⟨Z800,(R (R u107 Z2239 107) u108 108),(R (R Z5246 u86 86) u127 127),Z7075⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7789 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1196,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5519⟩,⟨Z456,Z1606,Z3503,(R (R Z5854 u114 114) u120 120)⟩,⟨(R Z651 u69 69),Z1977,(R Z4886 u120 120),Z6884⟩,⟨(R u65 Z854 65),Z2334,(R Z5320 u91 91),(R Z7234 u108 108)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R u121 Z1279 121),Z3018,(R Z5614 u120 120)⟩,⟨Z485,(R u65 Z1695 65),(R (R Z4243 u86 86) u120 120),Z6733⟩,⟨(R u7 Z710 7),Z2044,Z4966,Z6900⟩,⟨(R u84 Z997 84),Z2489,Z5395,(R Z7444 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7603 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u117 Z1067 117),Z2655,(R (R Z5437 u91 91) u114 114)⟩,⟨(R u7 Z341 7),Z1433,(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5736 u102 102)⟩,⟨Z555,(R u36 Z1819 36),(R Z4788 u102 102),(R Z6789 u108 108)⟩,⟨Z780,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5056 u127 127),Z7011⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7749 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1148 7),(R u118 (R u117 Z2755 117) 118),(R (R Z5493 u91 91) u127 127)⟩,⟨(R u1 Z398 1),(R (R Z1498 u94 94) u125 125),Z3427,(R Z5786 u120 120)⟩,⟨Z599,(R u36 Z1835 36),(R Z4837 u127 127),(R Z6852 u108 108)⟩,⟨Z806,Z2254,(R (R Z5274 u86 86) u120 120),Z7137⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7801 u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1205 u20 20),(R u57 Z2941 57),(R Z5550 u127 127)⟩,⟨Z470,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3545,(R (R (R Z5861 u114 114) u120 120) u127 127)⟩,⟨Z657,(R u71 Z2007 71),(R Z4892 u114 114),Z6888⟩,⟨Z882,(R (R Z2346 u110 110) u125 125),(R (R Z5326 u91 91) u127 127),(R (R Z7255 u28 28) u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u57 Z3029 57),(R Z5629 u120 120)⟩,⟨Z489,Z1712,(R Z4303 u120 120),(R Z6744 u108 108)⟩,⟨(R u71 Z733 71),(R (R Z2081 u100 100) u120 120),Z4986,Z6925⟩,⟨(R u84 Z1004 84),(R (R Z2504 u110 110) u128 128),Z5401,(R Z7459 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7639 u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1082,(R Z2663 u116 116),(R (R (R Z5458 u91 91) u102 102) u114 114)⟩,⟨(R u71 Z362 71),(R u84 Z1438 84),Z3352,(R (R Z5744 u102 102) u120 120)⟩,⟨Z564,(R u36 Z1823 36),(R Z4796 u120 120),Z6818⟩,⟨Z787,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5209 u86 86) u91 91),(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7769,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1165 71),Z2842,(R (R (R Z5498 u91 91) u114 114) u127 127)⟩,⟨(R u65 Z422 65),Z1560,Z3471,(R (R Z5827 u114 114) u127 127)⟩,⟨Z628,Z1871,Z4861,(R Z6859 u108 108)⟩,⟨(R u1 Z814 1),Z2258,(R (R Z5291 u86 86) u127 127),(R Z7165 u116 116)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z7813 u108 108) u116 116),(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z1232 u86 86) u120 120),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5580 u127 127)⟩,⟨Z477,(R (R Z1654 u94 94) u128 128),Z3649,(R Z5868 u127 127)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u71 Z2016 71),(R (R Z4936 u86 86) u127 127),Z6892⟩,⟨(R u84 Z904 84),(R u107 Z2432 107),Z5350,Z7300⟩⟩,⟨⟨(R u71 Z320 71),Z1317,(R u121 (R u107 Z3058 107) 121),(R (R Z5640 u114 114) u120 120)⟩,⟨(R Z515 u43 43),Z1729,Z4741,Z6753⟩,⟨(R u71 Z742 71),(R u121 (R u107 Z2112 107) 121),(R Z5010 u102 102),(R Z6942 u108 108)⟩,⟨(R u84 Z1017 84),(R u121 Z2547 121),(R Z5406 u114 114),(R (R Z7484 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7703 u116 116),Z35,Z35⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),Z2671,(R (R Z5467 u91 91) u114 114)⟩,⟨(R u71 Z366 71),Z1461,Z3375,(R Z5762 u114 114)⟩,⟨Z577,(R u36 Z1827 36),(R Z4800 u91 91),(R Z6840 u28 28)⟩,⟨Z794,(R u107 Z2235 107),(R Z5233 u86 86),Z7061⟩⟩,⟨⟨⟨Z87,Z7777,Z87,Z87⟩,(R u71 Z1172 71),(R (R Z2876 u120 120) u127 127),(R (R Z5508 u91 91) u127 127)⟩,⟨Z436,(R (R Z1601 u91 91) u127 127),Z3495,(R (R Z5840 u114 114) u120 120)⟩,⟨Z635,(R (R Z1919 u69 69) u102 102),(R Z4867 u127 127),(R Z6867 u116 116)⟩,⟨(R u65 Z843 65),(R Z2265 u43 43),(R (R Z5301 u86 86) u114 114),(R Z7198 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7835 u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u57 Z1248 57),(R u121 Z2961 121),(R (R Z5602 u102 102) u114 114)⟩,⟨Z481,(R u1 Z1672 1),Z3854,Z6716⟩,⟨(R (R Z703 u94 94) u110 110),Z2030,(R Z4956 u91 91),Z6896⟩,⟨Z943,(R Z2451 u127 127),Z5380,(R Z7375 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1337 u94 94) u122 122),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5646 u127 127)⟩,⟨(R u107 Z526 107),(R (R Z1762 u100 100) u114 114),Z4749,Z6764⟩,⟨(R u71 Z749 71),(R u121 (R u107 Z2121 107) 121),Z5037,(R Z6978 u108 108)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2576,(R Z5415 u120 120),(R Z7520 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7559 u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1047 u53 53),Z2613,(R Z5426 u91 91)⟩,⟨(R u7 Z337 7),(R (R Z1364 u28 28) u155 155),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z5715 u102 102)⟩,⟨Z550,(R u107 Z1805 107),(R Z4777 u86 86),(R Z6775 u108 108)⟩,⟨Z774,Z2136,(R Z5045 u114 114),(R Z6996 u28 28)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7741 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1139 7),(R u36 Z2680 36),(R Z5486 u91 91)⟩,⟨(R u1 Z389 1),(R (R Z1495 u94 94) u125 125),Z3386,(R (R Z5776 u114 114) u120 120)⟩,⟨(R Z595 u108 108),(R u36 Z1832 36),(R Z4832 u114 114),Z6848⟩,⟨Z801,(R (R u107 Z2240 107) u108 108),(R (R Z5258 u86 86) u102 102),(R Z7078 u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7792 u108 108) u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1197,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z5532 u102 102)⟩,⟨Z459,Z1614,Z3505,(R Z5855 u114 114)⟩,⟨Z652,(R u7 Z1986 7),Z4887,Z6885⟩,⟨(R u65 Z856 65),Z2336,(R (R Z5321 u91 91) u114 114),Z7241⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u121 Z1280 121),(R u57 Z3019 57),Z5615⟩,⟨Z486,(R u65 Z1698 65),(R Z4271 u102 102),(R Z6738 u28 28)⟩,⟨(R u7 Z714 7),(R u36 Z2047 36),Z4977,(R Z6913 u108 108)⟩,⟨(R u84 Z999 84),(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z5396 u127 127),(R (R Z7449 u28 28) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7607,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1070 u69 69) u86 86),Z2659,(R Z5438 u91 91)⟩,⟨(R u7 Z342 7),(R u84 Z1434 84),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5738 u102 102) u114 114)⟩,⟨Z557,(R u36 Z1820 36),Z4789,Z6794⟩,⟨Z782,(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5201 u86 86),(R Z7029 u116 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7752 u28 28) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1158 71),(R (R u117 Z2771 117) u125 125),(R (R Z5494 u91 91) u114 114)⟩,⟨(R u65 Z415 65),Z1553,Z3443,(R Z5788 u127 127)⟩,⟨Z609,(R u36 Z1836 36),(R Z4849 u102 102),(R Z6854 u116 116)⟩,⟨Z807,Z2255,(R Z5275 u86 86),(R Z7143 u116 116)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7808 u108 108),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1207 u20 20),(R u57 Z2945 57),(R (R Z5574 u114 114) u120 120)⟩,⟨Z472,Z1637,Z3546,(R (R Z5862 u114 114) u127 127)⟩,⟨Z663,(R u71 Z2010 71),(R (R Z4893 u114 114) u127 127),Z6889⟩,⟨(R Z885 u20 20),Z2401,Z5338,(R Z7285 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u57 Z3031 57),(R Z5632 u114 114)⟩,⟨Z490,(R u36 Z1723 36),(R (R Z4531 u102 102) u114 114),Z6748⟩,⟨(R u71 Z736 71),(R (R (R Z2082 u100 100) u102 102) u120 120),Z4989,Z6937⟩,⟨(R u84 Z1008 84),(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z5402 u127 127),Z7463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7641 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1088,Z2667,(R (R Z5462 u91 91) u102 102)⟩,⟨(R u71 Z363 71),(R u84 Z1440 84),Z3353,(R Z5745 u102 102)⟩,⟨Z573,(R u36 Z1824 36),Z4797,Z6832⟩,⟨Z788,(R (R Z2187 u110 110) u122 122),(R (R Z5220 u86 86) u91 91),(R Z7049 u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7771,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1167 71),Z2843,(R Z5501 u91 91)⟩,⟨(R u65 Z424 65),Z1566,Z3472,(R Z5831 u127 127)⟩,⟨Z629,(R u117 Z1909 117),(R Z4862 u114 114),(R Z6861 u116 116)⟩,⟨(R u1 Z817 1),(R u36 Z2259 36),(R Z5296 u86 86),(R Z7184 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7823 u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1235,(R u121 Z2955 121),(R Z5584 u120 120)⟩,⟨Z478,(R (R Z1655 u94 94) u128 128),Z3727,(R (R Z5872 u120 120) u127 127)⟩,⟨Z679,(R u71 Z2018 71),Z4950,Z6893⟩,⟨(R (R Z915 u86 86) u114 114),(R u107 Z2434 107),(R Z5371 u102 102),(R Z7353 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),Z1322,Z3071,(R Z5641 u114 114)⟩,⟨(R Z518 u43 43),(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z4745 u114 114),(R Z6754 u28 28)⟩,⟨(R u71 Z745 71),(R u121 Z2115 121),(R Z5015 u114 114),Z6951⟩,⟨(R (R u84 Z1018 84) u116 116),(R u121 Z2548 121),(R (R Z5407 u114 114) u127 127),(R Z7508 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7728 u108 108) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1129,(R u36 Z2672 36),(R Z5471 u91 91)⟩,⟨(R u71 Z367 71),(R (R (R Z1469 u30 30) u61 61) u157 157),Z3376,(R Z5767 u127 127)⟩,⟨Z583,(R u36 Z1828 36),(R Z4811 u91 91),(R Z6841 u28 28)⟩,⟨Z796,(R (R u107 Z2236 107) u108 108),(R (R Z5234 u86 86) u127 127),(R Z7072 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7778 u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),Z2884,Z5511⟩,⟨Z440,(R (R Z1602 u91 91) u127 127),Z3498,(R Z5841 u114 114)⟩,⟨(R Z646 u69 69),(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z4882 u127 127),(R Z6874 u108 108)⟩,⟨(R u65 Z845 65),Z2295,(R Z5305 u86 86),Z7208⟩⟩,⟨⟨⟨Z247,(R (R Z7844 u108 108) u116 116),Z247,Z247⟩,(R u121 Z1268 121),(R u121 Z2962 121),(R Z5606 u102 102)⟩,⟨Z482,(R u65 Z1689 65),Z3866,(R Z6727 u108 108)⟩,⟨(R (R Z704 u94 94) u110 110),(R u36 Z2035 36),(R (R Z4960 u91 91) u114 114),(R Z6897 u108 108)⟩,⟨(R u84 Z947 84),Z2454,(R Z5381 u127 127),(R Z7390 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1339 u94 94) u122 122),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5650 u120 120)⟩,⟨(R Z540 u91 91),(R (R Z1763 u102 102) u114 114),(R Z4750 u127 127),Z6765⟩,⟨(R u71 Z751 71),(R u121 (R u107 Z2123 107) 121),Z5040,(R Z6980 u116 116)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5416 u120 120) u127 127),Z7531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7562 u108 108) u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1048 u53 53),Z2620,(R Z5429 u91 91)⟩,⟨(R u7 Z339 7),(R u84 Z1431 84),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5716 u102 102) u127 127)⟩,⟨Z551,(R u107 Z1808 107),(R Z4782 u86 86),Z6778⟩,⟨Z777,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z5048 u120 120),Z7001⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7743 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1141 7),(R u36 Z2683 36),(R (R Z5487 u91 91) u127 127)⟩,⟨(R u1 Z392 1),(R (R Z1496 u94 94) u125 125),Z3388,(R Z5777 u114 114)⟩,⟨(R Z597 u108 108),(R u36 Z1833 36),Z4833,Z6849⟩,⟨Z803,(R u107 Z2241 107),(R (R Z5266 u86 86) u102 102),(R Z7128 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7798,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1202,(R u57 Z2939 57),(R Z5545 u114 114)⟩,⟨Z467,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3517,(R (R Z5856 u114 114) u127 127)⟩,⟨Z653,(R u7 Z1993 7),(R Z4888 u127 127),Z6886⟩,⟨Z859,(R (R Z2342 u110 110) u125 125),(R (R Z5324 u91 91) u120 120),(R Z7244 u108 108)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R Z1282 u91 91),(R u57 Z3020 57),(R Z5616 u127 127)⟩,⟨Z487,(R u65 Z1701 65),Z4285,Z6740⟩,⟨(R u7 Z716 7),(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z4978 u127 127),Z6923⟩,⟨(R u84 Z1001 84),(R (R Z2502 u108 108) u110 110),(R Z5397 u114 114),(R (R Z7451 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7625 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1077,(R Z2660 u116 116),(R Z5441 u91 91)⟩,⟨(R u7 Z343 7),(R u84 Z1435 84),Z3322,(R (R (R Z5740 u102 102) u114 114) u120 120)⟩,⟨Z559,(R u36 Z1821 36),(R Z4793 u114 114),(R Z6802 u108 108)⟩,⟨Z783,Z2171,(R Z5206 u86 86),(R (R Z7032 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7761 u28 28) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1161 71),Z2825,(R (R (R Z5496 u91 91) u114 114) u120 120)⟩,⟨(R u65 Z418 65),Z1554,Z3469,(R (R Z5825 u114 114) u120 120)⟩,⟨Z620,(R u36 Z1837 36),(R Z4852 u102 102),Z6856⟩,⟨Z808,(R u36 Z2256 36),(R (R Z5276 u86 86) u127 127),Z7147⟩⟩,⟨⟨⟨(R u84 Z181 84),Z7809,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1213 84),(R u57 Z2946 57),(R Z5575 u114 114)⟩,⟨Z473,Z1640,Z3547,(R Z5866 u120 120)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u71 Z2012 71),(R Z4901 u120 120),Z6890⟩,⟨Z889,Z2404,Z5342,Z7298⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u121 Z3046 121),Z5636⟩,⟨Z492,(R u36 Z1724 36),(R (R Z4683 u114 114) u120 120),Z6749⟩,⟨(R u71 Z739 71),Z2083,(R Z4990 u127 127),Z6938⟩,⟨(R u84 Z1010 84),(R u57 Z2509 57),(R Z5403 u114 114),(R Z7466 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7652,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),Z2668,(R Z5465 u91 91)⟩,⟨(R u71 Z364 71),(R Z1443 u91 91),Z3357,(R (R Z5750 u102 102) u120 120)⟩,⟨Z574,(R u36 Z1825 36),(R Z4798 u127 127),(R Z6835 u108 108)⟩,⟨Z790,(R u107 Z2226 107),(R (R (R Z5221 u86 86) u91 91) u127 127),Z7059⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7772 u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1169 71),(R u117 Z2863 117),(R (R Z5502 u91 91) u127 127)⟩,⟨(R u65 Z430 65),Z1581,Z3473,(R (R Z5836 u120 120) u127 127)⟩,⟨Z631,(R u117 Z1911 117),(R Z4865 u120 120),Z6864⟩,⟨(R u1 Z823 1),(R u36 Z2260 36),(R (R Z5298 u86 86) u114 114),(R Z7186 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7825 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u57 Z1239 57),(R u121 Z2956 121),(R Z5586 u127 127)⟩,⟨Z479,(R (R Z1656 u94 94) u128 128),Z3756,Z6713⟩,⟨(R (R Z701 u94 94) u110 110),(R u71 Z2021 71),(R Z4952 u91 91),Z6894⟩,⟨(R Z940 u20 20),(R u107 Z2438 107),Z5375,Z7362⟩⟩,⟨⟨(R u71 Z322 71),Z1328,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5642 u114 114) u127 127)⟩,⟨(R Z519 u43 43),(R (R Z1760 u100 100) u102 102),Z4746,(R Z6760 u108 108)⟩,⟨(R u71 Z746 71),(R u121 Z2117 121),Z5019,(R Z6955 u108 108)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u121 (R u117 Z2550 117) 121),(R Z5409 u120 120),(R Z7510 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7735 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1132 7),(R u36 Z2674 36),(R (R Z5472 u91 91) u127 127)⟩,⟨(R u71 Z369 71),(R (R (R Z1470 u30 30) u61 61) u157 157),Z3378,(R Z5768 u114 114)⟩,⟨Z586,(R u36 Z1829 36),(R (R Z4812 u91 91) u127 127),(R Z6843 u28 28)⟩,⟨Z797,(R (R u107 Z2237 107) u108 108),(R Z5237 u86 86),Z7073⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7780 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2885,(R Z5515 u114 114)⟩,⟨Z452,(R (R Z1604 u91 91) u127 127),Z3500,(R Z5850 u120 120)⟩,⟨(R Z647 u69 69),(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z4883 u114 114),(R Z6876 u116 116)⟩,⟨(R u65 Z847 65),Z2310,(R (R Z5310 u86 86) u120 120),(R Z7211 u108 108)⟩⟩,⟨⟨⟨Z267,(R Z7848 u116 116),Z267,Z267⟩,(R u121 Z1270 121),(R u121 Z2963 121),Z5610⟩,⟨Z483,(R u65 Z1692 65),Z3868,Z6731⟩,⟨Z705,(R u36 Z2041 36),(R Z4964 u91 91),Z6898⟩,⟨(R u84 Z950 84),Z2463,(R Z5391 u114 114),(R Z7407 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1340 u94 94) u122 122),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z5652 u127 127)⟩,⟨Z546,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z4769 u86 86) u91 91),Z6767⟩,⟨Z758,(R u121 (R u107 Z2125 107) 121),(R Z5041 u127 127),(R Z6988 u108 108)⟩,⟨Z1023,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5417 u127 127),(R Z7537 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z7597,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u117 Z1064 117),Z2632,(R Z5433 u91 91)⟩,⟨(R u7 Z340 7),Z1432,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5730 u102 102)⟩,⟨Z553,(R Z1814 u100 100),(R (R Z4783 u86 86) u127 127),(R Z6783 u28 28)⟩,⟨Z779,(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5054 u120 120),(R Z7007 u116 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7746 u28 28) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1146 7),(R u118 (R u117 Z2749 117) 118),(R Z5492 u91 91)⟩,⟨(R u1 Z396 1),(R (R Z1497 u94 94) u125 125),Z3425,(R (R Z5778 u114 114) u127 127)⟩,⟨(R Z598 u108 108),(R u36 Z1834 36),(R Z4835 u120 120),Z6851⟩,⟨Z804,(R u36 Z2253 36),(R Z5270 u86 86),(R (R Z7133 u28 28) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7799 u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1203 u20 20),(R u57 Z2940 57),Z5549⟩,⟨Z469,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3519,(R (R Z5860 u114 114) u120 120)⟩,⟨Z654,(R u7 Z1997 7),(R (R Z4891 u114 114) u120 120),Z6887⟩,⟨Z864,(R (R Z2344 u110 110) u125 125),(R Z5325 u91 91),(R (R Z7253 u28 28) u108 108)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z1288,(R u57 Z3022 57),(R Z5626 u114 114)⟩,⟨Z488,Z1706,Z4287,Z6743⟩,⟨(R u7 Z722 7),(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z4985 u114 114),Z6924⟩,⟨(R u84 Z1002 84),(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5400 u120 120),(R Z7457 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7628 u108 108) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1079,(R Z2661 u116 116),(R (R Z5454 u91 91) u102 102)⟩,⟨(R u71 Z361 71),(R u84 Z1437 84),Z3326,(R (R Z5741 u102 102) u114 114)⟩,⟨Z561,(R u36 Z1822 36),Z4794,(R Z6804 u116 116)⟩,⟨Z784,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5208 u86 86) u91 91),Z7038⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1163 71),Z2830,(R (R Z5497 u91 91) u114 114)⟩,⟨(R u65 Z421 65),Z1557,Z3470,(R Z5826 u114 114)⟩,⟨Z621,(R u36 Z1838 36),(R (R Z4856 u102 102) u120 120),Z6858⟩,⟨Z810,(R u36 Z2257 36),(R Z5290 u86 86),(R Z7150 u116 116)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z7810 u116 116),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1225 84),(R u57 Z2947 57),(R (R Z5576 u114 114) u127 127)⟩,⟨Z476,(R Z1653 u94 94),Z3550,(R (R Z5867 u120 120) u127 127)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u71 Z2013 71),(R Z4935 u86 86),(R Z6891 u28 28)⟩,⟨(R u84 Z892 84),(R u107 Z2428 107),Z5345,Z7299⟩⟩,⟨⟨(R u71 Z319 71),Z1316,(R u121 (R u107 Z3047 107) 121),(R Z5637 u127 127)⟩,⟨Z514,(R u36 Z1726 36),Z4738,Z6750⟩,⟨(R u71 Z740 71),(R u57 Z2089 57),(R Z5002 u102 102),Z6939⟩,⟨(R u84 Z1013 84),(R u121 (R u117 Z2544 117) 121),(R (R Z5405 u114 114) u120 120),(R Z7481 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z7662,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u36 Z2669 36),(R Z5466 u91 91)⟩,⟨(R u71 Z365 71),Z1447,Z3373,(R (R Z5752 u102 102) u127 127)⟩,⟨Z575,(R u36 Z1826 36),(R Z4799 u91 91),(R Z6839 u28 28)⟩,⟨Z791,(R u107 Z2232 107),(R Z5222 u86 86),Z7060⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7774 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1171 71),(R u117 Z2864 117),(R (R Z5506 u91 91) u120 120)⟩,⟨(R u65 Z431 65),Z1582,Z3491,(R Z5837 u127 127)⟩,⟨Z632,(R u117 Z1914 117),Z4866,(R Z6865 u108 108)⟩,⟨(R u65 Z840 65),(R u36 Z2262 36),(R (R (R Z5300 u86 86) u114 114) u120 120),(R Z7192 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7828 u108 108) u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u57 Z1242 57),(R u121 Z2957 121),(R Z5598 u102 102)⟩,⟨Z480,(R (R Z1658 u94 94) u128 128),Z3823,Z6715⟩,⟨(R (R Z702 u94 94) u110 110),(R u71 Z2023 71),(R Z4953 u91 91),Z6895⟩,⟨(R Z942 u20 20),(R u107 Z2440 107),(R Z5379 u120 120),(R Z7368 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z1336 u94 94) u122 122),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5645⟩,⟨(R u107 Z523 107),(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z4748 u120 120),(R Z6762 u116 116)⟩,⟨(R u71 Z748 71),(R u121 Z2119 121),(R Z5036 u114 114),(R Z6957 u116 116)⟩,⟨(R (R u84 Z1020 84) u116 116),(R u121 (R u117 Z2551 117) 121),Z5410,(R Z7518 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7738 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1135 7),Z2677,(R (R Z5482 u91 91) u114 114)⟩,⟨(R u71 Z370 71),Z1485,Z3382,Z5772⟩,⟨Z589,(R u36 Z1830 36),Z4813,(R (R Z6844 u28 28) u108 108)⟩,⟨Z799,(R (R u107 Z2238 107) u108 108),(R Z5245 u86 86),Z7074⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7787 u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5516⟩,⟨Z453,(R (R Z1605 u91 91) u127 127),Z3501,(R Z5852 u127 127)⟩,⟨(R Z650 u69 69),(R (R (R Z1950 u46 46) u54 54) u166 166),Z4884,(R (R Z6879 u108 108) u116 116)⟩,⟨(R u65 Z849 65),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z5312 u86 86) u127 127),Z7231⟩⟩,⟨⟨⟨Z268,(R (R Z7851 u108 108) u116 116),Z268,Z268⟩,(R u121 Z1271 121),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5611 u114 114)⟩,⟨Z484,(R u65 Z1694 65),(R (R Z4211 u86 86) u102 102),Z6732⟩,⟨(R u7 Z707 7),(R u36 Z2042 36),(R (R Z4965 u91 91) u127 127),(R Z6899 u116 116)⟩,⟨(R Z969 u91 91),(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z5394 u120 120),(R Z7440 u108 108)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1358,(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z5709 u102 102)⟩,⟨Z547,(R Z1791 u43 43),(R Z4770 u86 86),Z6768⟩,⟨Z770,(R u121 Z2126 121),(R Z5042 u114 114),(R Z6990 u116 116)⟩,⟨Z1044,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5421 u91 91),Z7541⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13833 ok13833)
