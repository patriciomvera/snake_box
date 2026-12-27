import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 7969849198544423469064) (lf 90117)) (node (lf 3020202019) (lf 16643981319) (lf 8781442903887011250214) (lf 3020202019)) (node (lf 1044953874766045320) (lf 8265096210403906191418) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66527500755017) (lf 16644030584) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 221195) (lf 3506557) (lf 909828289194442764) (lf 221195)) (node (lf 97318390292645) (lf 8412670146501176623132) (lf 882809992917844030) (lf 97318390292645)) (node (lf 5839151171) (lf 981890278997311552) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 1130507970141470742) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 900822184887795723) (lf 8191210135125922136086) (lf 10134659219)) (node (lf 7986274327) (lf 981901273039798312) (lf 7986274327) (lf 7986274327)) (node (lf 52233044189259) (lf 125351037157452) (lf 52233044189259) (lf 52233044189259)) (node (lf 1153058959936815292) (lf 16845684774) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 8043618172539877081226) (lf 116557561544788) (lf 972881979022753824) (lf 8043618172539877081226)) (node (lf 1153027620231151800) (lf 954857684774584364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 119855223881814) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195173) (lf 1130534362313244752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3178845) (lf 6272559594774731063308) (lf 1335431)) (node (lf 1368103) (lf 10469310492) (lf 8191291208715307974694) (lf 1368103)) (node (lf 119860392116362) (lf 123157785346106) (lf 119860392116362) (lf 119860392116362)) (node (lf 136355080077512) (lf 1130514566271811592) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 774698310208405636) (lf 85767007469579) (lf 82473304375316) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 8486511165991677591580) (lf 15973417070) (lf 8707709976289488437388)) (node (lf 51132995510293) (lf 136352327729216) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523817079) (lf 138001058578458) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312403) (lf 102263642112058) (lf 6272631660065350516762) (lf 10537312403)) (node (lf 105015911276715) (lf 119853881704488) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 125351439925324) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 16443113520) (lf 3227907) (lf 3227907))) (node (node (lf 846763051944411276) (lf 126452897726550) (lf 828753601907441700) (lf 846763051944411276)) (node (lf 42336097181763) (lf 119858310889516) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789603) (lf 8456585302) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 82472499068936) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 855760899175350284) (lf 2483200005)) (node (lf 57727112241161) (lf 837755299711893532) (lf 118758665027626) (lf 57727112241161)) (node (lf 1695823) (lf 900825484362317888) (lf 1695823) (lf 1695823)) (node (lf 7315742765) (lf 16442818572) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302663) (lf 85771236130844) (lf 93468420816916) (lf 1302663)) (node (lf 11745452199) (lf 981879282806915112) (lf 8191327250706466537534) (lf 11745452199)) (node (lf 52232775720983) (lf 9150539933640156676168) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307046488) (lf 134703328296992) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14563860617) (lf 1008916276754251848) (lf 127553684439066) (lf 14563860617)) (node (lf 1564735) (lf 1032232) (lf 1564735) (lf 1564735)) (node (lf 105180088500219139439820828) (lf 14227783764) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3326217) (lf 118759604838488) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 119855828156506) (lf 7674638258362913259556) (lf 12819095703)) (node (lf 1026937276696404162) (lf 94566456573996) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474425541) (lf 14630600794) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 6493992579054663139336) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3539315) (lf 7674593209172499939340) (lf 319495)) (node (lf 783720904639398026) (lf 900805693153017884) (lf 107763951239216) (lf 783720904639398026)) (node (lf 53331750395921) (lf 954868679890862144) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040902830) (lf 138001058529300) (lf 16040902830) (lf 16040902830))) (node (node (lf 5436088337) (lf 837764092583575563) (lf 693636808134836246) (lf 5436088337)) (node (lf 106114751766673) (lf 1008911876090232872) (lf 127557308317776) (lf 106114751766673)) (node (lf 12691792317210438565960) (lf 126457259802696) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007675) (lf 16443015204) (lf 1007675) (lf 1007675))) (node (node (lf 85231410240267290920763402) (lf 9329000524) (lf 999890383049900064) (lf 85231410240267290920763402)) (node (lf 105565935583390) (lf 7822320301741961707564) (lf 105565935583390) (lf 105565935583390)) (node (lf 1008928926708908190) (lf 125358553464916) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 16845979722) (lf 3211543) (lf 3211543))) (node (node (lf 6644080675) (lf 15301640203) (lf 8781532974780047196196) (lf 6644080675)) (node (lf 57730333745161) (lf 7822320309438543102010) (lf 57730333745161) (lf 57730333745161)) (node (lf 13208400238713586335782) (lf 15033417824) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3195211) (lf 7453250292487068925960) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 8560172030501967134728) (lf 155659)) (node (lf 6778331173) (lf 1106046) (lf 1044936279760633894) (lf 6778331173)) (node (lf 58829979623499) (lf 954865384040333370) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738601) (lf 1130488177992351752) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1269899) (lf 3408255) (lf 7969849200743446724620) (lf 1269899)) (node (lf 130303739125925) (lf 9150539909450900865052) (lf 999903583229689918) (lf 130303739125925)) (node (lf 14295916739) (lf 8486511185782886891584) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 16845553686) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 102263641784378) (lf 118757322850326) (lf 10403111059)) (node (lf 170432221462550) (lf 14227767336) (lf 170432221462550) (lf 170432221462550)) (node (lf 51133398212635) (lf 1008926169741606988) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826438225983) (lf 1130525563401519142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51129505521691) (lf 14228217940) (lf 1044942872669356064) (lf 51129505521691)) (node (lf 1597507) (lf 954857686116761644) (lf 1597507) (lf 1597507)) (node (lf 140752589668560) (lf 15033172054) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162407) (lf 1130534363252768862) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3440993) (lf 5682272791614206427148) (lf 1597579)) (node (lf 6912598055) (lf 8043555121041219354652) (lf 8781623047872106397734) (lf 6912598055)) (node (lf 44535388921869) (lf 1026922978078392378) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 1130531058946473992) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 253969) (lf 981870490002604060) (lf 84672327663636) (lf 253969)) (node (lf 4228259887) (lf 1026906484061798428) (lf 1071975470918910040) (lf 4228259887)) (node (lf 12544200349672429617172) (lf 109956934762568) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8523800679) (lf 1130514567479771162) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295474325) (lf 12885426187) (lf 6494019610548032061466) (lf 14295474325)) (node (lf 9224227824150620029098) (lf 123152416636968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 15435874380) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3318163) (lf 1103500667773452336) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 136348502523990) (lf 7969741127546529169444) (lf 2214846487)) (node (lf 55530505183301) (lf 8486511174787770613804) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139264581) (lf 8412724223781565628506) (lf 57731139264581) (lf 57731139264581)) (node (lf 3326257) (lf 6493947543058389352456) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 1044912086343483404) (lf 10000343173)) (node (lf 57727649128457) (lf 864776895462899740) (lf 8781695107665167712298) (lf 57727649128457)) (node (lf 6375989323) (lf 109964048269376) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 1130517865075179532) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 9060401192) (lf 855785094202769428) (lf 1695903)) (node (lf 16040452263) (lf 94565113888808) (lf 114362363281476) (lf 16040452263)) (node (lf 1777753) (lf 13422477384) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 138002668584992) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139157) (lf 13422878792) (lf 747687700647411744) (lf 14564139157)) (node (lf 4362592287) (lf 837764095804915756) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001999) (lf 8486484175180238897236) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 1130511271360757822) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749213) (lf 123154631311456) (lf 8781442902787499622436) (lf 35736342749213)) (node (lf 1026937276495052932) (lf 864793388137316410) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307766132901) (lf 14630764634) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506491) (lf 7969732104954111623176) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3424633) (lf 93467883945996) (lf 1122313)) (node (lf 1417261) (lf 109961632350236) (lf 118759067680816) (lf 1417261)) (node (lf 123709085573321) (lf 954868681233039424) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407076245678) (lf 1130514567077117972) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 94567328825388) (lf 1044917583901622294) (lf 14026940557)) (node (lf 105564995960976) (lf 105561572507688) (lf 127558247841886) (lf 105564995960976)) (node (lf 136904298930389) (lf 136352864600136) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007709) (lf 1130517866685792292) (lf 1007709) (lf 1007709))) (node (node (lf 102815008792731) (lf 136348502523980) (lf 11408850976) (lf 102815008792731)) (node (lf 1581121) (lf 900814490588217388) (lf 1581121) (lf 1581121)) (node (lf 122610177917086) (lf 14227947604) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162395) (lf 16443490398) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 15436144742) (lf 7969930278730879074340) (lf 11208532131)) (node (lf 128107132035269) (lf 900822187169611834) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777063) (lf 15301689444) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 96766150443016) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 122054918258696) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 136348771008632) (lf 7969849215037097885734) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 12482953274) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 1130496974085505032) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42334217805837) (lf 3539327) (lf 114358605185036) (lf 42334217805837)) (node (lf 130304007577741) (lf 85769021210652) (lf 936856486981271620) (lf 130304007577741)) (node (lf 981901281160872082) (lf 1008911878103760960) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1859795) (lf 1130525562327777302) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1008908577555300359) (lf 7969930271034297679894) (lf 14161240211)) (node (lf 34638576050203) (lf 123151745466408) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1117012562409111628) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018081) (lf 16845717546) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164982626875817996) (lf 116556688949259) (lf 15570108448) (lf 10478164982626875817996)) (node (lf 11880144581317376901187) (lf 981879282807259180) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 7181475939) (lf 15301640278) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 6124949611188743929864) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 6272586616372495335436) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 774704904928591900) (lf 96768432144426) (lf 126455045701766)) (node (lf 44535388872717) (lf 12483117114) (lf 44535388872717) (lf 44535388872717)) (node (lf 58830516477995) (lf 1130488178260787212) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187979) (lf 1035913685531148316) (lf 855765297221861396) (lf 1187979)) (node (lf 7449468971) (lf 10469851164) (lf 114361960628286) (lf 7449468971)) (node (lf 119311307415701) (lf 1117002666804346952) (lf 119311307415701) (lf 119311307415701)) (node (lf 974951) (lf 1130534358689366042) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 1116998270033264704) (lf 7674611231267590848538) (lf 1237015)) (node (lf 9224227823600260169882) (lf 15301640232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869901) (lf 16643981388) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 134702926594110) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1008926172627337306) (lf 7010528450110397169700) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1008900882987483180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930430971941) (lf 9150593986731289870426) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473717) (lf 747672307484590088) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 7453223273088327909388) (lf 11074117765)) (node (lf 58827831894059) (lf 8265006121918684200988) (lf 936849889374634032) (lf 58827831894059)) (node (lf 14966989007) (lf 981890277923455040) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833871) (lf 1130485979774369812) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1140957193) (lf 9329000488) (lf 104463537258516) (lf 1140957193)) (node (lf 35737416622121) (lf 864793387331960872) (lf 8560199085085080240196) (lf 35737416622121)) (node (lf 53332287348809) (lf 119860189937736) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360888) (lf 747687706351681572) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 118759605059732) (lf 9060401228) (lf 882795691481792544) (lf 118759605059732)) (node (lf 8523341883) (lf 7822284272944942678060) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 981901275455766612) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 1130522266477199422) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884652048) (lf 15033524320) (lf 1044936279626416164) (lf 10625756950164884652048)) (node (lf 57729796874309) (lf 8265006138411358617658) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041039229092) (lf 1026943868799320160) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375425) (lf 7010510420318724866056) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 828759097855049740) (lf 9740205138888510980100)) (node (lf 59926403964941) (lf 981870486714155036) (lf 7674755358550294872112) (lf 59926403964941)) (node (lf 114912791167120) (lf 1008911876090413120) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007715) (lf 1130488178931875862) (lf 1007715) (lf 1007715))) (node (node (lf 936845489248239752) (lf 94567328989228) (lf 7969741119849947774998) (lf 936845489248239752)) (node (lf 102266595197074) (lf 116553870311464) (lf 8560289160376162697290) (lf 102266595197074)) (node (lf 16711885013) (lf 1008922871206674508) (lf 16711885013) (lf 16711885013)) (node (lf 2056429) (lf 1130534359360454692) (lf 2056429) (lf 2056429))) (node (node (lf 120409073885339) (lf 116557561380948) (lf 882802288551657504) (lf 120409073885339)) (node (lf 175926222913568) (lf 94563771973676) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 14228111444) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 16846274670) (lf 3391773) (lf 3391773))) (node (node (lf 11476983971) (lf 126452897923174) (lf 8781695104366632828964) (lf 11476983971)) (node (lf 128106595131529) (lf 981886979388571706) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071984270166999206) (lf 15301853284) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3244369) (lf 8781442887394336833544) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 8191291192222633558024) (lf 1335429)) (node (lf 125355869642914) (lf 85767678656540) (lf 118758396592166) (lf 125355869642914)) (node (lf 120410416439491) (lf 981886980462428218) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355080093924) (lf 1130507969201946632) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293082253) (lf 123154362793995) (lf 8191264172823892541452) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 981870487788011548) (lf 13960151120) (lf 8707709976289488486564)) (node (lf 46734814781461) (lf 126456722931776) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040053) (lf 1130493676758532122) (lf 2040053) (lf 2040053))) (node (node (lf 5704425491) (lf 102263910383674) (lf 855768595756744730) (lf 5704425491)) (node (lf 1414197357163397146) (lf 8456421416) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 104576584816600607743361050) (lf 123152416637004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 1130531061228175402) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 123154362794070) (lf 1044953867785797664) (lf 103914386137229)) (node (lf 14161633475) (lf 1116987273641639980) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 1117019159478976598) (lf 7181459523) (lf 7181459523)) (node (lf 3309867) (lf 7453115184498247565320) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 84671790792716) (lf 2483101701)) (node (lf 22542605918217) (lf 7084387479601361141788) (lf 8781505956480817807402) (lf 22542605918217)) (node (lf 100344827885064449117683724) (lf 12483280954) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 109412288176132714901618730) (lf 1130494775330652172) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695889) (lf 10470121500) (lf 8560027921910960783380) (lf 1695889)) (node (lf 11879702699) (lf 864785690750451752) (lf 130854635290686) (lf 11879702699)) (node (lf 1098995421161226388) (lf 8412670170690432434248) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 138000118136864) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 109960223178824) (lf 7969849208440028119066) (lf 10134659209)) (node (lf 12953559213) (lf 126452293746728) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 1008922871206690900) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 2056376) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 14630469643) (lf 8560054952304818077732) (lf 6375858207)) (node (lf 125908377215173) (lf 1026915281496997932) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134550210374361710628) (lf 1026940570264436826) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408183) (lf 936823494652723208) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 8781388846397831544844) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 105563585773596) (lf 1071957878195994672) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 105560230428736) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 1130494775867523092) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731785) (lf 1138728) (lf 118757188632596) (lf 2214731785)) (node (lf 11215841098488869093392) (lf 12482723880) (lf 122059347443786) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 9150593976835685220424) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 134702523777060) (lf 2056315) (lf 2056315))) (node (node (lf 50029725442067) (lf 119856096297036) (lf 792724797103849504) (lf 50029725442067)) (node (lf 106115691405487) (lf 864785693569187884) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364418591) (lf 123159530176596) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195157) (lf 16845930564) (lf 3195157) (lf 3195157))) (node (node (lf 10625756967207516209168) (lf 123154363039840) (lf 8191210142822503530532) (lf 10625756967207516209168)) (node (lf 57729259970569) (lf 105565599039546) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 15033253984) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8191102041038283653128) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490069641) (lf 3391869) (lf 8560081960708442816524) (lf 13490069641)) (node (lf 11068532859376786292772) (lf 10469605404) (lf 8781587024572645507120) (lf 11068532859376786292772)) (node (lf 1728595) (lf 105561572687936) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 1130494776001740822) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 1116987274648551468) (lf 12349259798) (lf 5570207763)) (node (lf 20669825044) (lf 622632) (lf 8560262142076933308496) (lf 20669825044)) (node (lf 16711885001) (lf 14227767372) (lf 16711885001) (lf 16711885001)) (node (lf 2105533) (lf 138001058676774) (lf 2105533) (lf 2105533))) (node (node (lf 6862900449933387776138) (lf 1008922874092453972) (lf 1507360) (lf 6862900449933387776138)) (node (lf 106115557171377) (lf 94565114150956) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517664) (lf 1035947767908483158) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 1130534361910591562) (lf 3178785) (lf 3178785))) (node (node (lf 15235113123) (lf 136348502524010) (lf 96768163708966) (lf 15235113123)) (node (lf 128107668906121) (lf 12482871354) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 15436071014) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 1044936277747367944) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 8191210127429340741640) (lf 155653)) (node (lf 6778298403) (lf 16644104312) (lf 855785095410728998) (lf 6778298403)) (node (lf 8560262142083443753096) (lf 954865382698156090) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500754985) (lf 1130480481410842632) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 352267) (lf 3539325) (lf 936849886958714892) (lf 352267)) (node (lf 97318390292621) (lf 8486457122796149047324) (lf 12752191550) (lf 97318390292621)) (node (lf 5839151123) (lf 119859653066816) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 1103489670912180246) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 102259682131979) (lf 8560145016600784257046) (lf 10403094675)) (node (lf 170428463366166) (lf 1008922871206674472) (lf 170428463366166) (lf 170428463366166)) (node (lf 52233044189211) (lf 7114244172) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826975227999) (lf 1130514568285077542) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1286173) (lf 14227767303) (lf 999903577189629984) (lf 1286173)) (node (lf 1153027620231151792) (lf 8043735273822407524396) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564909264) (lf 1026943867054456918) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227941) (lf 1130525566756962392) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3293533) (lf 7010429357724455305228) (lf 1597575)) (node (lf 2751782947) (lf 7084324429206577840156) (lf 8560226090190170095654) (lf 2751782947)) (node (lf 981897982089117834) (lf 1008908579568877626) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030211084363) (lf 1130517864806744072) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 774704907479523466) (lf 85771235721244) (lf 6125012668180596998164) (lf 774704907479523466)) (node (lf 1433647) (lf 1008892085552283676) (lf 936859785516154954) (lf 1433647)) (node (lf 12544200349672429731908) (lf 12885934144) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8121147495) (lf 1130507970409906202) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408787) (lf 954868679756480523) (lf 6493992588950267789338) (lf 14295408787)) (node (lf 105015911276699) (lf 14630469672) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331868874) (lf 15301640268) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3252619) (lf 16845766704) (lf 3252619) (lf 3252619))) (node (node (lf 103364630315148) (lf 9329000534) (lf 7010510435711887654948) (lf 103364630315148)) (node (lf 46734143692867) (lf 9150566939844758159404) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007363) (lf 16643981398) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 7674521149379438624776) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 882782497342226444) (lf 4630683653)) (node (lf 26940786647049) (lf 102265050841116) (lf 127554758180906) (lf 26940786647049)) (node (lf 5436465227) (lf 8265042170506912530496) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 9396248588) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433735) (lf 105562444922920) (lf 7453250299084138692628) (lf 1433735)) (node (lf 12819226795) (lf 1008900880973791272) (lf 8560262132181328658494) (lf 12819226795)) (node (lf 52232641470487) (lf 981894675970048072) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456473) (lf 2007072) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14564139159) (lf 1008916274136809483) (lf 7674755346455666966554) (lf 14564139159)) (node (lf 4362592315) (lf 136347898544168) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 1117009263874195540) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 138003206307928) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 119855223881739) (lf 7969786163542802956324) (lf 14966579351)) (node (lf 954873085387358340) (lf 136350985551916) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108474425509) (lf 1117012562409242714) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 828752500516749320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3252619) (lf 8560036924712169029644) (lf 1122439)) (node (lf 837765199746654346) (lf 8043681221830785957916) (lf 7674728336952530599984) (lf 837765199746654346)) (node (lf 101553310987325458780586000) (lf 8043735284817523802176) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407076245678) (lf 1130507970007253012) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 828747003898052630) (lf 5436219409)) (node (lf 864788446912544912) (lf 1026926274868150312) (lf 122060286967896) (lf 864788446912544912)) (node (lf 12691900403601495457864) (lf 1035937873914544200) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056411) (lf 16845668388) (lf 2056411) (lf 2056411))) (node (node (lf 85232590831888008332066826) (lf 1105996) (lf 1071947978161569824) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 900814489246040108) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123160269373598) (lf 9150611997831264501844) (lf 123160269373598) (lf 123160269373598)) (node (lf 3227927) (lf 16443375696) (lf 3227927) (lf 3227927))) (node (node (lf 2886000675) (lf 15301959780) (lf 114360215797796) (lf 2886000675)) (node (lf 12101532535098593320968) (lf 8043681238323460374586) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 131407277777123) (lf 1117015861346893920) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 8560054936911655288840) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 111059801817096) (lf 286739)) (node (lf 3020201989) (lf 1032203) (lf 1071957877524906022) (lf 3020201989)) (node (lf 58829174300739) (lf 981886979388653626) (lf 58829174300739) (lf 58829174300739)) (node (lf 57731139051561) (lf 137997836353544) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1400971) (lf 3441023) (lf 107761535320076) (lf 1400971)) (node (lf 130303739125901) (lf 954848891365916700) (lf 1071961177267748926) (lf 130303739125901)) (node (lf 14295916691) (lf 1008911876761583680) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 1130514567211335702) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 102260353220619) (lf 122055857782806) (lf 12013723795)) (node (lf 16711688377) (lf 1117009263874179112) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905995) (lf 1026940568519524428) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544902529118) (lf 1130534359494672422) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15944730714125) (lf 1117009264881107028) (lf 13959299104) (lf 15944730714125)) (node (lf 5570601027) (lf 116559775957036) (lf 5570601027) (lf 5570601027)) (node (lf 140752589619408) (lf 1117015860944044118) (lf 140752589619408) (lf 140752589619408)) (node (lf 3211559) (lf 1103512766159634536) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3490145) (lf 82472767504396) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 8264916049926136627228) (lf 8781695105466144456742) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 1035930175990972474) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030076801099) (lf 1130534357481406472) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385041) (lf 1008892084880637963) (lf 8559982885914686996500) (lf 385041)) (node (lf 7449485359) (lf 125354795368476) (lf 1071984267011932264) (lf 7449485359)) (node (lf 119311307530437) (lf 981894675969966152) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 1130517866014703642) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408773) (lf 12886040640) (lf 828755800259641370) (lf 14295408773)) (node (lf 9224227824150620029082) (lf 15033172008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 868428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 1130522265537675312) (lf 3326211) (lf 3326211))) (node (node (lf 4228128799) (lf 136348770959446) (lf 8560036937906308562980) (lf 4228128799)) (node (lf 55531042054213) (lf 1008900881645305900) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 8486511200076538052698) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375413) (lf 7010456377123196321800) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 6493992581253686394892) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 7822284264148849655836) (lf 855785096081817648) (lf 10920940892388331929636)) (node (lf 7449731147) (lf 900825487046672448) (lf 7449731147) (lf 7449731147)) (node (lf 15906668716) (lf 1130525561656688652) (lf 15906668716) (lf 15906668716))) (node (node (lf 1695919) (lf 119856096297000) (lf 972878684514615316) (lf 1695919)) (node (lf 16040583343) (lf 11543085096) (lf 118760409858116) (lf 16040583343)) (node (lf 53332287348821) (lf 1117002666804428872) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956054201) (lf 138003608223776) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139145) (lf 1117002667811340360) (lf 792723697592205344) (lf 14564139145)) (node (lf 8523358271) (lf 102266124582956) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 981901274113589332) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 16845881406) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 15033171975) (lf 855785095276511268) (lf 53330676293661)) (node (lf 1026937276696404100) (lf 7822284280641524072506) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 128108474179749) (lf 1117012562812010586) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 8560027915313891016712) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134925950981) (lf 3449251) (lf 7674611223571009454092) (lf 40134925950981)) (node (lf 26941055131685) (lf 9150485866255372320796) (lf 122057602613296) (lf 26941055131685)) (node (lf 123709085524113) (lf 116561118134336) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007735) (lf 1103500665894404116) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 1035922481624170540) (lf 6272631657866327261206) (lf 11879456905)) (node (lf 105564995944592) (lf 109956934729768) (lf 130856782774366) (lf 105564995944592)) (node (lf 15101272277) (lf 13422805064) (lf 15101272277) (lf 15101272277)) (node (lf 893021) (lf 1103500666968145956) (lf 893021) (lf 893021))) (node (node (lf 120407194837147) (lf 136348770959436) (lf 909820588183601184) (lf 120407194837147)) (node (lf 35738356162593) (lf 109962706092076) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 1117009263874359380) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 16846143582) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 15435874315) (lf 8191291207615796346916) (lf 11476967587)) (node (lf 114912455598217) (lf 109963645616186) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805324288167) (lf 1117018059967381604) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490125) (lf 7674638242969750470664) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 127552476479496) (lf 1106053)) (node (lf 125905692565667) (lf 774704900767809564) (lf 8560145025396877279270) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 1116994970223034426) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608659657) (lf 1130500272620437512) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 80999653353768227677749252) (lf 9060024331) (lf 118756651761676) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 10469687324) (lf 999906881764573252) (lf 103915460010125)) (node (lf 1744981) (lf 1026926275271098432) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 1103509462121775126) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1026922976333217803) (lf 8191327228716233981974) (lf 7748434236364146507923)) (node (lf 1414197357364863018) (lf 125351037157416) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 104576584825608357357961290) (lf 119855223881804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018049) (lf 1130514568553513002) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478164980977407000588) (lf 119855827861590) (lf 972891874627551264) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 1008900880974135340) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 125352782102614) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 6272523563778688778248) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3424613) (lf 6493947545257412608012) (lf 1089541)) (node (lf 126455515504774) (lf 94568469331996) (lf 7969786166841337839658) (lf 126455515504774)) (node (lf 51132458639373) (lf 1116994970223198266) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133265261609034) (lf 137998104789004) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187975) (lf 85771235967004) (lf 9932374036) (lf 1187975)) (node (lf 4228243495) (lf 85770363551772) (lf 118760007204926) (lf 4228243495)) (node (lf 1098997070630109380) (lf 109959619117128) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 974935) (lf 134701180551200) (lf 974935) (lf 974935))) (node (node (lf 5838725143) (lf 105562176995392) (lf 999900282681540634) (lf 5838725143)) (node (lf 12953559227) (lf 1117018059967332392) (lf 12953559227) (lf 12953559227)) (node (lf 6241869853) (lf 1032268) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 138001461477438) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 119853881704459) (lf 93469494558756) (lf 6375596059)) (node (lf 117111478853827) (lf 1026915280154820652) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 1008926171754922074) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 792708304429383688) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 7674584201973245181964) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 8412580074508629049372) (lf 972878686393663536) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 1008911876090331200) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324303) (lf 1130488178797658132) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731789) (lf 327687) (lf 107762072190996) (lf 2214731789)) (node (lf 35737416605737) (lf 954865381221548072) (lf 7969930296323065118788) (lf 35737416605737)) (node (lf 66526963769431) (lf 8412724213885960978504) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 1130494776941264932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118759605059720) (lf 5771984907) (lf 11006148640) (lf 118759605059720)) (node (lf 69823216705583) (lf 864785692227010604) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 8412724220483030745172) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 1130525565012131902) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207516225564) (lf 1117015860944044039) (lf 104464611000356) (lf 10625756967207516225564)) (node (lf 44535120437257) (lf 8412580091001303466042) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003056068993060733092) (lf 1035951066711900256) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408193) (lf 91268592222216) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 96766418878476) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 1008892084881031196) (lf 7969930285327948841008) (lf 26941055082509)) (node (lf 123159329751184) (lf 1026926274868330560) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007699) (lf 137998775877654) (lf 1007699) (lf 1007699))) (node (node (lf 1204243) (lf 11543085063) (lf 8560036930209727168534) (lf 1204243)) (node (lf 2523172) (lf 119852807847976) (lf 8781650089261079969866) (lf 2523172)) (node (lf 136904298930377) (lf 1026937269984591948) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056381) (lf 1130496976098770982) (lf 2056381) (lf 2056381))) (node (node (lf 102815008776339) (lf 981901276059746388) (lf 11811553312) (lf 102815008776339)) (node (lf 106115691421881) (lf 981879282807177260) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 1117009264277127252) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 1130517869235929162) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 868359) (lf 8560054953404329705510) (lf 12013854883)) (node (lf 128107668971721) (lf 1008908577555447866) (lf 128107668971721) (lf 128107668971721)) (node (lf 1108013067185963174) (lf 15435907174) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3293521) (lf 855785093397463048) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 8560226073697495678984) (lf 1597573)) (node (lf 1026915284114751620) (lf 1008892084880736284) (lf 122056931524646) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 119859250413626) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 128108541542600) (lf 16442785800) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049477) (lf 136348502523915) (lf 8191327223218675843084) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 119857237147676) (lf 14497022040) (lf 8707655931444491223180)) (node (lf 51133264076869) (lf 1035933475868033088) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007269) (lf 1130494776270176282) (lf 2007269) (lf 2007269))) (node (node (lf 5704491029) (lf 12482723851) (lf 10335027226) (lf 5704491029)) (node (lf 105016045559979) (lf 1008926169741606952) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 15033172044) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 1130534359763107882) (lf 3187075) (lf 3187075))) (node (node (lf 86321998758028) (lf 123151745466379) (lf 1044957166320730144) (lf 86321998758028)) (node (lf 15235375299) (lf 94566456410156) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 126452293746774) (lf 7181459491) (lf 7181459491)) (node (lf 3457325) (lf 8559919828922833928200) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 7453178237092054122508) (lf 4630585349)) (node (lf 57727112241189) (lf 837755297698627612) (lf 7453367404769078444074) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 1116994970625966138) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1130496974353940492) (lf 1941613) (lf 1941613))) (node (node (lf 1302667) (lf 1116978478555529244) (lf 91269397528596) (lf 1302667)) (node (lf 11879702695) (lf 94563100622888) (lf 8781560010671462629438) (lf 11879702695)) (node (lf 1098997070629994644) (lf 8486457146985404858440) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1693419988264484952) (lf 138000520839200) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12416376981) (lf 109960491614280) (lf 8191210137324945391642) (lf 12416376981)) (node (lf 12953559197) (lf 868392) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 1026937269984608340) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 138002266783818) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 14630871130) (lf 828759099465662500) (lf 10671579287)) (node (lf 117111478853765) (lf 126455380754476) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134568224772871192612) (lf 1035947768177016922) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424567) (lf 1044909887320227848) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3424627) (lf 6494001588452941152268) (lf 1105927)) (node (lf 102816082665643) (lf 864776898818342940) (lf 104465416306736) (lf 102816082665643)) (node (lf 1071978771065200842) (lf 12885524544) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 13503516619794991923246) (lf 1130496974890811412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 136348770959400) (lf 122055723565076) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 1116994970222805032) (lf 130855440597066) (lf 11215908654132681342992)) (node (lf 66526426865737) (lf 125357748158536) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 101166076616740) (lf 1040507) (lf 1040507))) (node (node (lf 50031738724379) (lf 123151745384459) (lf 11140382752) (lf 50031738724379)) (node (lf 106115691405471) (lf 105564659515436) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 9150593983432754987092) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 1103496271069052996) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 123154631475296) (lf 8560145024297365651492) (lf 1335331)) (node (lf 57730333810761) (lf 9150449853951027707962) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616103) (lf 1117015860944126048) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457347) (lf 8560036922513145774088) (lf 3457347) (lf 3457347)))) (node (node (node (lf 900799099506311300) (lf 3416479) (lf 8781442889593360089100) (lf 900799099506311300)) (node (lf 11068532859376786292748) (lf 85770363306012) (lf 8191327243009885143088) (lf 11068532859376786292748)) (node (lf 5839167571) (lf 8265123235300205346880) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1130496975025029142) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 909828289865531414) (lf 1812127763)) (node (lf 4228177943) (lf 136347495530536) (lf 8560289163674697580624) (lf 4228177943)) (node (lf 1117015867454554312) (lf 1117009263874179148) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2007277) (lf 1130507971215212582) (lf 2007277) (lf 2007277))) (node (node (lf 8043492070650799079562) (lf 1026937272333533268) (lf 118759604551712) (lf 8043492070650799079562)) (node (lf 141300197695665) (lf 11543347244) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944727638820388896) (lf 119853881704534) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211553) (lf 972891876976427088) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 136348770959466) (lf 7674638259462424887334) (lf 8338730055520019054755)) (node (lf 1044953874766045380) (lf 1116994970222952506) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66527500755045) (lf 16643981418) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 1071957875511640072) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 8560145008904202862600) (lf 548869)) (node (lf 3020234789) (lf 16643981323) (lf 12349390886) (lf 3020234789)) (node (lf 1663051) (lf 116560715481146) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 1130484879457419272) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 614411) (lf 3359103) (lf 104463000387596) (lf 614411)) (node (lf 130304007577771) (lf 954848890023739420) (lf 909831590682116158) (lf 130304007577771)) (node (lf 102157552558725185994768402) (lf 981890280339488832) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023651) (lf 1130511268676403222) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 954865384644313146) (lf 107762206408726) (lf 12013707411)) (node (lf 170432221659174) (lf 1026937269984591912) (lf 170432221659174) (lf 170432221659174)) (node (lf 51133398278219) (lf 704588) (lf 51133398278219) (lf 51133398278219)) (node (lf 69826975227967) (lf 1130517866820010022) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 18143888236565) (lf 14228185172) (lf 1044939574134423584) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 8265096202707324796972) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709958062288) (lf 1035951066443415638) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260709) (lf 1103509466550960216) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3318163) (lf 81373255860236) (lf 1204363)) (node (lf 3154452519) (lf 774704902915325980) (lf 8191327237512327004198) (lf 3154452519)) (node (lf 44535388921925) (lf 1026922976736215098) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084331) (lf 1130525561388253192) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 774704907278172292) (lf 954848892238331932) (lf 6272586620770541846548) (lf 774704907278172292)) (node (lf 3288719403) (lf 123155772080156) (lf 972888582535184458) (lf 3288719403)) (node (lf 12544200349672429731860) (lf 1116998269160849472) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8121147479) (lf 1130511268944838682) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 105562176667712) (lf 828753601236353050) (lf 117108525670547)) (node (lf 105015911211163) (lf 119855223881768) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868826) (lf 1117018059967332428) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260675) (lf 1130514568956166192) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 1106006) (lf 91270471270436) (lf 1302559)) (node (lf 55530505150531) (lf 981879285223211052) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 1032278) (lf 15504007331) (lf 15504007331)) (node (lf 3260721) (lf 6051225685288554807304) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 9395503116) (lf 4630814725)) (node (lf 57727649128485) (lf 837755301054070812) (lf 7969903260431649685546) (lf 57727649128485)) (node (lf 6376005711) (lf 8412616123096857378880) (lf 6376005711) (lf 6376005711)) (node (lf 7315693613) (lf 16845471756) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 116557292929064) (lf 96766955749396) (lf 1695879)) (node (lf 16040452267) (lf 1026915279751708712) (lf 8560289153779092930622) (lf 16040452267)) (node (lf 12618104422856315822162) (lf 1026930672914841672) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905775456441) (lf 2056224) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416360585) (lf 1008916277022687304) (lf 7969930273233320935450) (lf 12416360585)) (node (lf 69823350956091) (lf 7084387488397454164012) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 116556688965716) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 138003608961118) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 119856096591962) (lf 8191147092427720228900) (lf 14966841503)) (node (lf 1026930679425286276) (lf 11543756844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 125909316706469) (lf 119855224012890) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 7010501413119470108680) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3375481) (lf 8781397853597086302220) (lf 1237127)) (node (lf 837764100167843978) (lf 8265042150715703230492) (lf 8560172052492199690288) (lf 837764100167843978)) (node (lf 12396576851988690042896) (lf 8265096213702441074752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040706222) (lf 16442884116) (lf 16040706222) (lf 16040706222))) (node (node (lf 9731940489) (lf 954857688062918700) (lf 792716001010778134) (lf 9731940489)) (node (lf 105564995961004) (lf 105560230330408) (lf 127557845188696) (lf 105564995961004)) (node (lf 12691900407449987481672) (lf 13422641224) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056379) (lf 1130514568150859812) (lf 2056379) (lf 2056379))) (node (node (lf 85232590957989897477251082) (lf 622603) (lf 101166478606368) (lf 85232590957989897477251082)) (node (lf 105565935485086) (lf 8043681230626878980140) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 126458065109076) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 16846028880) (lf 3277079) (lf 3277079))) (node (node (lf 6644097059) (lf 1117018060974129252) (lf 118758262374436) (lf 6644097059)) (node (lf 99135754527527676485861384) (lf 8265042167208377647162) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608643239) (lf 126459138850916) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375437) (lf 828759097586614280) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 114358336749576) (lf 548883)) (node (lf 6778363941) (lf 1138814) (lf 104464745218086) (lf 6778363941)) (node (lf 58829979639883) (lf 1008908577555529786) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500509225) (lf 1130493675550572552) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1663115) (lf 3473791) (lf 8560172032700990390284) (lf 1663115)) (node (lf 97318390243469) (lf 1008892084881113116) (lf 13154844740) (lf 97318390243469)) (node (lf 14698569923) (lf 123158187999296) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1130517865746268182) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 981886982408585274) (lf 127553416003606) (lf 14161207443)) (node (lf 16644571321) (lf 116556688949288) (lf 16644571321) (lf 16644571321)) (node (lf 52232909905947) (lf 119853881704524) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902529086) (lf 1130500274902138922) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888187405) (lf 1117009265149542484) (lf 14496235552) (lf 18143888187405)) (node (lf 5570650179) (lf 9150539918246993887276) (lf 5570650179) (lf 5570650179)) (node (lf 1859683) (lf 123153758814294) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 1130534363923857512) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3514795) (lf 6051225687487578062860) (lf 1597587)) (node (lf 95668720124038) (lf 8412490002516081475612) (lf 828759099868315690) (lf 95668720124038)) (node (lf 42336231399437) (lf 126456320278586) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801067) (lf 1130484879725854732) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 253963) (lf 1008892087766876188) (lf 765693303332274196) (lf 253963)) (node (lf 3154468903) (lf 126454307012636) (lf 107764890763326) (lf 3154468903)) (node (lf 119311307530389) (lf 1008916274136842312) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040503) (lf 1130522264061280282) (lf 1040503) (lf 1040503))) (node (node (lf 117108525670533) (lf 1116998268757737479) (lf 93468823470106) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 1117015860944044072) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321755) (lf 136347495776332) (lf 6510321755) (lf 6510321755)) (node (lf 3416479) (lf 1130525564072607792) (lf 3416479) (lf 3416479))) (node (node (lf 6375612447) (lf 9060728918) (lf 8781397866791225835556) (lf 6375612447)) (node (lf 55531042086981) (lf 123156845821996) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162520101) (lf 1008926170412744794) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391797) (lf 84671522357256) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3539307) (lf 828752500785184780) (lf 13221568645)) (node (lf 1400875) (lf 864776896133988380) (lf 882806693846089776) (lf 1400875)) (node (lf 7449862223) (lf 954868679756578880) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 1103509461450686476) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 123154362794024) (lf 999900282278887444) (lf 7600842271574581133446)) (node (lf 8781505959783715651750) (lf 1116987273641295912) (lf 127556503011396) (lf 8781505959783715651750)) (node (lf 48934106603593) (lf 8265123239698251857992) (lf 48934106603593) (lf 48934106603593)) (node (lf 136904835801273) (lf 134705744511008) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101165137297544) (lf 109960223506504) (lf 101166075904032) (lf 101165137297544)) (node (lf 69823350956079) (lf 837764097147093036) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701903) (lf 119860995244116) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 1130514569895690302) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 15033491552) (lf 12349374500) (lf 53330676293649)) (node (lf 1646665) (lf 864793388808405050) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 1026943867457142880) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 6494001586253917896712) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 7969759128750899150860) (lf 40134926016521)) (node (lf 26941055131661) (lf 900805695837372444) (lf 127555160834096) (lf 26941055131661)) (node (lf 123159329751240) (lf 954868682575216704) (lf 123159329751240) (lf 123159329751240)) (node (lf 974947) (lf 1130525562193559572) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 94565113888775) (lf 6493992586751244533782) (lf 14026940553)) (node (lf 12550824099) (lf 1008916274136809512) (lf 130857453863016) (lf 12550824099)) (node (lf 136903762026697) (lf 116554004594764) (lf 136903762026697) (lf 136903762026697)) (node (lf 208915397443676) (lf 1130525563267301412) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 102814874558611) (lf 116557292945492) (lf 1044928579017981984) (lf 102814874558611)) (node (lf 175926223028272) (lf 900814491930394668) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051105) (lf 116556689129556) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244315) (lf 16443572328) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 15436177510) (lf 8560226089090658467876) (lf 12013838499)) (node (lf 128107668906181) (lf 9150485882748046737466) (lf 128107668906181) (lf 128107668906181)) (node (lf 1108016365787996386) (lf 125352782151780) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3539277) (lf 7969786148149640167432) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 130851011411976) (lf 1138821)) (node (lf 125905692565637) (lf 85767007567900) (lf 107763280150566) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 8265123232001670463546) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835915977) (lf 101164197568520) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000833945388945089052676) (lf 9060319243) (lf 127552744914956) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 8265123215508996046876) (lf 1071964475802632260) (lf 130303739076749)) (node (lf 51132995625029) (lf 125357211287616) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 1130534358420930582) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 102261695397895) (lf 747682203089240090) (lf 1220629)) (node (lf 1414197357364863002) (lf 704552) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 104576584825608357357961242) (lf 1026943867054456908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 1130517867088445482) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 119852807929867) (lf 1044949469739221024) (lf 86322065875085)) (node (lf 14161584323) (lf 94565114232876) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 126450951569494) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 6493884492663606050824) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3457381) (lf 828747003226963980) (lf 872488965)) (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 8560081977201117233194) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 102263037968442) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261609002) (lf 1103472078054785036) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302673) (lf 10470088732) (lf 1044916484389994516) (lf 1302673)) (node (lf 7449468967) (lf 136349911810076) (lf 122058542137406) (lf 7449468967)) (node (lf 1098997070630109332) (lf 954873077937373256) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130791) (lf 137999715434528) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777031044682629126) (lf 105561572507659) (lf 7231979445490303877146) (lf 10256777031044682629126)) (node (lf 12685107373) (lf 125352782102568) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 136347898544204) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 134703329247300) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 119856096428122) (lf 7674611236765148987428) (lf 4228112407)) (node (lf 125907571876035) (lf 125355869110316) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568226422340206660) (lf 1026940568922259546) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522869) (lf 882780298318970888) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 7969732107153134878732) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 8486367050803601473564) (lf 999900284157935664) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1026926274868248640) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324271) (lf 137998641659924) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3288473613) (lf 1105960) (lf 8191237155624174780436) (lf 3288473613)) (node (lf 35737416572945) (lf 981886979388424232) (lf 8781695121958818873412) (lf 35737416572945)) (node (lf 66526426882121) (lf 1008916274808094792) (lf 66526426882121) (lf 66526426882121)) (node (lf 9187586568371679461560) (lf 1130496975964553252) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 118759605043336) (lf 9328836684) (lf 999889283538255904) (lf 118759605043336)) (node (lf 69823216705567) (lf 8043645201829859950636) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451359) (lf 8486511196778003169364) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 1130534361105285182) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919820304) (lf 1117015861950873696) (lf 7674701308757696561188) (lf 87046201075363972919820304)) (node (lf 57730333745221) (lf 8486367067296275890234) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074083391570215076) (lf 126458870415456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 7674593206973476683784) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152083120300038) (lf 3219847) (lf 7453277316283856453644) (lf 9740205152083120300038)) (node (lf 59926672416805) (lf 1026906483658948636) (lf 8191291214212866113584) (lf 59926672416805)) (node (lf 1008921229322158224) (lf 105560230510656) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 811091) (lf 1103472078725873686) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 11543085067) (lf 96767089967126) (lf 1543675923)) (node (lf 2523156) (lf 123151745384488) (lf 8781695125257353756746) (lf 2523156)) (node (lf 15101272265) (lf 1035944469373550668) (lf 15101272265) (lf 15101272265)) (node (lf 2105589) (lf 1130500274633703462) (lf 2105589) (lf 2105589))) (node (node (lf 120409073901723) (lf 981901273039798283) (lf 936845484885409824) (lf 120409073901723)) (node (lf 106115691389105) (lf 1008900880974053420) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 1008926169741606998) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473693) (lf 1130522267282505802) (lf 3473693) (lf 3473693))) (node (node (lf 15235080355) (lf 868363) (lf 828759099599880230) (lf 15235080355)) (node (lf 119311039013001) (lf 1026922976333365306) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108016365787996326) (lf 126452293779558) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342673) (lf 12349145096) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 8191327221019652587528) (lf 1138823)) (node (lf 125355399856260) (lf 1026906483658653724) (lf 127554489745446) (lf 125355399856260)) (node (lf 113263322349706) (lf 981886981804605498) (lf 113263322349706) (lf 113263322349706)) (node (lf 1117020816129425608) (lf 9127813128) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 6346382602072256233604) (lf 85771235426332) (lf 8781695091172493295628) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 981870489130188828) (lf 14899675230) (lf 8707709976289488486540)) (node (lf 51133264076821) (lf 12885770304) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007253) (lf 1130496975293464602) (lf 2007253) (lf 2007253))) (node (node (lf 5704425477) (lf 12483387450) (lf 1044919782924877850) (lf 5704425477)) (node (lf 105016045559963) (lf 1026940568519524392) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 1117015860944044108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 138001058758704) (lf 3195139) (lf 3195139))) (node (node (lf 103364630364308) (lf 123154631229526) (lf 6272640672762163413028) (lf 103364630364308)) (node (lf 1017928978064244931) (lf 8265123224305089069100) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504023779) (lf 868438) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 81372987424776) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 8559982881516640485388) (lf 1409392645)) (node (lf 26940786663433) (lf 8043618171436002656284) (lf 8560172049193664806954) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 900825483691229248) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742821) (lf 1130500272888872972) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433739) (lf 1116978478823964700) (lf 8191102047635353419796) (lf 1433739)) (node (lf 12819243183) (lf 954857684640038952) (lf 7969930293024530235454) (lf 12819243183)) (node (lf 48934106587159) (lf 954873079279550536) (lf 48934106587159) (lf 48934106587159)) (node (lf 206716307161192) (lf 16845832224) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14563860629) (lf 981894678989979720) (lf 114359544709146) (lf 14563860629)) (node (lf 12684992669) (lf 8456585256) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1035944469373567060) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 114361558327376) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 1117012563415990362) (lf 7010555471708161441828) (lf 12819095707)) (node (lf 125907571875973) (lf 11543593004) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134568226422339960868) (lf 126458467762266) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3473719) (lf 6125057697579801018376) (lf 3473719) (lf 3473719)))) (node (node (node (lf 73735) (lf 3473779) (lf 91268860657676) (lf 73735)) (node (lf 102815948431523) (lf 900805692481929244) (lf 7969849220534656024624) (lf 102815948431523)) (node (lf 1712209) (lf 1116998268757835840) (lf 1712209) (lf 1712209)) (node (lf 13503584176538181550126) (lf 1103478675661520916) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 9060728872) (lf 127553281785876) (lf 5435957257)) (node (lf 11215908654132681310224) (lf 102263037575208) (lf 118761215164496) (lf 11215908654132681310224)) (node (lf 66526963769417) (lf 9150611991234194735176) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007723) (lf 138001058660388) (lf 1007723) (lf 1007723))) (node (node (lf 50031738740763) (lf 123154631229516) (lf 936839987327189024) (lf 50031738740763)) (node (lf 864796144299262110) (lf 864785694911365164) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 1008922873220038740) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277077) (lf 1103509465208782916) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 15301640199) (lf 107763145932836) (lf 2617548835)) (node (lf 48933703852041) (lf 864793391492759610) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208400242012188368994) (lf 123153758896224) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3342661) (lf 6494019600652427411464) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 3441021) (lf 882806691430170636) (lf 1138699)) (node (lf 11068532857727317475340) (lf 954848888681562140) (lf 8560262124484747264048) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 8412697187890150195264) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 1130500273559961622) (lf 2007267) (lf 2007267))) (node (node (lf 5570224147) (lf 94566456066059) (lf 104463671476246) (lf 5570224147)) (node (lf 7986470951) (lf 8456339496) (lf 8781695128555888640080) (lf 7986470951)) (node (lf 1794139) (lf 116556688949324) (lf 1794139) (lf 1794139)) (node (lf 2007229) (lf 1130511269750145062) (lf 2007229) (lf 2007229))) (node (node (lf 8043618172539944263818) (lf 1035944471588290644) (lf 12751192096) (lf 8043618172539944263818)) (node (lf 869299194305118384) (lf 1116987273641558060) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179345) (lf 14630469718) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 1130525566220091472) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 8456585227) (lf 7969786164642314584102) (lf 1351717)) (node (lf 972891882211803272) (lf 102263037722682) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 57731273498697) (lf 1032298) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 104462731952136) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548871) (lf 3408215) (lf 107761266884616) (lf 548871)) (node (lf 55528357437477) (lf 16644137080) (lf 909828290939273254) (lf 55528357437477)) (node (lf 50032947060803) (lf 9150539925943575281722) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738633) (lf 1130485978969063432) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 3383707) (lf 7453340366678639755276) (lf 1155211)) (node (lf 95119232770189) (lf 116558702215196) (lf 972881985465417790) (lf 95119232770189)) (node (lf 14698586323) (lf 8412724209487914467392) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 16442900502) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 954865381221548043) (lf 114359276273686) (lf 14161191059)) (node (lf 170432221659158) (lf 116555346772008) (lf 170432221659158) (lf 170432221659158)) (node (lf 51133398278171) (lf 136347495612492) (lf 51133398278171) (lf 51133398278171)) (node (lf 69826975096895) (lf 1130522264866586662) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 18143888236557) (lf 14227767307) (lf 13153894432) (lf 18143888236557)) (node (lf 1153027620096901296) (lf 8412670155297269645356) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668568) (lf 123152416637014) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309861) (lf 1103509466953613406) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3408225) (lf 8559955859918876213260) (lf 1335435)) (node (lf 6912548903) (lf 7822194192156302082076) (lf 8560262118987189125158) (lf 6912548903)) (node (lf 51132727140427) (lf 125356808634426) (lf 51132727140427) (lf 51132727140427)) (node (lf 59930565173323) (lf 1103509461182251016) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 139275) (lf 85771235803164) (lf 7010456383720266088468) (lf 139275)) (node (lf 3288719399) (lf 1008892086894460956) (lf 999917876880851032) (lf 3288719399)) (node (lf 12544200348022960848916) (lf 954873077803089992) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 991351) (lf 16845586458) (lf 991351) (lf 991351))) (node (node (lf 10537312389) (lf 12886007872) (lf 8560036932408750424090) (lf 10537312389)) (node (lf 102816351084699) (lf 1026943867054456872) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021967331803290) (lf 125352782102604) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293443) (lf 1130517867491098672) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 704523) (lf 7674593222366639472676) (lf 2214846491)) (node (lf 46734412161093) (lf 8412724198492798189612) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 136347898544214) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 6125012661583527231496) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 909804095509102604) (lf 9463472261)) (node (lf 57727112224777) (lf 7379562406379015110684) (lf 7969930282029413957674) (lf 57727112224777)) (node (lf 7449747535) (lf 900825485704495168) (lf 7449747535) (lf 7449747535)) (node (lf 7315497005) (lf 1130514566540247052) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433759) (lf 5771689991) (lf 8560081965106489327636) (lf 1433759)) (node (lf 12819226791) (lf 1035922479140667432) (lf 8781695118660283990078) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 109958277021768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185305) (lf 138002265882656) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563844233) (lf 1035937874518523976) (lf 8191327230915257237530) (lf 14563844233)) (node (lf 4362592303) (lf 8043618180232095678508) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701915) (lf 8265123246295321624660) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 134705745166440) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459926) (lf 123154362876000) (lf 8560081973902582349860) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 1116987274044571692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 136354072559706) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473723) (lf 90169080578056) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3408249) (lf 828755799320117260) (lf 1368199)) (node (lf 837765199679471754) (lf 8412616103305648078876) (lf 114361021104176) (lf 837765199679471754)) (node (lf 12396644407632502259728) (lf 8412670166292385923136) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407076245678) (lf 16845537300) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 94563771711499) (lf 10066591766) (lf 11879456909)) (node (lf 97318457409680) (lf 12885426216) (lf 130856380121176) (lf 97318457409680)) (node (lf 123709622493385) (lf 109959619362888) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007725) (lf 1103496268921569316) (lf 1007725) (lf 1007725))) (node (node (lf 85232590957989897410068490) (lf 1138764) (lf 882798990016725024) (lf 85232590957989897410068490)) (node (lf 105015844126878) (lf 8265042159511796252716) (lf 105015844126878) (lf 105015844126878)) (node (lf 123160269275294) (lf 1035944470984310868) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326231) (lf 16443441240) (lf 3326231) (lf 3326231))) (node (node (lf 6644129827) (lf 125353386295396) (lf 130852890460196) (lf 6644129827)) (node (lf 119311039013061) (lf 8486403096093294919738) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805726957799) (lf 1035953267077333092) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391821) (lf 7010555456314998652936) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548899) (lf 3211609) (lf 118756383326216) (lf 548899)) (node (lf 6778298373) (lf 136348502573176) (lf 7674701309857208188966) (lf 6778298373)) (node (lf 58829979607107) (lf 102261695627322) (lf 58829979607107) (lf 58829979607107)) (node (lf 13282196222757368004680) (lf 1130494775062216712) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1155085) (lf 3506559) (lf 111060070252556) (lf 1155085)) (node (lf 103915728511117) (lf 1026906483659030556) (lf 909834889216999492) (lf 103915728511117)) (node (lf 14698569875) (lf 9150593972437638709312) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 1130522263792844822) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 981886982677020730) (lf 130851950936086) (lf 12013756563)) (node (lf 1531963) (lf 119852807929896) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 14630469708) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 1130507971483648042) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 51129505521685) (lf 116557293273172) (lf 14898937888) (lf 51129505521685)) (node (lf 6644392003) (lf 954857687458938924) (lf 6644392003) (lf 6644392003)) (node (lf 6913040483) (lf 125351439925334) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 6051162634893771505672) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3375461) (lf 6125012663782550487052) (lf 1597603)) (node (lf 1035923583015338118) (lf 8486276978811053899804) (lf 7010555475006696325162) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 1035930177333149754) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076604459) (lf 1130485979237498892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 1026906486276390940) (lf 101165002129428) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1035913684658733084) (lf 8191237178713918963774) (lf 4228243499)) (node (lf 117112149942421) (lf 13422395464) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 1130525562596212762) (lf 7986798679) (lf 7986798679))) (node (node (lf 954848892909928580) (lf 1116998269764829248) (lf 7453250302382673575962) (lf 954848892909928580)) (node (lf 9224218816401005428890) (lf 125351439925288) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869909) (lf 8456585292) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 1130534360165761072) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 9329164374) (lf 828755800930730020) (lf 2080595991)) (node (lf 55531042021381) (lf 9150593961442522431532) (lf 55531042021381) (lf 55531042021381)) (node (lf 55531981545509) (lf 123159932829786) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424565) (lf 738665108095631368) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 90169349013516) (lf 10000375941)) (node (lf 58827831877675) (lf 8043645193033766928412) (lf 12349472816) (lf 58827831877675)) (node (lf 14027448523) (lf 105558888251456) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324327) (lf 1130534357749841932) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 126453166161960) (lf 1071957876316946452) (lf 1187857)) (node (lf 1450033) (lf 94566456066088) (lf 7674755369545411149892) (lf 1450033)) (node (lf 66526426882133) (lf 981894677043822664) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 138004682096672) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 118757323341960) (lf 116557561364556) (lf 855774093314916384) (lf 118757323341960)) (node (lf 69823350956063) (lf 864785691555921964) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 9150566961834990714964) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 1130517868430622782) (lf 3211535) (lf 3211535))) (node (node (lf 10625612834976808796176) (lf 15033171979) (lf 972878685588357156) (lf 10625612834976808796176)) (node (lf 48933703852101) (lf 8043645209526441345082) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041039229124) (lf 125359358771296) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3350935) (lf 828753600028393480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 8560054939110678544396) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 954848888547278876) (lf 130853695766576) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 981890277923536960) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974931) (lf 1130534358286712852) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 94565113888779) (lf 91269531746326) (lf 14027202705)) (node (lf 12550824083) (lf 13422362664) (lf 8191291228506517274698) (lf 12550824083)) (node (lf 14564368585) (lf 981901273039798348) (lf 14564368585) (lf 14564368585)) (node (lf 2105595) (lf 1103509463061299236) (lf 2105595) (lf 2105595))) (node (node (lf 120407060603027) (lf 116554004594699) (lf 101166881308704) (lf 120407060603027)) (node (lf 175926223028256) (lf 954857684640301100) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 136353669906516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 16846225512) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 1117019160754192486) (lf 8191327236412815376420) (lf 15235063971)) (node (lf 119310502109321) (lf 102260353368122) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266394278) (lf 136354743648356) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 8560081958509419560968) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 7969930263337716285448) (lf 1204357)) (node (lf 94569074278532) (lf 954848888546983964) (lf 114360350015526) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 8486484160886587736122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899593) (lf 138001058430984) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017446539126980612) (lf 9060401163) (lf 130851279847436) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 8412697168098940895260) (lf 13557497930) (lf 6936768500368374268044)) (node (lf 51132995624981) (lf 1026926276613275712) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056518695862450) (lf 137999044313114) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1946329107) (lf 102263641948218) (lf 765696601867157530) (lf 1946329107)) (node (lf 11585104751532957843482) (lf 136347495612456) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 1035951066443415628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303889002688) (lf 1130525563669954602) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 103914386186381) (lf 119856096297046) (lf 999917870841004064) (lf 103914386186381)) (node (lf 15235326147) (lf 11543429164) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 15435874390) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 76974940848136) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 7010456379322219577356) (lf 1409359877)) (node (lf 26940786663461) (lf 774704906270769180) (lf 855785095679164458) (lf 26940786663461)) (node (lf 100344237589254090412032012) (lf 136351925076026) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 109412288167125515646877738) (lf 1130493675819008012) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433745) (lf 10469212171) (lf 90169885884436) (lf 1433745)) (node (lf 7449600047) (lf 10470015004) (lf 127556100358206) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 8265096218100487585864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16645021926) (lf 137999849668640) (lf 16645021926) (lf 16645021926))) (node (node (lf 86871553228934) (lf 954873081494143048) (lf 7674701303260138422298) (lf 86871553228934)) (node (lf 12685107357) (lf 15435874344) (lf 12685107357) (lf 12685107357)) (node (lf 6510321741) (lf 981901273039814740) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 2007224) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 14630838362) (lf 7969759141945038684196) (lf 6375596055)) (node (lf 125908377182403) (lf 9150611975841031946284) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134568226422340206628) (lf 125358956118106) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359031) (lf 9127067656) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 8560027917512914272268) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 864776897476165660) (lf 1044936280431722544) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1035933474257207360) (lf 16040714443) (lf 16040714443)) (node (lf 69826438291535) (lf 1103472078591655956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957261) (lf 327691) (lf 114359142055956) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 102261695397928) (lf 118760812511306) (lf 91880723694654925561987088)) (node (lf 53332287332425) (lf 123158724870216) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445854496202495295672) (lf 1130500274499485732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 119852807847947) (lf 1044925280483049504) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 8412580083304722071596) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364418639) (lf 1008922871877861460) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 16443277380) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225552) (lf 1117015860944044043) (lf 7969849213937586257956) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 864793390150582330) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 1035951068054077536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522881) (lf 7969741112153366380552) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490004101) (lf 3375485) (lf 7969786150348663422988) (lf 13490004101)) (node (lf 11068262641749675245580) (lf 85769021128732) (lf 8560226095687728234544) (lf 11068262641749675245580)) (node (lf 123159329702032) (lf 12885606464) (lf 123159329702032) (lf 123159329702032)) (node (lf 1666398940256026706) (lf 1130493676490096662) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 1812111379) (lf 11543863340) (lf 7674638250666331865110) (lf 1812111379)) (node (lf 20669825044) (lf 125351037075496) (lf 8191327260602071187536) (lf 20669825044)) (node (lf 16711950553) (lf 116555346772044) (lf 16711950553) (lf 16711950553)) (node (lf 2105581) (lf 101166210834470) (lf 2105581) (lf 2105581))) (node (node (lf 120409073868947) (lf 1008922873824018516) (lf 1044931877552914464) (lf 120409073868947)) (node (lf 141300197744817) (lf 1026915279751970860) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 1026940568519524438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 1130525565817438282) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 1138794) (lf 7010555472807673069606) (lf 12013887651)) (node (lf 128107132035209) (lf 102261695545402) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108016365720846502) (lf 136354877866086) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277139) (lf 972878683709308936) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 8560262102494514708488) (lf 1204359)) (node (lf 125355869642884) (lf 85769020833820) (lf 7969930279830390702118) (lf 125355869642884)) (node (lf 119860593516682) (lf 1008908578226700346) (lf 119860593516682) (lf 119860593516682)) (node (lf 136355080093896) (lf 16845438984) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 702640716170477700) (lf 900805696709787676) (lf 5682272796012252938260) (lf 702640716170477700)) (node (lf 8707709974640019669132) (lf 8412724189696705167388) (lf 15570763880) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 105561572851776) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 1130500273828397082) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 1116994971498381370) (lf 6125057707475405668378) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 1035947767908483112) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 123153758814284) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 1130507971886301232) (lf 3219847) (lf 3219847))) (node (node (lf 103364630364300) (lf 125353386082390) (lf 6494001601647080685604) (lf 103364630364300)) (node (lf 1613893) (lf 981879283881033772) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 136347495776342) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 8191020976244990836744) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 765688905285763084) (lf 2483134469)) (node (lf 57727649128487) (lf 8412553052910864777244) (lf 114360618450986) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 7822320312737077985344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 1130507969470382092) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695883) (lf 85770967695388) (lf 8560036929110215540756) (lf 1695883)) (node (lf 16040468655) (lf 94563771711528) (lf 8191291221909447508030) (lf 16040468655)) (node (lf 65427317923927) (lf 116561655005256) (lf 65427317923927) (lf 65427317923927)) (node (lf 206716307161176) (lf 138001460477984) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416376969) (lf 981894675969933323) (lf 118757591285786) (lf 12416376969)) (node (lf 864795044787617948) (lf 16643981352) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241755165) (lf 116555346788436) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 138002669437008) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 1117012563684425818) (lf 96768029491236) (lf 14966579355)) (node (lf 125908377182341) (lf 1116987273641803820) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132963) (lf 1035947769519194202) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522871) (lf 6272631650169745866760) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3506547) (lf 7453232280287582666764) (lf 188423)) (node (lf 102816082649251) (lf 7822320292945868685340) (lf 8560145030894435418160) (lf 102816082649251)) (node (lf 53331750395977) (lf 105561572606016) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040902862) (lf 1130500273425743892) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288604689) (lf 9329164328) (lf 8781559987581718446100) (lf 3288604689)) (node (lf 106114751783085) (lf 954868679756480552) (lf 122059750096976) (lf 106114751783085)) (node (lf 103972048137830297584173128) (lf 1026930674659786824) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1007707) (lf 1130507971080994852) (lf 1007707) (lf 1007707))) (node (node (lf 50031738707987) (lf 125351037075467) (lf 972868784883023904) (lf 50031738707987)) (node (lf 105565935583406) (lf 900814488574951468) (lf 105565935583406) (lf 105565935583406)) (node (lf 123160269373646) (lf 1026937270387376212) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162391) (lf 1130531062973005892) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 15301927012) (lf 8560172045895129923620) (lf 2885984291)) (node (lf 57729796874249) (lf 900822185156345914) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 136354475212896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 93467615510536) (lf 3457353) (lf 3457353)))) (node (node (node (lf 106507) (lf 3473789) (lf 12349177868) (lf 106507)) (node (lf 11068532859376786243596) (lf 8265096193911231774748) (lf 8781695110963702595632) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 8486484164185122619456) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 138001058545686) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 94567329153068) (lf 7969849206241004863510) (lf 5570256915)) (node (lf 7986470935) (lf 116554004594728) (lf 8560289168072744091736) (lf 7986470935)) (node (lf 52233044189267) (lf 123151745466444) (lf 52233044189267) (lf 52233044189267)) (node (lf 1941693) (lf 16443031590) (lf 1941693) (lf 1941693))) (node (node (lf 8043618171440365453450) (lf 116555346771979) (lf 936853181466918944) (lf 8043618171440365453450)) (node (lf 9445602264933595545776) (lf 94566456328236) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490649) (lf 1117012562409111638) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277089) (lf 1103509466014089296) (lf 3277089) (lf 3277089))) (node (node (lf 2751766563) (lf 9329164394) (lf 8560081975002093977638) (lf 2751766563)) (node (lf 1044953874296242312) (lf 954865381355978810) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 57731273498665) (lf 136347898544234) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473749) (lf 7674701293364533772296) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p37738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x518603f940ea8a307142b4471b80c20aac057874d0e361e7ca2853ef81160b0c372826304d24fbaa28c6e528a1517e11b823d1c195176139826d1da9516e3be945990c61ceaa1dc061047a50eaa2bc0df1d6d515638f8f00a8a718bc781545186be0da416e544f81c602baa26c2f326fe0c52a25c8870f8151260648366a88f1b8ca22c08d083d510e06f80db1c1551061798e77a7361af23a2ce770e8950fe3ca8e779cee0b62a1ec26b1c6d50ee01b806ea8731eb4179543790ea1d129ddd3bb05b14c9633b86ed264a215aa1ac7350e1d50ce39a939ca86316dc9e3c677278e20baa17c05101395086a109422a85b1e2ca15c8750f2950a60309418a6b33c0c710941901b64d62a13c1a7030e02bc04a94258e9a21cc3a15423810e011c04e54218de604e40ce541f8de6011c02481a0a82f113ca0b541d88963d82a0dc0611e0150660f1822aa82f021c371841ea82b1b8c2b453f98586099a9dfc089277d1c7e7b893f90e3d504e59d824f15b150460259342a81f038c22387a69cef21d43d04723811a113c066471fa7ca087c16380670de61b943718367045a02ec06481a5038a06f401781db03d2067c2118e770e3e3aec74f8e3d1dae3c347968f25030e143c1378a288e3f017ca02940f0e461c7c135826d1c6d1c8e1558ec71c8e3aa47bb80df030e1134391540f8de6067c3718e3b1daa3a7475c8f131e2e09cc0c3850f145139de0e080bb043e39dc73d53f9858e019c9d593f8a81b1bcc37786e5070e0d7aa05c8630ec550266518c9d0c9e3262a03c76310c61d423d3c0af0eaa0b6c394c7290f4d501604080831d39500e0288216a80321cc3af472380be1c8a9ffc05f007203649dcc06f015e4ee439b53f9a7f24ff616393fb80ce08b23b7c84f0edd1c7e15880830dc6112c3178b9f04aa1e5438f874f015e037c74b850f1d9539de01593cb005e1b8c06481c50382108c73e8e771ce23a2c748826b0c5e143c5cf4ac795922b3c3278ac6a7f3006437986f1058e021c9fb8299276602829fbc6e503e2099a9fac6e506ea0d7a9f9c2c306cd4fc615e93cea7df0a9c03086e5277a0da41af53ed858e0d9a9f5c087013d4fa6309821ca7cf21d43b553e58de61bc4372829d0542022c16193e0a7c70a849f0c1eb04cd4f7e22a8568a7bb21d43a753db8ef207423c4c78910e61de29ecc1cf27af02bc9dc8778a7ab1b9437193d3811205f29dbd3b7030e021c72753d18de61bbc372835f06ce0af41c3472381f602bc3a6874f0ea21c6c38f87230ef21dac3b181d102c6151409a53cf8dca0d9a9e6c051010e1bcc0728217013a00ac0a2819d279706f498b53c98ef61d6643a8758a78f221c42b421f8dca022c10f53c581c23e029e1c889108f21ec423478f8f1e02bc3948754a77f1b9437193be843f0b0c13142198432006410f53c181124efe0848180a77b0b5c9ddc0af0f3e4ee6439874ca76f060c0c281871cde393c9dac04f01394ece37293b1816a02dc1b353af80ce4eb616393ab83d208b29d4c6f10d1619ec025804d0ba94e9e00d802f042d4e960269332a7471aa49d0c70d0e6b221439a887790ee1bb298bc6e50dc61efe044818086c31a8498b435f86c2031c1af47338e661efa396c3150f821f0c39a872d0f5621943dc82f30d7a08ec182537fa6fe1f020fac1f303ea1a5a878c22721e14e7e34c84ed0c2a1b3a398c73110dd4e763509382a6f34de43e0539b90ce4e6643d87ac8e5f21a439787d506d9119638d87ef08c94e5e35784c4a72b032c2b3539383de00c23e8c7350fa14e46356870ea71f1cd43e8836ea71b0dbc183938b8fa24e2644387b6a70f072c1b75385825206729c1c6db0e1d1ebe3d7836f0e5e1f529c0c88526ff221c3d5537d85ea4d2e376934b0f5d4dee113830490b7216c33b47738ee61ff643587fc8ff31fe440ac88710294de64438864a6ef1cbc3dd8306900b221c40253758dca0cac19682ed04c14dce43587aea6e30cec380536f858209829b6c6850cfa13a438886cea6d71aec9b4c57708ef21a4435882888db11b405c8476a6cf1a6c25953658d5a0d2c1825363899a4d8623d84a2a6bf07b40f59356a6bb0cac9ab808b03d60b0c130535ba6b6403a36bc7110dad4d6e9a9900ca6b30b643c488730f3d0cbe3728335065d4d5e372832ea6ab0ce4380535387b6404a3b2c84f0ec94d460e18136a69f02fc0628030a69b1bb4419934b90d621f20f7c1ed03de1a5a9a4c459019912460838490a68f1c4c36b53458d6a1b529a1c06307ee01ea9a0c4f30dad4cfe34c86d6a67b1b9461a533b80c603ac03d533980c60fc403d533790e61fba99ac2bf0ccd158e710850f1c49106e04683930835157e2b180c90abd4cce03180ed26630fac03d441b889e106a997c6ed06da21e443d87d2a65b21f439787af05e54cae29886df081218fc994c513264f1bb440a9325910e21da991c6bd0b6e4c86433883190f620c298fc6ed0f36215443f531d8dbe14c42048518a63714b428a531988d211ac06653178d7a1c3498ac8652627221c4425311822205ea987c6910d0e17cc2f6930d859208b2985d30b1ab2133c6c4530b89a613646a053098c1a137436053078d4e1afa982c489091600c2981c6e106860c4a11ac1f1058208d2980c52d0dbe151423f851298874c0426984d518854c0662084dd18e1) (ReplayFast.packedGroup 6 0x532637282bd2909522ea05876ca7c3522c5eb53dd802202bc9ee871c8f3320943cc4ed78dca3b5c786808b27c15316a628eb0a96707aca5954c7819611d2a62c3111e35530e2118f24a98307ac14e54bf810e1b941418262a97b0afc3325425a84a02baa5dc051050e07ac10b54b990ea52de3a780aea66f02bc23393370e9952d678683111e3d39c60458e70a9671b94045828104c952c6a2d81cea95f01549da54ad8d161a0c2f954ab86220582a54c05d01a2024c03894590e8d529e1888252a94b14b423f85450a29528e2a28dd0a943019c4425481818e5202a4fc08304a5246648c80ae82fb022437986e30dca0aec17180b501ce05f4a4ed3170206068aa4dc2d306e139c63728e70a93322243e1c87b0f855256a05877ca90302d4174546f8dc61bbc2af856908d2162a6cac6ef1b2950e63cc88250e9550be09f8e08a7ef021c073828d285d4f4643487d49ce307c416082668f6f15ac2af470f8e1e39c43db53ad8f3200444128726a67b0aec11653318d7a3d26376886710f621e2738c3511bf936ee3d8879190aa1e42619c017008e068c0bf4be9a7ae075248cc84f0ea5205e37986ef028a0e023dbc70f291652341a088170f6e39c448c86f30dde04ec1c049198f6e4eb248bc2bf28f51ede9df8817267a1c3c3db8103262e031c06481bf1d221c243328e948f6f205c9df86e5267a1ab433d868d0f6e12d448b8f491865245e37186e518324cf42748c0f0abe51ba3dbd3bf102e3944372933d0d5a1c3ca45948d16761bbc60187b7292a0c2c61989170992136426d849f029e307c5f48e8507d6162a48bce8f0d7e052c4338e0710f608e4a1c47b78dca300c40b86e5267a1ab4387948b291a0c24a4a87b70616221c61988651b761afa40bc6e5267a1ab43718c190e1e522ca4683410db2245c48c830b18663d24601847d0a5e36ec35f886710f6205c9e885149e934cf437186e5183219ec36c868d096a13242758c0f0d7e307c23f855110ce1cb498d49198de61bbc1c049178dca1c3ca45948d06821bcc377891718660c2c1c049178e1e1b9417d933d0d5a245c48c948b291a0d0459d86f30dc61bbc6158dbb180604a40918ac702fe1ed47508e9b0fb205144388e0907063c7444282471d3136ee37284cf181d30ae35f87ad90ce21ec3d68ac7822a0bd2398c7311001221615d93aa8e1f2cec3878ac71d023a8c37186e5123204c46dd8e631856060400b817d122e1bcc33d86ef0d1a22147a884b51806127c7a493f7183e068c0a7858b01ca4cc29fbc6e50996303a442c6e30dca3ccc60c933d110a307c2a3855f1ea5221637284f709ea0c346198be90c1a2212615c6e30dca3064615933c9b771b8c3728c19267a040c98b8c2b837e4f447a94ac79b761b94387835f1676246448b8ac7275a06f41b382bd05960b1c345868328aa089c61585ef0bf2221637186e518324cf4185888518654eb637186e518324cf4379867b0d1a394c0ce8a410236300c25a84eb2902307a563c6f30de2518c75093f51d3e4eb474c8205046e2b1c74d8299058e4fda9d6d46327ea3a7c9d68e9b047a051470448859e3a21944438885273a4f462a88c0e9e3b1a8435e470f8db21c3c0fe944c9b774f440de8ea08fa3022437186e5030205f4379802b002e040c3e882169b2b15c426085430b0e361a3e8c28d03451f06444872d90f6205a387c7d10d5a2cec36c872d062a1f043e287cb110e21ac3ec87ab0f76224417983050412089c6ca94990e1d365636c93910cf61a2c378949b1e3a1b8c6dd85511b29526e3718db50aa2363a78ec6110ba11cb63568b3b0db21cb23e8cb3b0db21f446ff86a70e591f463e88c9f16761b6437283150f82221c3d5830b1e663a840de8367058e0af477c949b1e391f466fe86d9062a1f1443587bb0f82221c3d58b3b0fa24d94a4dc23705e552666ff86e31b8615446cf54978d4e1af4182823f06d94e3e9c787c090d321ac43447558eaa02ba740cea3277e3a02a40c55f2901525673f93bf1d41524e405882d111d1fee43d87faa923099c787548b86d2522c1a5933ca91b1b94a46548f8dca2d245e0834516b152365eb948b86860d4464f47d1a8fa0db43e887c0a9131aac2a5870ea90f511c7a6548381121b94a415485837a0d9aa41c26504c600ac0639316a65b4cb437654818a8e3aba9dfc1bb277d51fe04486e30dca040c0ca817ea8fb0d4418a547b88a61992a3cc887110a4e72a3bce9d0c5e3aa22b1c5631c1151d622c8664a81b2b1c167940ca8e7114c0665471854a0a9c779546f8aa23a42a36c2431da551ae1658664a8c7040c9e54ac7859e2b1ca319454a76b07a410b4e55816a02ec9da4e2d9caa51ac71681851c6151ae0c681871ca5395672a8e97031638caa34c6e506160d7a563cac728c70b2c372946186ce0b2ca2ec0c90cc92b1e5638f7104421a2c3418bc50c9e17dc5dd53cd9d8e06a47454ac7958e1b8c3728b9f15922d2411b815d0dca2d241a086d928993c660d28eb9034e06a474e93bf1cf52b1e5e28f7104421a2c3418f190bee2b1a78cc6e506be0da49d982a700c2087c11b823d047e088ca2e94631c223b5478c93cd282238eca308f14a8cf0954a32c0af27ba1e52a31c083054e01843d382db0ca61e7c12a879390e61e4aa2ec0d52886037c71993cd1d6950f6a2e943d1c75)) (q (ReplayFast.packedGroup 6 0x50140d28ec50f6e1f3272ad4e1038d1f367448f111e9603eca55475f8a063b5a1abc1831d8a06140c38e671c8a4fdc72a875f1dc50b8e11181c79ce23c420a1c143001e3dbca7881c68287088c7308e711e223dbca0281a500ba07047a58311055e02bc0a1874f10ea1dac3ca94ed02c2002c12982691ed63dbc1118e71280a069402e80af0ea6213c3e6800f016a031c7b8870905c60d5a730c0c9018e1994a6b8f6a8287088c7388f1103823d2c1578f6f280a069402e80af0ea6213c3e694ed1ed63d2c15783111ee21c241ab8ec50dde1b940c281cb1846161c0a1813d1cc13b5e78782b11ea9394e75c81851cb51d7e0ef875e9c7f017409a4e37816a031c17342e386d20b8a5e6c2231ce23dbc49ac70f28ee3ac2381c6e30e12143c54e4503855e5372207c573266d003e2818f22801b0abc188800d001e059c20782588a07140c76242ff85fe4c92281c6ef0de6088c06480c70cca1c7c1c18e710dca140c3818ca317b2327412783511e1d1c0e73886e506d60b4ca098f0e8a07088c73880c9018e199438f82fd0dde1bcc1c18f6f034a017428194050dca1e9c6518bd9193a194ca628f548a0703241b58f550a06112ca43450386d63dbc1118e71280a069402e93bb0486140a316d41d1ee118963a680ae8a1b0dac1888b448a07536476f42fda9c60aa478742238192031c332822303820bf41c6c38d056a0adc77d438d9e160acc7aa42fd9ee2394c7b5822303821bcc37186ef0a060e0c17e850d071a189475b8efb1e063bd4384862c8c4b031c312823d04723b5a316c36b0a1e3212312c1a50dde1bcc0e083831e961c24312862d1d8e143c39d46258e1218b41b586250e7518b6040844d0dc632145e686258a1e3c92286c6ef0de6088c0e08383089a3dbc0d28e9b1d463a5c74f8709047a0dac49a8bcc85fb088c0e08503089a3dbc0d2808305fa3a6c7518e971d3e08f41b58bcc8a073dbc753844d2986069402e8081015e1d34439873705fa140c75b94ef29a9140e22694c3034a017404080af05fa0e343a688730e6e1d0c11181c11ede031c05d86e50a061894384850d0a1e3c4c13194bf04d2539c72346258102031c05d86e51e1e098ca5f826929ce38fa286d4c31e223dbc06386f30dc652fca59819f153a061ca778e368a071bcc3718efb1e063bcc384850f297e067c71c818715390e3606480c701761b8c3728423005e099c78842fd889a530c0d2805d010202bc3a788750fc21e543b582230382032405d86e3083e020422681a50dc61b6475682fd1df652447a6850f0c5e09546e28415082e1c0c1c642fd8dc61b6437287090622307461a850f0a1a140c31686251e060bf49924ead8dc61b947568ebea987088c0e08e531ede031c37186e501b2036c06880dd1d2e3afc7658ecf1d7638cc76494bf282e3ae4756cec7062218bc2878c188f1f1e3c115422384463a221c6c647001a0e341c793250312058a736c68b0d0617da729c22303863a22111c2231d892f3615a805d01b602bc3a688730f3e0b7242cc87b10b219da3b6c1e306221d7e13482528e771b8c3728343069630721c4c6e30dca32141a88bce844b15445e642238eda53a4111822527ea3be2112d4e90eda088c06480c70cca5152111c1c501b23dbc0d280c90176017437194f10ebe1df43bf8863109e1c8439d87530f4a394c037823d044a088c74f8f2d010203ec057801108920e24a614e5381b20694064805d0002394c11e82251e5a02bc22494471e49394e79180d91d591d7ea7880d9034a01740e781831ca61d7c43987370f3e397c0378033006a39b4756c2a705b939b605a80bb013e38f272fc23d1e45394e0d280d9039e075c37786e506be1bcca788387038a3dbc729823d1d3e3cb40c285711cbe05247954e53834a03640e7818303ae39b437786e506be1bcca788387038a3dbc05a80bb00ba394c07d8187026a53cc7258eed00a2027a729ceaf0ae253cc756813501ea05247294e6d8dca53c406c8f6f034a031c05d805d047253bc39b873b10e6218c3af877d0f46075c0e78e6d1d3e0a9c16b826904d6098c74e4e6d830607140d280fb030a061c09a94f31e5a392c73682a705ae09a472a54f38dc615142a58b24a9e34fd479c54ef80ba08e401c806ea9d353a478054ed8192031c33254eba8b21e8a3b6c6e506d20d7ca74876ca923031c05d86e503b6078ca4854e985f63d2a3dbc6e30ed621d43bd87b703a11db61b486e506be03647b781a500ba1bcc74d8efb010203ec1a1834b1df253a40c1819d02c204a40a4876d0ed63024783886310ea1d8c3bd813509960742a74cf6f1d3602d405d86e5148a06140c38e591c72013c04f54e7806a061c04954e581063c42a71c2af054a3c7aa70c2af1e953dbe0df8f6f1ed5533e3178f769edf3dbca6754df806a00dc71c947f1cb1533ea678f009edf03240638f6f089a19947b854dd856e3c6a7b7cf6f0192031c06080bb0dc608b401784231ec13dbe73881570e1e3dbca6dc62f1e21536606380c127553dbe06380c11ede53649d58ee2a9b353440de81a5010a39c47a58ec51e220abc9ff4f6f818e030411681e91ee2536477182471edd536606480c70bd219a2a6bc44d1ee1535675c94b31d69533ea6794d0a9a709a417154d1a77e3a22a67c2fb037a3d2aa66c449015d532e78f82fb1cf9) (q (ReplayFast.packedGroup 6 0x1c7ca038f7081ff03fc9f88f4a81ff0034055868b0d0654247b8400d801e1b943db80050156020402e86e30db21b94a85840f1ce2531417e845908ae0d4c7b08f6b1e963c4405783110e9e306460e88750c5218c4383876b0f2a1f840068167082203fc213440faa16003c3719419081e542ca0c80050102507477d8143054e397c787541daa160aa4a83950b2832197c2ec808100ba02bc3a888630f1a0014a0e5419800a020402e80cb08b20d4c7808f4b056608f4057875110c61e342a98f0100ba5064a0e550b800a3c8a72fc1e31cbe197aa84c5f72a05541e18880ab2a0b1b8c3728c1aaa071b8c6e48dc10c9e36f2a79d4471ee51db6a798f110eda3d2c7b594ff8dc61b94188870918391db63b68f70a98711642298f7c881f15a41a942518a8609442074005800a0aec00786e506ce530a605c6e30dca307460a854b1815530e7a5800527e339c405586e30dca3c441888c1a86a706c40d98f5284a3117437785730b121b8c3728c151b6636b412883531e1d3d6600782bd0dca0d8c1ba8ebc800b0014771c00f27e100160028f4a9c8b1b8c22094450c590016722800529e6530a722ce4529fd1c0e0c387029cc339840b24e459dc600143b6c4531ec900160028f4a882b21d43f04005800a110422394bd1ee100167ac800f0dc600142b4441381160ae406640059eb211641c68f01010206c402e80af0e9e21d43f087950e9a21cc3a18455019602fc05586e508263d843b68415082218bc0028e449eb33d647a55501888a3daa7accf5929ff02aca5e86e31ed653fc7b84f599eb23d2a213c42726493d66055805d1eb23b8aa7fc7091b913b8e05586e30dca3dac7808f710e1230741888f1129663b8c11c8b249eb306c422080cb017e020437284571ec23c0415980af0e9a1d3c43988750e861dac3ca87e10eda1044002800d1c8b3c4476b82631c8a09a404b476d856602e405f8081084a10a47ac8e451dae014c788876d014153f67798ed71c71394e06281370362032c05f80810dca00ac079810104ce059c0b183111ca553dea358f70a80f1a2c3418f0129ee3c8a0acc0af280e04d2055c0ab0dc6003c0ac8568a9f7039ca7854f98dc63ce6046842282b30564055868b0d0611647b88f4b1e723c8c38f8f0129ef17dc11e94f5966e2cec3278b409e73003c06586e51e7205660ac80d91d8953ce2288f64a9e3019c15d80cca9d33ae476b8e32a9cf392476b8f14a9c30c44a6ec62f1861079e3b587950fc2079a0acc6e30156003c9ef80ab001e1b8c0ac84410ad152461b58bd682b3056415781b101020174057874f10ea1dac3ca87e12922079c7b054d98576199272fc05d0bb2397c3c7441388b23dc212bc0b901960b9a0f3c311055e06c404086d90dca1444284800d0c5e104c12c8257186a191c0f387052649535622c94c5859219929e7c4592979056605581590dc6003c9ef415981564f3c31681c702b1530e007941482b3524415b81b11e22056405581b101023c0415b805d015e003c37194bf01161b9413182690e9a21cc3cf82b71e4608f416c54bf819615a20acc08b0102017405786e5057252cc76b826304ce09a40ed8f610e9e21d438e874d10e61d0c040805d1dc6391401c8158a95711442b454918156521e9e78f7084473d84788844304463d92a3bc2a905663bd2a0ec05d0dca3c047888f2301160b14133823d03b608aa9e7c6e3001e3dbe22c8568815702ac7b54ed7857252fa5e6c62b2649101e359932482b3500c049840702b20042055d3cf01562f347b78ed70e3e3d2a76bc0ab279e2f347b782bb290d2f365e6941d179a003ca3b80d901b6037476b82e31d9151de055947729ae06cc04094912955107e227841ea9573dc47a58f010e363c8aa48d477290f003c3728f399e960d8c1ba8f3885c7023437182e2a8ef02ac9e78f6f8dca0c447b78f7085c7113c07782e30845507604686e328394f3e5e6808d0dc64f3ca0ec0cb083d3b5e76b94171e4d4f3e3718bcd011a1b949e78f10a80700d404b53cf84ce00bc21053ad81720ba238dc23d0e353dbe3848c389eab3dcc37786e50b123b1c2b98c229dbf51643cb4e55801e4f3a055c0ab1ed5154e2ec86608157395406580bd0a1e06cc05580810dc6107c2a94ed781b6034471e4553858a0b2415f82a3019601747898f251e06036c11e81e30dca197c2ec878f0aa630e2756c26d0a1939561ab8bcd8a1e3d82055c0ab1ed50b8e01180cc81571b8c05582e30a1e003c3728f4d0f6f0b2c1b3435788ae1992171c50f06223c447b086e501160b14133802f0dc6115c211422388a6050e16286648157023422b841e801f031c0648f6f001e034406e80ab1c623aaca0b8665179902ae00780db01b23aec05593f51d7902ae00780d901a238cc06e8ec9282e3b1c1118e711d7253b4767862f0dc61b9475f80ab062230642038bf68157003c06c80d11c66037476494171d8e088c7388eb929da3b3c31780db1d7602ac7b794051d7e3ab41888ecb038639cc07d81431d6a07a414694028287017401c81df275a0962007cf6f1d4e050c3db94ed0192003ca23862c801f0b8c1118143038a39540078f6f1ce250140d2805d015e1d3c43a87951e960c441ab4e619d9e3d549db831104d2059c00582528eaf1d5c05747cd9d22143c74547b7838607147b782231ce2) (ReplayFast.packedGroup 6 0x19462c486511f01142e17e850b027e3cea285c00f280a3c4417e850b08a202ac7a5941b088202e437186e506223d9438f8c190c5e3b3c07080af0e9e21d43b587951cc11c7e188941b08821c7c0f388750e9e02bc0708ec48e3f110405c8f0b1d9e078c07080af0e9e21d43b5879504a609a49db816101ee04e4737471b81c252e40f346518dc61b9418894ff182a15cc767450b88b611747b08f6b0a1e1db2211c3f70c364ea403d42fd800a387a007c91701560bf47558e9701c2003ca5e42fda97a245c78880ab08b2003c171842305fa3b2c07094c288473dcc0708ec685fb0c4437785890a1e302a171cf4f01c23afa055c0ab055e0ab477d40ab85c63c3a007d41b08b21104a0280af001e02ac17e440f8a1e3d1217ec0b9057e0ba2055c9170dde11642c480050de60e04a178005015604fc71240ab800a02ac09f8e1881570014188813f0ac6302a007c74f10ea1dac7878f131d3a3c5c2878e52800b02ac00786e30dca0014046890f030200b472a8422800b02ac00786e30dca0bf4044818100564fe417e93bf081e00147b842dd909e1d72002c2dd000a1c3c78c862f2799103e20780aa85fb02ac00786e527e602ac00786e50f6d0b7628580ab001e1b949f680ab05fa1944a6482dc8ca303640028e9685fb02ac00786e505fa0a8c1b342fd8156003c37186e515aa02240c0802b27f20bf438f80050e1e017403486e50e363dc43cf844b1e0219443298f11047a2b7412793588e370bf4220946b01550bf60558e8905860bf404180851e250bf6002870f0e3e02ac56a8e8905860b2c3cf8f7100ba02bc3a688730e6e0bf4317871b1e053a26372800f06ce02aa56ac71f0156001474f8ea91d362b54220844b29ed2b5611e80051d520214055800f0dca4fbc3dbc7b71ea51c7e77180aa83730af41b340ab800a003c37186e503723a8c0448181005a02ac2108f4c815700140dc8ea30dc61b94044800f0302007c015870f01563bec7388f0f0c5e4c347b840ab800a06e474080ab03523afa055c0ab03723c7c0028ea30dc61b94044800f0302040c73182dd28761cdc439874d054e021402e80af0882112438f41b98372142e371808d000a003c3728ea7030200b421041b99ec206e428580050e1e39c4a6d8f708a17243c9df850b036a3a22285c90f277e30740dc838d0156243c56a850b08963dc2285d48304d2021400793d503060b749df805d015e1d3443987430e6e3a5428594df012638e4037828728d9142e042850a9d2b39f417d8ef495ab2b549f84e6784d20b6272dc36b039d24364868e948f3f3c94786862f1e5d142e134823d00ba4eea0dcc1b9298a3aba280c50b0a024c9217ec6e30dca0224007818102063c3472d943b1de506e60558005001e017437186e5017e0314065844108a611640dc806d121e0604015810304ce03fc7918f611cce0214057874d10e61cdca1d822d1e0103fea7182fd1e1902ae7a5879f001e1b8c07f94071ce20aec05594451ea5501e07f8005001e1b8c3729407011a108c753802d0301501e3cf80ff001e243c05582b9277e4fc460e8ad5a77e0014387862f15a94fc69df8be29eb318bc78a40ab8de61b8c37280aa9ea7001449a4eaf921e4efc73dcf011c930bec7444e4595aa2f8c3178c1d9e06305e17d8e8a97c73a5458fc2fb1e152b5677982fb1cf5243e0028ea6921b18bc73d4465815e11943a6479f9e960afc33280ff800a031405f8ea7277e3a2407f82fb1e010b8e1598ef2815702249ea8181003e040c05580cc8373036406e8ec881ff001400786e30dca3a9c0c0802b267902ae07381a280db06d40dc8e91277e3aba002c00501b63c8c036800501b23d62036c00501b6036475d800500da036475f406d801e02ac00280db01a2037407f879f163e0aec171890d019e1b8c37283111832243ca78845100da53fca67406d801e02ac00280db01a2037407f879f019e2c7c37286e3121e53c42288f8915aa001405586e30dca01b45f1846918152c7e7a586e50dc602ac486831101fe1a2c34185f7182e2b5407f86e301561b9460c8c1d0c9e089c785490d800a036c06c8ebb000a034406c94e88f3f1b8c3728f271e9e3e04a73831129fe30647be862f1ee61154a7940ff81fe114ca5e800505bb036c06c8eba81ff001406e80d101b6033c055800f0dc61b947938f4f1c92539c15f8311010e2434066845929862b5400280ab0dc61bbc372806d17c6302c27a8582800b03fc16e8005088251aa39dc36b179d0b7616e8f4a8e3f15a47a943898e760e2207fce45000900362208142800b0014055950b001a1e7c7b8871f01fe1b8c3458683164a2c8432785f7163d395606583668f3f0034207c2cb1ca90036055800d081e3d2a20fc08d083d103e1889504801b00347388f0f05bb001405582658de61bbc39d8383071100363f0950b01020174207838d015e1d343a7887310ea1cdc3b582651e9602ac006824d0eda1b8c37283111832511c16e94531e150b763f0808101560c440b3800300ba08f403742659e963c043f0808100ba103c1c680af0e9a21cc3cf950b01561b8c11e8f1104ca3dc459286e30dca193c60c834505b9099604580af0e9a21cc3cf86e50f1e076c39d826504d20b5a72fc3e908e11f860d881a71d7d00360068447290e540207fc23d28a90036002800d01fe)))) (q (q (ReplayFast.packedGroup 6 0x18bc17d8ef284a71b943cf94b527c1089637186e5179e2f5c287862f1f11002e37786f3001e0e0c006947703620204371800b1e063c947bc8ec700c20dac06f8253059a3ddc285856908820892285cf251d8e037c04086f30dc6391c0cf8165030e032c52d8a570aca194c2b58be8859b3b1c7bc81b101021b8c37294d70e1202bc6428bdd0e9a056c43982658ef2073a129cf251d8e0dac37786f307061b94789816786222f62005c6ef0de6003c1c1800d00163c8c0f381671d8a51dc1b582531e161a2c34185f72811094e06f836b036202043718f71089615a4112c06101161b94065845104c609a4143940f277a08dc77441e7801e1bbc37983830f9a3daa0b3c6e3297e059604586f30de21b949f1826280171bbc379800f07060034a3b81b101021a2c34182cd1e4609940368063044a021c07280cd08821144a0d85f704a60c447b281650e9e21d43b587950a16002c0f1816703ce3c2a285c6e504b218bc767836b17b1094e78d8eb906d65022112c00f001a1bbc37983831e461bc4372829d033e142c11282650dc652ac007800d0dde1bcc1c18f23033e142c18886f1053a24d413286e30ad2078c030947703620204220825310ea1d3c51c8f6484a70c44040879503ce094c1368e4e8a171bcc378829d28ee1b8c36c8f1b1de63ae471d806106d6061c48c8a4f1446296c52b852d0a2219043828bcc80db00143728e2b1c22382c31783112921003603686e5058a022c13381eb04c609a40079477036202042858f031e4a3b947638061046e0dac06f800d2779142e007806d058a517437886f301160b14372826304ce07ac15081db004209a4a3b81b101020014006850b08b203340728be31c25142e37786f3070651dc0d880810dc62d1c5f180e5019a114c2c4941b0a163c1475b87e11e11142e37786f30706154c28583888aa702040d89477153a1d44431878d0aa608ac11b813f1db92f8e0028e0f1c16510ca2f806106d64ef25a3c0050dc61bbc3728e131d763cb4072850f019a114c2c48f270ae631ec60a83451b6501b6a76806c844b3adc7568e3880db003c0368f1306223c9437986e30dde0e0c763836b1ede1b8c3728bcf17ba08947bb406d80da114c371856904c924660d880810dc63c3471d8eb9030e03541b581d514ae293c3bf840d12312b563a980ae84cb1bbc379800f07060e34132850f0a1604fc7a247cd8a1e0e2239dc6f30de21b9414e819f0e760c443e689350a1e3b2c7568e4a926b1b8c3728bcf168e0dac1368e328f9b1b8c3728ebb1c7a3cb40c3850f14791cee3718f0d1c763ae478b818706d6143c527438d800a1b8c3728e111c26382c2b183110e7501b60368ef30622003c77a86f30dc61bbc37283831d6e0dac5e7850f1ede3c220b2c443289d01b6007806d28ee1bcc37186ef07060e347b780e500c206c4040890f0622078c54e874f10ea1dac3ca825304d2508c49a818302ca058407d87cc953b28e47938ec91efa037ca664a39888602bc07180e11d7524d60729420921f1bbc2c486e31e1a3ae478b8f150fc30dac287857318f50e3637786f3001e0e0c371819f1ede1bcc378829d0dc61bbc37285890fc20c441c6850f147a2fc460a8bcf168e02440e58e328fc31bbc2c48f0d1c763ae478b8f1508520dac2b98c5280db001470883110dc63dbc111400f8dca003c05d80c7034a01b47518ea91d36021403082b329da24d475894b31dae098c133844b1d3238c41348019007e1f8404b80d31d2d1f860028e09085a10a475293331d551c0e00286f31c56158c7128e0b29fe384476b819f0e06380a3aec38105d1194628794ff0ca11c7e38485731b65108e0a583f58b16157a1c6c6e51c963b2c7be8187085228ea111c6ef0b12001437186e50ac638947118e0b01af15cc60a406d9e963d8473d800f0de61bbc0e182fd027e0e042078388801f3a9c7a5806d071a1b94007808b0572099c010822307ea1c1c7b094b3010218b4a0d824d1c9253f47828ed30852035c01f94271d6d0fd67b086e5001e022c15c826700423b5c03682fd01d61a0c34585f7019a116c211868d04460064379867b0dc61b64377850b071201ec999881726320fd425981a10eba1b3c1a88dc51b7e36046d98d131b962a746a886a30b2e14e431f847b26491c1e07784510199088e372800f01160ae438d826680db3a9c7a5808100da245c007808b05721b94131826904ce3b5ca59824d2836088c383871b1ec24f3c34194bd01723b5c48b86e501160ae413380210032093437986e30d161c7c7b5850f0712198403d85f3102e0fc417d81a11cb23bf4a7e8f05031610c4538471f8dc61b943e68e8d1c5e10a45f883511a251c1e00287071c411c6e0158021026d1c1e0028e0f1c46383470182b3007e10a406b8097a84a025a007c00f00da1f8449a406d8e0e3a8c9e7806c8e0f4f3c1a9400f9e963d847888707126a003c05594050e3e5054228871a8f6f0d2c51c471b86221b8c372871b183218bc5f1471b8c5a506c7248f0b1e0a1c6c75b476d8a221424382862b0c464c92383c76d1d4d140638385008edb003c7888f4b279e245c18886ef0b121d742858f608ebb302c78482fb1d21142e28787cd05f63c22007cf11001e24d4285875c8ca33e2437786508ebb3d2c7b086e30ad21c7e18886e51ee218bc61a87091ed5) (ReplayFast.packedGroup 6 0x4f540c181cf0efe213c3a980af088211242b48e2481e700147088e130de61b8c36c86f128fe040c701829d262e09b4a478b55037e2d7431486310a02389204fcf4b00164efc60e800b277e1bbc37980ab07060e24a3b81570e1e059c042840d013e052c0be81b501e602d40678423015d03ce00580ab0d061bbc37983830712055c387840d013e052c1c680630cf601ec07983f70d9e0c32079d3bf02ce51dc042817d036a0fd43a888630ec6108c0df81a5036a4efc0b380890dc61b940bf80f305f604d478384c11e11108e9ea81a5830606921fac085147202bc79380df1d9106960da874d10e61de417d8ef51d6e515c72d417da77e39cc73e81ab01be0dac057874d10e61de40eb81cf1d1e15c40c18e91037e4f52055c0ab001605f47a6815700ce39c4787870f267a18bc0158f71262e0324a62417d81560aec738806700161bcc37786f1034a0e040be888505c70a7c111c0e705d1069605582bb00ce002c3458683267a08cc00c802b262e02d417e807b034a245c1fb85ec834b002c0558067267a00ac98b81bf277e055c38782fd016a052c0d280c90dca0224371817f0dde16241118ec71d163dd47bb8571098230341a88d8c8447060c15d8e71277e53643af890d00be0ba41b483f50446021417193d887eb3ae43178ece85c7140c0708f58844b00b41e440d7800a385a055c00b01ae3d340028e1901121bcc37186e501563b5c15c8267005605fc0d181451e6502ae0028e19071a018c075807b079a021475f81571d0206a477d93bf02ce1c3c0558f0f0c5e18a43188f71122e3d3c1718443015e1d343a8887310c61fbc3b18f33088606a40028e190db205140a58e631ea203d42ba813508c60c0425e842681af002c04f80eb01121bcc37186e501ae3b5c15c8267005605fc0d1881705d1035e00580d704490e3602480890de61b8c3728c32844b055c38793bf1c89035e15f800b277e027c04486f30dc61b9406b8ed704ce00ac0bf81a3028a071e1128e7e81af0afc005809f01d61bcc37780d7038e1d72112c2fb1df1071e9df8c1d013e071c0758063008e01ec0a58145122e0afc9df8661295a0fc4112838d05f63c142128efc871b1bbc2c5867b0d1a12d417d8f051cb23c1c77e849f19e215d475b42ff84124c8a112c6ef0b1619ec34684b51d1a39cc7288e8f1d0a15d424f842519e1071e04f80eb057e1bcc37882fe81af035c005416780be018473c40d78fa20324a5e409fa77e001470782fb1c0d01b603393aa8017002c753400f83d2003616493fa80173d2c37786f3001a0e0c0058e710dca003c7928ec71e260dac0b3400f8016003437786f30706003c03680d7038e0c4404f8225010e003c188809f01da39c403386f30cf61a2c378933300f60fdc2e78353053202821a9c1e9043908963798e710de20a7418880ed00ce19ec34586e5266601ec1fb85cf0436537437986f1053a1b947978ecf287a143210dc1e90435088e221844b1f01035e005800d0dde1bcc1c1800f1ce201b41118311013e035c11286e304a302d405c8568844b39c437786f30706035c03386e300f60fd437184f50abd088e37186d91e1a3c6c75c836b194632743b68c8281af243c32883111e5a3b2c1b5822480db002c164947b00d9027e37186e50092011ca0f8e2d147a29042048a3a80db002c164800d0dde1bcc1c1800f1ce2501403394c5017e02e406484590e762d1c0238e71044606c4033806d079a01ea036c09f1ed63d94762850f01c60942007ce71000a384c1c694d500d90036005800506a6003470c80d7001a002c0028e190846003a006c353001600140068e2101ae003c00680051c42108c005400d86a6003c005800d0846035e07582bb1ce21bcc37882e72942035c14f4503a78a3b3a211c0eb05761bcc37186ef05d2108c1c0400d800a38ac0028e7100190d4e007800b057651d204fc4431ec9003e7a5800b1ce2003c7bb8f130622027c7bc87091eaa002c7388f131d8e001471086f30de2035ca508e47033e0a7c772818704de28da04fcf771d8e1b8c37786e5122e16247b98f550ae630542a88c0c801f002c007870301d60d4c15d8e71280a1bcc37894a1013e035c17fc29f05cd035e07582bb00ce1a2c341804700f60fdc2f68232813f0bfc04f8ecb01c2110c06b42ff9efa194478a40d78dde162428186e501ae027c7c48f17062218bc0ef891528ca096204fc6ef0b121b8c28786511e361c7c75c400f80160aec7388917001e03ac04f82e884471bbc2c486e51e223dac7b28ec5062215cc48840d78dc61b9476a8eed1d6a0c4428780d6813f1bcca5080eb057639c4378866505ce02fc14f8047102e067404f400f800a384418882228017002c0078ea31d3e1bcc37783831d2e0dac17f8ea28017002c7a542c5858a19a2285c063009601ea17fc6e5059b2f641a88ca284a70f3423341e78a221424992400d8dca5384708400b801a003ca3b86f30dde0e0c00581e71e063c94763806106d6037c1668f770386305a0f3c00b018e02ec37786f3001e0e0c00686e503ce070c129826302ca0a1c2a982690712142428894770362020436c850b06d6037ca46840d0e0a18ac311874f05fe39e23a7c0610f4d1c167858ef100c208dc9de450ba9963bd2129c6ef0de60e0c129850b0aa73adc17d8e728a170daca46890d163e)) (q (ReplayFast.packedGroup 6 0x24d61ad80cc921f0af40e287068f070714487425583be09543c182109233040409b491783a2025448ad4370ef5244629d86ec87230e44395490f85964d22486c759023d221ea2d81d0910b03b49a1488385e622069cc887f8fa60db23b2c57503a10a5609a87650e3d0a4e14a82930e0121f601783c490f718949ed48798596199a43ac49f023d21ce0e2856090d7047c431c2dd0e3d2186010821690bf1c9c3d5429b808e4faa14bc29b0dfe0a5a42ec0510141216e2e583c690af014442ac0e927d51d2607d81a70e861d24006875f02c2073c187836906b9214e07480a090a31bb43eb836e872f0e5c1ca8696909f0b2c1b2484b860a21169c487aa9087036c152826b03be50fc12a47838f061e5a420c7530fbe15da3a2c745012520fe366861e812f01fc04b478f80c21e3a41dc6db286920d60d493fe9067020ca53482d8db650ca415c07f29510d8636d8360904b17e49ad48238dca4d72410c1a91c7d207603f9402902f1b84a2648138dc251f22b1c0050ac5204636d939090170f749a9480980ca4d42400c699268101ce02e807280df0174037407180ba01c203ac05d00e918e636e86388c6f1b7431b46358dba18d2319c6dd0c65145e36f85168a271b7c28941618102058212ac08304a9058e0408162812701fc049422b80c208aa09ac05f026910460428410812b01fc04a42598106096220bc085082d1c2e36d870a86271b8418945198dbe146228ac6df0a291fde36f931a86331b8418c43178dc20c5a18ac6e106291c3636d870c8feb21ac42d47eb90d620fa3f4c86b10111eee43587ba8fcf21ac419475190f61d423f0c87b0fcd1dc643d87708e3b218c38e47d990c6210a3c1c8630f051d6e431875a8c4b21cc312470590e61c123ebc7d90fad1f2e3ec87ca8f6b1f643da479d8fb21e723bbc7d90eed1f7e416882a8fbb20b440e47db905a202a3e8c82d10011f3e41687ea872321541c847cd90aa212a3d3c85510811e7e42a87e88f3721543ef479590aa20d2393c8870e4d1e3644388448f0f221c41d47818f9e214a3bfc7cf10251de63e787f48edb1f3c3ee476b904a21423b4c8250f0d121642784848ec7213c408475f909e1dfa38cc8750e311d7643a87808ddb220c376475391021bb23a8c8790dd91d3e43f86ec8e9b21f4376467790c219da39dc85f0ced1cae42e86768e4f215c33b454190421502392c8230a8112163fb848487231f6c1c840118e560042390c72700211c7e39280108e3b1c8400847198e3a0042382c719002108b606c805d0459071e0d381c68e07019c99e46d78dbe529236ac6db29111b4e35a939e8da3022c9b746cf8d321b5a328c699268918c634c9346814b021c05240a1810e02822e8c69b0ba11076046841c88430234210423180ce08c2117c067045d08ce033823284cf022c133426181160982131c08b04c50cae372832a8c5b1a6436744b58d3a12d2292c6e30a49149e37185268a531b8c29445238dc6148a09bc065026d0276043809c8147021c05145cf8d36173a2ebc69b0bad174e34d85d28bab1a6c2ea44bb8d3a12ea25bc69d096d12ce34e84b289731a7425c407b80c601ea314c6990da1188e34c86d48aa71a6436943318dca0cc2196c6e506590ca637283288a570224988417b811205ea0bcc08902f105fe044817e8a231b8c295409f880a027a286c04b2675140e0769410846b019c11a4501800a389225ec0051c45118e0028e20888300147094427800a3842211c0051c1d103e0028e0c881b001470543f5800a381a1cec0051c090e360028e02871300147044385800a38a21bec59f073908b6a58806e838f020407b818502c106963d8818190aa1e6a0bec0db287503fe15480df06d60b5a079c5cb078902be1c286f906f902ae90382fb21f5027e00594c900160af43728367019219947368f712a06002c15e86e506ce07149fa840f1d41003643987688017003479d800b015600349df8f33038e027c73880fe813f002c055800d01ae0e340318157277e1c3c37786f306fe022437186f10dca0e2420681c71ce2027c98b817f018e02d40df822d03d20a6405081a3028e03cc0be8ebc813f0e3403193bf0d161a0c0158103045a08c40a880b7059201ec1fc85ec801b3d2c04f80670dde1bcc055838300164efc002800d1c423c947638e8b028a037c1b5814b1eea02bc0df8f770b0e13042b88c70815f3dd49df8e8b1cd203d40028e2100be0e3476393cd0de64f540c181a3039e03943be807b10c61d8c09a84c128de3dda006c0ab013e39c407f86ef0de60e0c00580af028a052c079800d018e06fc0d28ec502fb1bbc2c381b502fa037c1b58180834b11247b5418180be021404486e30dca059c0bf818327b105f63728f2b1e5a13042b88c71181a0d146c6416780ce00ac116400d801602ac37786f3070639c407f80af01124f540d180e502ce0034762416780ce110406682c90c59003600593d5030602ac37786f3070639c407f80af01e606d402f8085001a037c1b593d8801b019c005838d0de64f540d180e500f61b8c3728089030200ac0558e711e5600343cf8d9528de3cb2079d4d1001502be04293bf000a384ca218e071c16017c0da836b01e6381407a8167037e389422480af0e9a1d4443988630ef21d8c0eb81350a8a0e220b3c005277e381c02f80850dc6) (q (ReplayFast.packedGroup 6 0x25844c4824f0c82021c045853d1c5a419c0c3916492c3260447b837321c222e40468087011214f44b08647012240d47b0852713fe3ddc8905285817a02ec1b383808e771cec903c7d1094546c629d8e20a33b102498051298676067a890c543105943ae167827aa14f191c8754373a22a3e041858a0706e6247485388f6a1f70bd43da88710d7d429e85380bd004e4fec1bd833921f6443e324869b0e0143ee1ba910f0672021c045802713c6381487d829ea21f021c044819b1172232e7bc8f270622232a87dc8d90d4e18ec4fb82090b2223643049322a14f0ce481fc08701160a7414b86491ed540ce27384b29efb1e543d8437386e624724acc11503410d861a883609197021c0448f7d1e4d0dce870837312b2232a811d09f1375256613480bd01623e241739021221e228c0ad8958a04302fc05d808d01123d362b3852691a3219c9cc82f2919709a400a802711a243ec46582172045234605e82690162021c045808920623e24890827305ce44a2465c087011209bc135903286e7438445c903f06f23e0487088d1204209a400a8027042e0de41b980bd27f63d340a2909f214e232a468c269002a009c10b853302b6408c1348f2b040a234488bc24f1c5942b62c885b6a0433de41279020a07f1c5413480bd017602c417383670705408605e80bb06ce3ddc7934f7981163de48108187031642b2810cf79010e022c8108185207d445605e80bb011a0d9c005510f937622e4043808b0112056c0489023206609ac81850fb84d23cba7b0cf61116543ae3208960a1c30cec79d50b1881218ca853c08b040a408c853831123463f1411e91bca14f46c487582fb233942962048512a14711f4252509f811a022480c50898a6e1d32820c4090c6d40be252902d85ea40a63da8802a047021c0458089205a44841369122a033121c2944f89802a009c10b4f7d9efa0bec84f90e1031a40a27c0c0bb004a04da2f1c5e30d2d3df60438089222a428c0c6902e9c5b1b847164e039c060a7a7bcc087011602248189117031a42927bbc35113fd3dd61a889c49ee70a747b7c0bd01620ba27b5c015004e08727b2ce330c693d860ad89b49e5727dc32088f69e4f021c0448f271e553d4e3538f529e4f3c9c858818b20813d663e187b89eab4ddc4454f2b9e5644627a9c3070d7e3d4639988709e9f14341c34f4d804a00540974f4b8a8e14527a2d1392302061c8444f3b810e02240cf4f338fea222a797c0bd01620b9a796ce9509453cae853818d206d3c9e0c2818720453c7e15d8f1e9e4b014c05041f98db6190432793a283ef07dc0fc86969e47020c15287549e3f07a41174f1b90a60cf49f54f198ace3c5e05a84729e2b03bc239470580c207743824f11810a11243124f0f8ae215d480c4f0d81ce0a0c0504f0b837a0c940bc4f098d521c32783d47910c93c1699086bc9e0716442dd4f019de6033404493569dfb3d249834efb8f8214523a0c77f0e813be6886910f0bb643ba77ac26d012650e4a4f4875808621d2779c08b058603320acc05f02b13bc60d78161291604d276fcedf293d3bb61368ee983c6527a772c05900613b8e0ef826f293d3b7605c80b70cc93b5e0dd8109026d1dd60de832506c5064e29f8091087e1dd40c94ed58c6a0d04126832885d70a4407380a085cb0bac05b82e49da74dcc3ea4ecf8b0e162427a8470921f243c1c34ecb884a15da764c4f70d9d243e487858a9d8f089c9014ec586820e0275fc58f0b6d3af623d84cb09493ade23d8eb69d77163ca184eb98fbe223a75bc4cb0daa12943fe888a9d6b13dc2c34eb18e261c02757c10302f13ab62598eab8d22173a754c2c306c93a9624384b29d4713a47474ea181d211ca74fc7131d3b0c2c2a943cb8b16161c1c3890f07010f061e0801b07953a6e1c983c29d3318b434285d09d2f1ed41794e958fa21d4a748c52d0af13a3e24384b49d1b18f47114e8b8ff620c42da867509453a2624384b89d0b0d1418b4e81877212ea73fc34b060d39f63a787cd0c6d39ee34885d10b9e01641ca83c29cf31f14739d37305e939c62678e59094939be1a0832a9cdb1fec2a588270aed39a61cf84b29cc705c42924e6187724d9a28bc5470a2d39663e88e5590de1afa729c6a10d7d0d8e16183629ca3219c35f4e4f8b42167c0184e1f8a72387a725c4870a45392619a87009c1f14bc7074e47a7a20dba722c4c90d7d38fe09484b49c7b046c0c94e39899e3882719c7cd0e9d38c60a4819c9c5f1bb433586be9c5b21dca2583189c573d2435d4e298f3e206a712c1eb04c1388e04280831c2138867a486be9c3f020403f8e198396064270bc6d71032384e43486be9c23164431b4e0f88fa1462706c2c3064a52123bac79f0ee9382e042844b0c49382600b8216922b073c48a80929c0f014c9f54e0580aa08723a1d4010e85380e34d821c8cc7114c3314d958a3a14aa6c0c4f50b0931ee15e82e6986703ac421c04d2671096611e8843055a078c0be87370f26096417d8816983b0b9c60bc0cb08e1302e05a82e697d313f42b04be388a2159a055c0ab25092f7615e837516a92f5e1cb83c2979f032c2394bcd8fea20642894a9d81ce2a725aac0ef05d12d1e03281c101992c7e1bc8700953b0a3442e4a41a7160db251ec04f014128eea0093da947303bc2384a378b1e16ea511c2bd05d1) (ReplayFast.packedGroup 6 0xf1a9c6c0c301660b9a99dc0c500ce018c01194f9013f027c23151e5a3ca0c7c03181491fe926862fb89a0a14714bc85151e5a1b60c7c8f283d3267615f49c6533b82924a628f2d0db063e0f348f2857d029213aca02933b25214e360a4929ca3cb0f34275940502924a4a86dd3e3139943064338947a7320bd2466c2fb25611d760339219276e485a2bfd1e507ba478a1cec39d07ba0f7c972439da5ba0f84970431fa7c60f3403380630046004c85d8f9d281e435c9c683df21ba0c7c1e285cb119a42da18fc0631f3a503c86b83df21ba0f7486c80dd271a399486d80652142019c85d839d27c60f340598023002615fc85981a909d6216c4a383c7216e1c042d3803903ba08e4a7787390e7a1d743af821103a2075c134818306d20cfc04e9025030e09bc854831f2181501e0318f9d07ba501c86c54158046004c27583c2a81f018c86d8065281e50461e69310919b08e4466540f8afa053aa04c0c5016611c2a03d38d09d60f34a02c02300260f0a9f1c56b27c5500e2c8863d0b6d3fbe2ce85d08f1f07343c74fdb9fde3f6a9f9c6210c3e16742ea53f1818602cc310864905cd4f8e9f993e302924fc29ffc58f0b694fe62e58e04a7c725049f193c5079a0314059847525b917d69cc82f88be317d434285f0a7e74f141e680c5016611d486b53f1818a02cc1e693c508ea4a6242dc0230026216a9f7c0b300264faa88dd3ef2236062c82253ef831a061481c53ed8d421c2a9f1c4dd09a226a29f0c94109f54f6e10482f2a7b3083432285bca7ab14e445a53cfa6763fd29e6d3c513994e4619b934692834e444a084f9139a25249e2c45f12c5227e322889ea75311ec9cb538da6de0f4c869536f80c63e724bec97d11894cee1e9928c928f008c00985c7078d25069c6894100ce018c0098021203a489446a8239048247bc97f93c50439250646a894106164dba4a0d39108ba018c4a08947080218549d4494792824e4406180b300c6004c0108947043a25241ee8fc7046e0ba47f4494780c64f144058227128e1ad499d53c58c224ea24a0d39108ba030c0598063002600844a084010c2e087417493bd80ce018c7e991a5a34a090c8fc4941a7224edc03389410aea456a9dbc06700c60f747e95391a71a4e429d5c209233d217e42f82f2a753089c4f453a3846e08e47f6539f9efa0bca4bec22712f94e469b7830b25be4e4446a80672436030c11e8b5524d54e460319010a71b03140608566a5d3486c97485db25d54dbe06080c50ace4a729aec0c50186019c35a935b8cca17d29acc33307014d561b49344a6a70d2c408935186da4d263eb88909fdf08dc7f7534782e206729a2c0c301660ba29a1c33307054d0611e823923754cf63f484c4a677019c99cc59d0be54cce11e924ea637004c010821ca623031405984749c071bf4701530d80324fea942c2a70f1d48de0d781b127194596348869503f544ce19a832aa2572a3c2698a9ea24b14743df512183ea4fea77ac2a51de91d5602f81b70ea9438e05980b10726015c01850a7821a04da835c1951d5d419e072807aa06b0efc02a85d4a047391c3604f778e9e1f34319481b8f9a206a2d4c7ab0f6a1c9c43885a90d753dd60328063029d3d8637283330e0126c632189b09d6f1c549aa4e9b89120f1274ac3ab147b16442da49db8cde40ba4d8c3a90c0e16d24d7cf71059619824d1c5351d6d267637f8997833e28f40ce48b98b3a22e24c4c5d10b9e016474d49818c8e02444bcc74f0f3e10fa4b8c52d0a8e144a4b0c3b5077a00c2112c017044925761a5836e92ab13ac747494f80a602924a2c479264902ae48e83731f0202f405d8367017a009c9fd80bf011a022c50680ab06a248dc4fb86650c5e4a2a49dc6b511e31c4c31448eb8e2613c42a948b3810e02240cd456187720ffa138c91d06e6158438a8271116613dc2a988f1017e02f405d86b511d619a41b388ff0c9e0d4494548b386e6438405e80bb011624ec459824f06ce23041a8923692770dcc05f80bb011224ec27e815b0ad244cc4a2824f134615444ff494581160224895493b86e61c544a7893b049e023404489451369253e38a8f75011a02244a2c5290d0e23a249dc0bd0176022c1b3923691d313dc2a9427184e2281a45cc6130b9d22b635885972649228e13990668ac309c42b08a06913f081c2de45619172251444f83731146427c2b088a69147227c4538945113e0dcc4518561817e02ec04489970ac222b2451c373010e00a400a88a311d225c44b0893b12aa02441d383c320f925162a18937113e265c4ce8547135d24de04680890a4d227e44f88b986760dcc3899284913f0dcc05f80bd0176022444f856106ce22e4899928906a23dd40ad88c0917322e44d8854b138922e62a2855113b522b60ad9132914b009c9fd489f86e60234044909f114614a423c88f70e26154c05f80b1010e022c4b0846f113e22944bc894f126e024422f88b920d5227e85386e1115a14d444f48ad899222b427c89450a7a1b84853895d074e3cb24b0c71309f2154a44fce95113d22e61278980914702fc05d808d01121a1c2b38510913f11ec2658ebd094613e408d88a3074e227a138cf8106e623dc87089611172408c05e80870116009c044853302b61b84895903521c609c437687cb062a0bec9fd912492c323dc1b990e11172))))) (q (q (q (ReplayFast.packedGroup 6 0x456c01b83cd00b6008c009904500fe0344079817d0e8e024c04a826903ca454ca7781dd0e721c643ac83a1023e461c24983c282fb03cc82280d100ca439c07a806722b600dc1e694590eb601bca77811f05f609048a9849322fa464442d8bdd230e0f4c8c540f3a08a019487380f500ce456c01b8183223603cc17d917c81e7007c0608179061e030c05983751e1645a4a69806722b6078c15680d100fe0f3402d80230026527c3cb879928b21c743a5806f29de20741209153074246440799186813b0c7c032822d21ce019c8ad80430182007c0be82a70e6e1e4c17d917d04b2060c04e904522363c2c0bc9169061e3bb204ec31f008608b412c818300ce456c0be873f0e520a9c11e80db0166004c733809c84b3019487380f500ce456c0be87370e721d64a1b80db006e0f3402d811f092650148c383a70746025470e904522d252ec8a988950e0908b602183cd00ca507c12c822d050606a40d590f9220e0f4c1ee83df278a4414884910d0d9a50147a984eb13a90a0e021831f01b200dc1e6806700ca0acc90b910724ce03d40be823d054e1cdc44394010ad6208458f92dd11260a0a159c043063e036401b83cd00ce01941e983df278a07443be94590eb601bc7ce830102fa43bc90a82b324390c06032926124da43d4159c85b01ea124c08f422d9f420e449e2804307be0f741e98259063e036401b83cd0046004c15980f5035208b41ba81d10efa1d6c08f849307860c3496584f7139908b61e6831f008609641c883d307be507c18083dd056603d49aa822c8603018c17e83cd00ce0c043ae42b380c60bf40328e8722120acc886422d81b200dc0d481cf045a0bec3be8239255a4adc3ad91d3023e124c42d4391a83e019c0329299242e441c9a2837511990c0677f921d05671b3441a4283835203d406c803700b61cdc39c873d280218943ac875f1042047c0e884930ad615249f04259a83e010c18f80d9018202cc033801f0026060c0c6818504b2485c848913d013a05e4134830f05664fdc14191e3247e53bc0ee82ad1dbd0ace00f80c102f20c3c032910700ce485c93382b302fa0bec39b92b10f263c2c774923e84b30c7c0c6818301660194009825927d640aa12cc183063e06340598067002609649f5905c84b306a418f80f50306007c02183d307be42dc1ee8185031a036401b806305fa0f3402d93ef1c8641fc84a8e4121261b3441a9073056605f417d87370e720c0484294011e162084834808304b238743128481081616641c842b3803e0a9c15982ad24b63c2c91850b7830602cc00993eb2235395626287db1ca93e8618f811526dd3e76a0c93bd10c308e48df41e580262182021c063063e0f340218fb71f3a0794a04900c83cb15ac03180651f4206a407a813528161df4059801301c207940e843e3831a0f8a70ec08303c61c621f1c0d30129010e18f81151eea13247ce84eb09ee010c0318f9d00ca3e840338fd305f64edc7fe4043863e018c7ce8fb707c60f3405980130b12150c85b94050bf2401c02181e5830606349f58f9680870c7c021806307c6403407080651f4206a47ce856b01ea019c7e98e1d00b607443be875b023e11ec1d18301098a201c3ed885910de0794360889b0e39245e0c6891687c73e7418f811507c63dd427b90b780c6404c501860d11a90f8e18f806300ca04540a785f900c611747fa84c90d9a0f8c3cd886d0d82280a7cec3cd018a02cc23a8f9ca1431a4425c4f9d80c64f348064b1f8982134426a894113a90de60319007201a0f44809431f863e018c7fa831f06f2018c0a48f9c910f221c037431f863e0f4c1e68b1f284e502486b4b1f863e0f4c1e680c5016611c494c431f863e4a341bc814921a522662ce85ce906b4fc41bdd34506f62c7a18fd41b063e5044a1490d7106a15cc859483580c63e741ef90dd218a111403290a100ce42ec1e68023002642cc1e294070b96226485b82391069431603390bb054e0acc86290d106ea4d12a14d41b284f05241bc5415849e4c0aa08c379079a5054a08541b879a008c009941b078550863da82f8a8370de4258936f80ca018c0a64f0f9fea0f5c946457f8d4a1afa1bcc31f06f2507c787857f00c6150c032900d201e3e842b784c10b0a26622bfc0650eba15fc1ee910724ce13049b7457f873a1d742a1806500424b74934910907a6111411e82a725964fe42bf8585231a15cc44c8834a76f030c060871506c94dbe11e88c8a6770f548034f0fa6de43641ee90d686f30c7c78793b726760de49a253b78df2150c1e680c50166161c23a4f0f879a3c3ca04933ba8424a6c1ee92989e1f0c7c787837b268947968f292cb07c24b328f2c3d707b24b92787c543079a03140598f0f276e506c2c384751ec60f4c7ab4f0fa676150c3808587268a0f349888f0f073a0c2c9f84f0f8a8601940318fb7201e3c3c7d084c113313b8e1568ee2a1b7191410682f90b033df42de431fa1b6479418f8581283e162aa12c2ad28515066167823d27791606a0c929b253a0f742c09298a8331c4438a830c863f479486d831f00c60084a0f8825201e1d748069013079e401c9fc8fc70b161c549a294191fd1508e7838f1ca843018c7fa541f879a5022a0ec35d1ff9506e0318e1aa83308dc46a5285846e4a12a07c1a903ad4f8e73b82f4a76f008c009869d0d36) (ReplayFast.packedGroup 6 0x135c1d584a2aa5714bc29d8d12aa53193c354870aaa4f11f47964e5190b23942a92c3ad1d15548e2a88d829a1314bc29d85351a11548629785351b65547e2678d8ca80f072ca03548d841a52328d6c2272359547633c867d0bd9546e81684a8aa330824567551780321c0aa8ac54b0e15544e1028b06a833133423d9418aa231ac4393550f8b2e193c2ee550da872354aa85c609161954263ed86ab08f6152c26255078d26208aa82d02d1d79540e23d902eaa03164436e86ad05e61ec43d587950e4e125478154ff841a53f64689306a9ef083446886bea9e71afc433883127323c0c25082f8a9df1b6c37654e9841a0bcaa73c49f1e05399e19b8e66a84350843765065844e4192758c3331d61538e26784d91b05538610682f8a9af18f4a6b54df8b2e193c31954dd9c660cdca6dc171033d5366a6c86450c862de2a6ccbb30c8e3482a6bc6410c7e2ddaa6ac4d929a3046c4ed4a6fa9a2534c537853714fd534e29c853f19e1534629d85350a7a29caa67c05127d5292e626853f149529f62698a7ca99b072c4284ced89a633b2a65c34b10a120e6a108838a9930b3c14c54c5889e160a4edc9db21f5501e1a59406a98718fc31e8d24a7374e6c35d54bfa7120c12a5ec1fd05e552ee2678a8ea973113c20e54b58f661ed43e886ed0ce6129aa59c11b05e952c60658364a95b18f43a854a988fe4c92a53c34b1aa152962678a8ca92311f4a18548f861a0532a46c6dd0b2218f4a45d34d0b6d3dde36e85910c7a3dda724c6e51c91522635a85f69b431a946d054879b5a134c6bd547d824a00c2a3cc5510a2551de3558551107551b60648364a8cb152c6bb4e138d42384a734c4c91cd15176021894c9297010c4a55457941251564e6854b13494fce9f985d6a8a71a9480d544f8572099aa26c02b005a099c0658f38a85f031c064942ea88f03b403d543f86820c12a1ec6990e221c02a1dc6910bd950e62698d3a9c2318f47084b3d8c122cf2a1ac6ad06961c32a19c169033d50c636e85970d4621649fb4e7d8dc24df228cc8771cfa205428c542f84ce00bc79c5429899e136c663542789b2136c66a541f899e136c664541b89b6335aa0cd029094950460fe9409873e1752a03c7af05e943e636d90f8a7ef219c35e53d19bfe370c36d93d0a7e3219c36053efa60236929e6c6110b3a4f329f0c11b155922663088898a7a34c9c40553cd8d6a17b29e2c84926e60be292ac7ab05e545be928916f0ae649529dec64f19c14ede27c83faa76b193c6ea537f8c9e35929b7c5470a9634da9aac4d309ba32d29a2c5f510cd202e23e8970873b0e74405533788fa383c3fc84a2a62b15446c252858682508a92dc547284548fe2a8928885ff182417f437186e24f4435e4e7188f639c290ac01b0439474e33c8700a34b221c0a9516985c20a82758c6991d61454e18c937f05e53c1e78386be8c73165c327863898230d14608512587564d8a1bdc4cb0236072c1bd8ebc9ce3046c3528e70a19f4304983488d8f9a22343864e479c8e4c1a866c2150ba9432686490cf0e12433288acab5023635ba87cc75110ce3c7286ec4cb1b3d39f636e8e7ca1a30d1440b50c590ce1aea85bc07b029942162fb86189997135c26c84cb1995419e31e8d60a0bb1b7431e85911cf9411636d86a11c413d267a486c0a05711ec456501b89a638824c0c53f13013e8602780a481e7037c079430181a60c02701c6fb1c053bd606a8ef49e3303640e84ef188a23c620c9c647032538760308e1c9d2b18f474a483381f63bc228bc52d0a2d0abe1578832905700d441541f383e608c212cc1bf04b10f8e01e83e29e0718f478148eb861623aa7cec34b1021213e0e2884e9d7b14d475e4f1b81d23c6a400c71110013a9e0408ea69eaf1b8c372817f005a4f4c0648f39037a002a785c06305f904460df8110881717942054eed808e419a6cac1bf1b293b7e37291149c6738cc76f80a09dd3511420e8487072612e276fc01900360984065841c8a3319d428c4e6782e2390e292869526ad39060408083063138ce05b80b904c200bc20e4e2393ea388c36e863b11ea1d3c03f8083030209f410288d69c471b7431d864913c238cc7114bdd8db61d3a58fc20d04f929c60b8879294271bdc25986870aa52666343862c92ef17fc10386451d7d245e15d8232922b00ac00b821c919b07a411848958d2617ca449c04b2769221e48c8154814703a4051486180aa04ba412c52f1049216e41a8de90c8634aa41ac63f0c7a348a412c53d0a7629c21cec39d1049208607582e890170e7480d880b203d207608d89a282230444892429b81ca0a6a3c9c4870a491e2e0df8eae8ebb1a5c1cb874b8b4a00c23a3c36706ca1ce619993568da307c43684719a34a08f443047058e0a08141048a2c8e0b284c1068a1c8cc307041b2465f8cbe032c330440b8d0a19f4345869103ea0aec11742a98552038c99b43d98c8616d21d1c3a312ee134c4b643a389b2133c4cc40f3831a03ca1c8c52f08fa128a1bdc7fb104e15ea18fc70b262a1afa180c03d122d0ace0ee928485071e2c11542598a3e05ea116c1a901be05620f2c18d02fb034c48a40f384e6024a04ec09d07a60f64970409da5920f7c966409587b23d5a021c043063e08b48bc809d22e602549c682911d86018c17e837a812b019487380f500ce)) (q (ReplayFast.packedGroup 6 0x1664af3c0f702c134263fb8d5899df342467747ff8f3e1ffa72cc63b0d4e39623b7c6a70edd57962a7817ca823135caf241e79a5a34d431b86ad0a8e079c315870a9cb311f435f886727321fec42c82f307221634a08476f9cb20e420b0c1610ede1c7a9b4d3690d7d57961d39526abc73d2c7078d35081237faaf0c47d2639577e00c802f0785577636f86dd1b5933beaee85370a5a33baaeeccf10a62351aaedd5d11046174265bcca70a6e32daacbc6dd2b2d576674b8e2e9e9711f47a555a3ab4634643238baaabaf35a43208b8aabab1b7c36e8d4aaba71a9c18255d18d26168468f535585a60db299bceed02994bfe05d8e449a8711ec7964cd981120074ae34ccb99b2332c9aa8d42a5f314bc99b5199a5f246642b992fea83756ec194425f804207ec12f80cc99b35744a0d8cd8aba334e46ad84d5196d573e04480271a3d336666c84cd1b15350e6a184d119811a8e35086a2ab9b152c2a38d7cab9711542b355c98a8e193c20492f2ab8f0cac196808b2b755716ada937cab870224045832cab8302e479255bf80862522aded5bd257e15d48c155bd8ae215bc8bf5181a3024af42b992c0ab770bb41778030ab73068c072814eab6f0cdc9c255b58dbe1b746e155b38a8a4caa717c8711c5d56c608f93c903a1569e43b881526391fde19b87f7090e427c53881710a5211547228566ab170e4c20e547d881218da689c4f106164cfa3fbc7f71a264d166fe86411789344e3fb95a71a26372419b8da50dbe21dc40a86d702ae4e123fbc7f71987562c31f864116f51fde3fb95a719864d14a3e83b92b6235f42688cd0ab63343c29b86db0ea61f7c1dc95a50aee152c6be55a588be3342a3ec52d0db60cdc43b8637262610242a395291a6234a468286ab0e1619349e653458fee569cabf83b9073e1b6c19b86ed0f6a34ac7958979011e2b1c0d14f2b88be3392661c7f70772569c79593451a1e14dc36d87530fbe330c668845f09ba15da661c54b198614dc8224cc389ba330a76ac5970c9e3b5478453458a5a0cdc31b8409208a134c26e8ca89e571a8436d957f0e9a21a466386be8fef569c3fb93452b5e56a431d869b066e1b9438095a5025a3cac3758547128251f42e785d50d8e085c25982ed26be07ac23c8157065214541a087dd2b16223c31f86410daa2dc2ad7d5af0c7e19045be55af977e191c6965345a68a1fdcad386db1a1e37046e385370dda21dc6be87b52626152ca9495af1b794d163fb95a70a8e14b436d83370dda21dc3da9313268a18dca9484091a6234a4ad7c59d0c2252f42e953458a5a1b6c43b881526264d12ad6c6110c454d1619b8dfb1b3a1b5c36a815706820cac34a84f109651fdead387f7268a56a6ac5863f1a1d4d16375863b26891fdead387f71a1e14dc6be84d32089568609484ef09751fde2a3852d0db60cdc3768877105a1ed440a83410fed561609481a28fef14b4ac2959b0d2a56a43fb5345866e151c35095a110ce21949cc872d26264e0c1a0959b0fee055c19586950d264d12acdc4792b3556ae35284d51c41569ead38de0ab53055c19555a7ab4e36ba255c687095618b29a8d3510e1951f634885a10b3e51f425c55a79bb2568c36d8d1b081214c443b8d89102a51e2a83c5cf2a0e175aad2c4bb09721b1c75555a38c822eb2ad0c6bf0d7a1324acfc5f91d59391606381c526e925c6a1a834b26a118de29686dd10ee20543a787cd0a8e145c4b881570cea19bc31b883b049a39129f7d3ef1b91567629b852d1a1d566e56384b8ab3307bc10b547988fe51e2abec4f12af9565e36d86df1b8925663a6874f26e6060417b827d011e2562acac1150339564e27c8650ab23081417955278dbe549aa6ed4dd1ccd563e29a852d1a955636372803105da1d72ac5cd2b0c8e2ef2ac4c5390a6e29da6d0c6a11b41561e1c98420ab0b12e4259811509925602ac1c6a51c414d1625c84b3022a13249a2863b2b034df433590faa68b17542e781fd0bf24d12468c8d11e394d169a286c0aaff14dc2968d0caafb04a425d557b978219146f6557989e23a3aabbc5371c4155d67be8ebe998f134c26e8cc6aae711fc28954658a8e5192685c5370a5a342aab8c34b0da955be1068209158555b6ab685310a5a3472ab6cdb10a6e3442ab5d3011b4d55a62a39528aacf04a425c5565841a08245664db38aa2151c6c54d1fa6ae0cac16182609a27347c29685371a25347e68f85311b65558e344832aaac3117c2bb46a38d461a946cd4e4586820cb21edc8691c890dc60e5837087ab0f6c1ea92c8aaa74dcc3f382f72aa616eaaafd3210d75557624384b31d1e556e1c9955980ae0f12aabc205164d555641c8f02aaa70e7c08a84b8aaa313bc25a554f81be0aca553caa70a6e14e453a4a51aa9e314c29f8a50aa9f14dc29c8a48943714fc50d4aa79a2a14fc54f4a7b94f6347c29f8aa694f714dc29c8a7aaa9b072c4ae554b80b2015425c4e6fa73a055c73754df86964cba9e1c64f29be4f0c7844cfd9aa214c467e55498a5a52a2397c72f0d79551e9808d4291070d2c4414f058c7a3c1451e554588fe350aaa1d4df278654a2aa0c6450ea154fe51e9207a40e20daa9ec47b1afd2ae61068209157154ee3449539a7f617daa9bd5311b8a2f0436f95358c8a54ce106932caa6314bc29a8dacaa5f190c1d68f2caa5b) (q (ReplayFast.packedGroup 6 0x1b7c36e8b9e9c2f08346a4d39f215934be36f86dd1b69347e99386d699cf089c2ef481b903618ca667c205165d31fe0b8901898df102421a4c5788fe56ca5c1c47f080d2c66a6b94d8904f0b2489047f78d4a385a2a7c0c908dd135e22a944483f3205428a41e789ae39b49b141b38fee0cdc0d981f9104e079c0b882010c62153a100c68913ad079e62b87f7036607e4677882703ce2c6431895971706055c66182009707565c5c195d71a9621dc40a95ea9707565c5c18c6f0c8e4d145b48f4b074e135c40c87fd072131be43b88151e9650446734b83ab2e371466795a909ae1d4ca848d7a9633565c62b87f7036633bc0f383370c7e21dc3769313102a1ed468f8b8308124c044058b9b2b222c625c1cc6f17061aac2a5870b2a5219349e68dbc98df2e44ac88b0e98af1fdc0d981f919de209c0f3959718ae34bc67b8d0d0d5a330c2a3847d066e4c9441d88770b1a0d0440a8f4b02ae558ca83463189f20c2c3184c579986565c43b931318ae1ad44ebc30b11e1209e0d981e70fee185c308882713ae150c6378c7f0a6e330c36e8751111235244c48e4308be33aca948ce09a9335c4a948d6498ff14dc7958cc31bfa35a467286db09ae390a637ccc31a561b746998cf91a5254a429a8734904f1fdc67786170c220cdc66195970ea222246378c7f1a3e209c668947d19d5209e26b88269a3f35c4a3e8d4c904f117c37687b50ea2209c2bb8d1f074e549cac08ba09a3f4dbc6b84c7f9ad23394a088dc098df34ac62bcd331a1e55a4694498989ae132c66448f3ab222daa31bcd4109a232fa2cdc45f197d080619b959526f9068602981a083f306cc3fb833711e607e40b889d70a864bfc4a08ea90d2a14a404690dd0b3507e6acb88f303ce06cc3fb898903f217642ce86b5198633bc37687b5040218dc5c1cba505e6081459246378bb2167435a82012b2e330c3a987dd1a6610249f74201ab2e330c31b875111121f4c3dc8ba11372320c100932c8c6f330c3a987dd0ea2222419b956b0c6e055c204950719f107e64c4959703ce1fdc67781f91ae23724661847d115a37e22a7d5d11a3e208c00c802f0786174a0fcd59719861fdc67788770f1a1d4444483370a9e36f4354864f0b2e1c3431a8341049a0cb40ab81f88f1f25842e7454f8c6e151c20495291f3a315a0fcc7530fba1d44444956b03f2153c63f902b18dd153e1a594350daa193c6bc4201a86a3e749b2895d040a080432a86530a9e1e3a0fccb831a92318ca5381f8aad718dc7a5854708123e7462655078e9a1ff437687b5066e11f4a8386f70c5a1324aa3d5950949541ea5e85d091e70cdc47981711ad7275c97f8ea90d2a572c29448f38366330c6b586dd0c22079c3fb8183061e33bc37687b52a0e02044798bc52b222d02479c6dd19861d44444956b0dba1bb43da937d2a8e2dec5d088f30d5a11f4af4554785e65604102847d0a8e4cac57c55078dba330c3a987dd2a0e551c6b855078dba1d4c3ee86ed0f6a1d4444486112ad6541c7a59581ab222c8aab5d37f286a31aaaa3cd332bc23722754d3571d520caaa89d4571281541e29a8f4b174135ae0f387f7198626244eb85432a2635ac3a885370a6a33da6b5c8892a0d262666181e70fee565c67787511bfa22244c48d6aaa271b6c6fe55079bfa35ae7ce8c9c9313151c6e041e7ab461fdc6ec86dd1ad61bb43da81e71759166eae8859b131153761699352a1bb0cdc97f899d0172159a684c75111121c2a0d9c7f703660cdc0b895d11a1256bc86e94dd1add390e3a8882702e20cdc2bb8543033e390c7198526a9bb14d46fd8d311b461b74265847b0e9a22b479693731bee0e7c1d382f319d207f430985d2a6eb0d949ba53d18db61b746ff50dd9a12377a73dc455083934260d987f71986342486e853509b239ea86ed30b1986274c73d4d098366330c3fb8d091a3614ec9858e7a9d970e9c9b14e7b82e20cdcaca95809ad735646adc53b1a35275e0b894dd0a4d274e29b8cf89313262473d85289067055c0ce459babb6541c17682ef12c1079e0f382f2841716342e841e7840a2caa0d9c59b1b8e56d4ad787f719de1d4c3e7883308fa079c6ad81b304161024995856f086a127cae2420bab5e1d349b98b7d2b222bea0d9c7f719de56d441981e71ab611f4ad7874d26e61d4c3ee8183061e34744eb89d3175e4cac179820b04024df46c584bf0365356e86e8dda83cf20cc3fb8cef2b6a56bc3a9887726261f7419b8d5b1bbe578c0f38409101655aa6add5272b6a1d4c3ef8ddb1bfe34b49e885471d9520ce3fb8cef2b6a56bc3a987dd1ab635ac67d84092a8d166e2cd87f719de56a4419951309b257bcaf9c6dd1df957bead48b9f1c5e1ed4af782f2abe31bdc2eb55ef840a2c82a89c7f71a9920ceaee87f71a8e38e46ba459baa26166c26c86df0fee33bc4198efc9cb316742e948338dbe39622cdcdd92b461b7c3fb8cef1a3638e43538b930dbe38e43a987dd08fa4c74040874d26e621dc9c48183061e20cc99282f326fa0c242cd820b00c206ca71cc6a51c7157b62678cfeabd31b7c3a6937305e601043a987dd264a166c0d95513abd234243fb95d70dbe33bca8984092bda2e3c3a6937305e6081458655138dbe2e243a693732a260bcaaf6c3370c6d57ae36b8d3eabd31fdc67c41b38dbe4cac3fa931d0366) (ReplayFast.packedGroup 6 0x4546d090fa82c30bfc5d49519177e4f4462b94a71b85046617f9507023213649908d6d17121b6ca99853719ed0466a8382ff1b42060c18781b118ae565c5808b9f178223bc4768b8908fa151c68f86bf0b26165443388650ff61cb49898391094a3d2c9ce83af02320582580d5972a6906c629a94f7171105860d88160957f13243f384b492b304b41d9803085ff2e8c31e84070d2a40645808b8f12b22dc42c8863d0dba2e4435082ff1a3e11fc55f4b91973611fc68f495997222e942698958971f1b743538e129603101c34a90191746164431e86dd1a6e2e045c786a105fe2afc5808abc971f327c5c74d378c7a1b7410694a90d4e34dca7b4b7189a62dc45cd4ba39752164431e86dd080e39445cc86b32a4255245d14e519752541c2c8863d0dba101c34a820d2aa61d34ab68c57aa42101a24dc5311a31101e203849b1bb12e0e36e85312b4d1f9e08a937c8b6f4e7c2db449b8b221b7424d9529080e315a3a5c5a30e95126e203849b17560834a838ddd11a21824594449b8936164431e9507080e1a9c5c145a98d4e16a224dce510b2218f4a8384070fce1a8417f8b030c7a1b74710852f09351f9e7289507080e1f9a728d01908f2541c2c886dd1a3d351e3f3863d0b2239423f3c63d0dba35745d893b50e9a4dcc3f394e08937351c5ce820d093539463508b8385fe2c0c2678b1090bf05c4195473b8aa2367a263d493098d101e39d84071ca2134c42f852d0dbe54d45ca473b880e394442f852d0e762e0c5b8c63d09a60cdca3e8b70970718f436f95328e7718f42038e5109a6132442f852d0dbe1cec5c186df066e04a49c284b516e2055c23c95a6970718f4264820d0e9a4dcc3f382f91e0604545c14e519ca2217c20381b30a5a1b7ca6b8b951632560a728c85f080e18f429686df1df9367e43388650e5a4c4c737851495831a84783485f880e06cc42f95291632367c350895909a6521c2c882ff161d256635089590d421b6c2c882ff1582384e2c88e6892b353dc5cf485f880e1cec42f8d370db62564ac78e51173d2c0623d8d1e92b318f4350859105fe34dc4ac85351601256631e904490bf101c39d86a10db60cdc0b8901906564d5c23c895909a613645c08d3f041a164442f4959a0320d0423c895920362e5436a8e131115406e36d901a92b3093480c84790db6256429a8d692037164468f4d3789a6136469b4b8189a613645c049598c8a05c436d833712b139a6106864510be11e410686a705e61ec43da879510e216ec73486be9b3f1cec20395292b52367c3748ba10d4e0834094901b0b22217c23c84b9073e4e7c781501b8d4e521ca7b4d9f8d4e367c721901b1721367ea6b94870dba54ca5c1c39f0975101ea9b8ba9080e055cab444078a5a1b7c27e9519080e2e0cab14407aa3219d42c884071b3d558e29686df2ac555a65d495370a5a1b7ca8c833726ae0934ab585912ad22e0e1068b83173155aea8c8959177d55a629686df1752558ea8c932caa8f4dcca745537aa0e2ea46e39529890e4062856c63d21591fde26987f6a91b18245a04c9fa9b22e9239dd5070e76565c64f948d2a6e18f4376874f0f6a1e549f894e11749542e1b282cb058e17c2a46cc9f171e35b4a85948c8e77541c0d98d710a6a1364a948bc12af61ceaa94d5071ae2136429a833702e24d5c12686dd0c7a1d3482e87fd080a14a423c9546aa0f2ea40d995071bdd5406a80932caa0f2ea46ef8ba91786541c5d495190a6a4f44a9955218d2a4062a8cc6450c7a2efaa83cba91add53ce0d98dcea9cf2ea46f754e18c8a0834a7094e72bb14fc626c85352bb21d44a9385b327e1536623e8d1ea9af191439dc20d2bb116a6393873b0b52219417985b30d7539463228efc9a3f1a9c728441188961042203d5b5080e164468f8dc2a95314b4996449ba9e6126c24e9554a643191431e8b88a15b1aec99090aca6c71ab43598d8ca05340a42534e4583f21eaa714c3ad075632ba3ffc3a726c61ffc21f4c579c8a2eb221ace2908692ea662b81b31b9e315c5d48dd8a76b54846ae4efb8d5611fc2a88efb2705437620494789753315c5d490dd17594dd62a88f9ca1bb164436e8e459b5e3624106847f0d66217a63ccaf50a622c6a5d4c699036631e40b8833720321a54ae7832b26ae0b0c5d493749ad74ed46f04ba982e20cdc80c869526ae1b44126832b0682573c348868718ae18f40648e4521ba067c293808f080a3844426879d163e2ec49e18ba89aa30834a8c4c9f8a6a14b46a84c858a8a369262bcc5703661a6463cc7130c963d82475c8eb0d0e4dba62bcd6b036631e46858b192b2e32546428c5728ca52a262bcd271bda315c6c94c859b7235dca3286ab069620ea63cc1b31ad632142968b192b2e31e464f94d70a8e52a2a6bc52d2b2e21dc40a94d7178246745cd54d78a5a565ca994c9f963231e42968c9f0a8e565c58c94a98ea222247ce4c9f8a5a565c37687b529d22dfa63cd597066e31e464f94a728fa2d62a53c52d2a65327e2968c59189e164435594a8990b35ac64194a71b9131e662f8c79190a315c64f54a7ab9a2e8410693eea8230e7c2dd4959841a25629f7cf9d27034e04179536f825213c425a488d911a4c9e2c88634a1bb050c2fb502b8c9e2eea6b5c171066e35aa80cc171066e398c29492ff2b9539b629a8d609c87)))) (q (q (ReplayFast.packedGroup 6 0x19c032922522262b54a84888e95ab1a7c17d9382856f0adc29a85770af2111c07081ab15aa18943af8737039e060c08d812f1f3e572c86a49c182ae204a1bcc69f00ce1c2c32685f10d6d02764a096010d8613e44e695fb2622501404e8378932727344e0854b0a8e264ab01c0432bf55806060806306164692878d0f111b957fe4e6806700ca010c50189410d6a57ec27689a50a9657f44f888dd044e43baafec0670a9613044f888dd044e4862afdc9390a962532afcc0c50166018c2398400abef283c2a589a8abeb190c1d7534da69a0f62001c003026957cea1a810726c957be0339204abd70d0c18255e990ce578e3fd9360a143192485085d4abb70ee475249d58746262c26589d481e700f40794ba58c7a2e92993c63d264d344e3898d12aba31c542c454d38a7a534a51ec63d14793ad63888eb4aa8b1924aa24c158db630529e5c6e5279522b636e88aca46f069c91b43cb8e2a0f2aae7c1a929cd572e1e9803b00e13ae62bb8eb92705571617082df019956de298874c9d9714ec76555b580ae0f0aad9c25b065956a627584b4ab4f13ac2c35595839614e42bc54278c1a2cea65ed427197a13746ab558f9bf618fc69855838a8e20428b4c09922d15606044808d0a5155ee8f2900e83cf14d40f341138d0e1a240894cd9866e02ec05e836519b155b607280a0a52b167c1db85ce98c74a54628853b18c5549e2979526aad70cec0d14cb7996e14d429d8cacaad318fcab1c53728a5554e243848b0f7d0d8e1b181bd033d5526210800aaa8b168410985d088b7157c22d54a9a9523292a9ec68b0b9d54de0649533a88a002aa98c03102da571aa95c54b108154a609484eb0b0e066c08884b4a9ef093c13c53c98a86161a667cccf099e136c62052958a5e14c4626529380f6053a1c6d3c9023d087e220821f071948ce0948954986b09ac1b64c158dc21b7461a4bf3876e122425c4bf197e230542988bf297e314b429b8bf0a45b191c3208c58a36f02240459356a35f1be40d148a3a45a228c8d74709a5024a4c3849294a0ef0234a7b506d838a0caa82ad055246641dc13791c2a0ab4154135827320d9415682a826d236d54861a28314a93b2f8c2934da182de3682a06c701293a067a2a7c0b50a9d016602c85ce843f087ca06826d084d54660de87beaa0f093c8a94e098056382293dc23d24f5518e785819f034602249e5810328c6015c00594f7872600c25f0cbe117ca136c6004be189b22f82a79c4210b3e0e4c2ea54e781ea04d2a70c2c304cd4f2e017802b0dc61efc9e580c929b353e40054db189d612ea6bfcdb31afe152c6d847af8f5e0bcaa6bc5670a4539fe3568e7ea9530d0c61d54a7868a0dba954d287254e1c24954534f891e05bc9a794999cf614a29a7c5230a4a10740b7934e9a9f0584a9e8d4e908b0bcc4228e7ea92705b40ce548788be10faa3ec6870be54e061a59380a873191c13f534195ba0d0c5744f4b9e963f0c9a091a0a85308141254be189ba2f825b3c3df1fe92d865b384d916c14ed63518e20a5ff014c4294f4ba5fe3d2a9c2d25f200a08f49094ad186960d44568431f8d420c7a990c53726414e061a88bdaa643117c2bd4317868a4e0ca4c831693b3157c4ec8566a5ff090c11b8fce93b305ac0ce49c193b227042a289aca2f73fe492b823d24110486090819aa0374c14018812509694066943925306d645ea7a5d1f526823f92783c2f1072d2f2e1a88bca9cdf33ac22f8d32820f1eec4454105820a041c34b4e6989f218b26bbcd7723ea09047f24e51a70250d2717c22726c9384e1a18c389bb714c4a3b4dc38132067a6d0c48f0a4935de11f82491f9d35b626791b09a8f07141b2493586b224d267ed52b19f9008e009802300c60f241ff4d379ad2133c6ce4d118c122b2a685d429197a135469f4ccf987e1354630495992b215a2658c47d0a5e07e264fced7029d16062c082f2855306d415449b18b2226c262bc20d11a12f060b88528977f1a1c2594ba9816e02d41b24ba58b2218ca5d1c6070c122bba5cdc52f0a7634325c8c5431f392e3e15e836496e31b6c36e8d6c960335342988cf8957f0d2c1b649c98c122b9a17fc3ad05fd271e05b80a092b30cdc0b492fe83f307e443b48ef8d6a1c4427988ed8c2a18b2203c4070a5e14c467d44079a9e14ec68842ff875632c20d9c7b30fa24d820b0c47d2a89046608c94f302322ea40d981611bd60bfc2698d8e85ff06cc5d4811902c237ac5d98ccf29f905860b081190366101ca948d0a82c306cc2038b192a52058436e81192be6134c6bb82ff075d101e08c81b31cda06cc08c8161080e1b7458c8efc8b2b189c68f459386963bea203d4e328710ebe55f8efc85ff56dc680847902ae2e0a0b0c1b329ce04665d484070d2a0bb4177811902c2376c5d5820d05e61ed443882ff0d4e27244e394fd0d7a132430384b50966256466a42ff8232101c0b08bab0c8a355c6ee86db2a665484a984161880e1a540b081b105fe164436e811918ae53fc5ce8d1f08fe2e4a17fcba90232377a0b0c1612a0e046462b8d4682c3541c08c8c570b221b74a7f8b8529b22e7208cc4070d2a04640b081b1899238fa0b0c11905fe101c0b081b1075e14b4a7f8b9e875f101c17f811902c206c40d98b191c5e1ed4179820d1c863bf20d8c69502e2398c29484551dd2) (q (ReplayFast.packedGroup 6 0xbc013802100320cdca0d502783d2381216bc06f04860b5a7ecc6e30e013e7e352854526d5131e35584c727053d5607a81a92b613cce023956c9e3f01444294f07a9b20e4c005476f89b21dba748c05709650c4e1a883129cab11fc8524e3988b251aa3d1c7a305b1326e37e819c97ab326c1a88bd49c631ac411395ea9c3b38748e89257046e482270ece1d048a08ec8fa4e1da37608fc8d0495da69225726f5c53d0ea1367e38884e90c59304663b8c111b4934b681290b3030e42a2615d0b5204e061c8554ad598562b520c5c18d0316447256acad5167d30ae6158b310bf62cda615c6030c1237925a3c04b2b312b566f785ff1bed2b063058dee914b22940664a0f847a418a037c03900dd07560ea875f0f4927e62c580ef0b0e114423849f180520f1209ac0fb0269279e3048a2093b307bc702450fa022143c805417b89fa05ea16bd4eb05ad221e0a981c3110d2756227847080df090c03749bd968e054a4a8c951134126b605a80c908e1268638a84eb0b0e053c25a899f8386429a4c9c44f2b15263e38a82ac92e7005c4b942ad89d6162a141c2ad050525ce01683c492d300bc0168f0692a31c54275894da74a162a4a5c04b043a085c4a4c6490b9d251e388858a8ecb03843b24941ab7a460249ec59d0c221742160c1f105824fea49cc2bf275a4cd2205c40b1e3e175241fc3ed107d0c2602f806106110a0e70e82829267502c38e848129cd24be1648232924b156ca62852292430ccc292852908aa0e4c49a95c69213510433685b6920b046c29e89da91bb151474847318e6215fa464c4c929f922fe08a84b491771a442928529073639ea44dcf332705225e29f90f8908b1be409489d890531c44279862c903b133caf48e52900b0194ae3810900611f6e35688448c57176c94f4577967613ee31f8af8898b1ab47aa881088cb530c6f586431a590de60fa8230869f022c16080cc863f113c9f5801b0839031610485bc80b70ee432488b88087016c18f89a5099227342bf886526260314060856700ca010c2a586d5069e0bec885434f80ce486a021c05b063e26941a784c900861ae44a6814909de0c344e6857f10ce1fec4c78ebd023622fc29a86a511ba0cec1bc8921268e264cb0343798afe219c3fd9361073e11ec9cc86e105e6347c71c81fd041216344f3434f899227342bf88670ff6010c06280c10ace0d3cae5894c869f152c94e431f863e544c4d4434d8d563d5436a431f80b603140608567139a0d3c18f8941029204541a68a0f13460de417d95ee863f016c4e6831f2bed0d3e02d80c50182159c4e68043069e250427c95fa869f030c0608a0f2bee252c277898b231e0d3c497834b06ca4ad21a7c3790086019c031836902660d3c17d8fd9262242f21a7c81d134604741a7437980ca442a1a7c13321aa40421a6c93913150c7e27c960280b73dd402d8a08813b05c434a832a80b7045406280c10ace273402d89a50a9625044ea96090a962b044d1898a80b7016c1a68993128202744d4831f022a4e744a38888863f1a8408a80c100ce007c1a08351063e2424199812902f6232417a832b0f561ed4349931310e24fb435e864d0c06268204ec34d1326250406280c10ace02744de847f139a1aac4a086db022a0bd43d59313102a1c9c38593010c5627e204ec09d13990d3606280c10ace51544d28941090e3a944e6809d1176273429c89410db604544a583b912d22794321937c813b134c971405b939a02744a0805b0992019403181530d8a010cafc95fa813b027402d84c900ca018c1868152839b05c419b8e3080b7241404e8379100a225c4a0889b139a1a7c02d8a0f0db62494499898b09f614d423d83cd098a201c3ed87e90ff61d44447882926c24e0c38585790aee10bc1a6834f088e0734232493989de252a499c09d06f2225c4a08905129613bc492c0c50182159c4a08a0f139a2014343806700ca3e7c912911313162b5444787df2b2a22ee71f88ba920b0de444b89411351225e04e8379100a273406180c1112e26a41b289ad0696010cafd84f92565225e44b83792bee273244bc9cd0d6a010cafd84f90a9627c403380652bfa43c2402c9cd125e2504499854b12490e8e29b875086f31a7c35c809d00ca018c87d8115291d0c7e1a58924856f0cdc195409d92920e8c06280c10ace515c4e6809d0d720da434f806300b6007c0098805127213ec35f886510de4c4c3ef960715820c7c1bc835107da241444b82b712d9241634f86892c0a25cc482852d08fe0ccc6cf493980c6407403392252c124a9c56092c106ea49ec46e4805818a03042b38939100a13bc97148058d3e010c35f893d10ca11fc4024939935a2544277804312712546b048ac0929302744e684d313490e8e4e6809d0d0e252426484d309ba0e8c7528e8f135a24e41dc81290db625444cf93d52be9252604e869f1caa2524a2e84ef18563a3a4a4ce55018a03042b39457013a010c560960909de2522b04c06700ca489417d91129cab515c04e8985134a1a7c72a560588f65812b03c9ad131e395623d8e54ac0b2194402c80509891b5e0ad86d6aaa304a4aa8560181fa03d425255ff958e12da4f3c63b0baa279aae5c4ef139a0194031898f280a3af2a84c4ef1d1d501608a814ca623046c08e90d581b2073ca2d8070813b57fc04e8a029f3f) (ReplayFast.packedGroup 6 0x2ac05e80bb0402230c287889d003a0d9446f834b1e4d143e459801d822a230c00e80bb017e02c405e88a50bf20bd43d593132712237ca1a93650c9a176c2f888ce84030924120801d017602fc05880bd114a02ac7b791f8815702ac05d80bd0bf2022c0448f9304021d1a157c2410492091c8cf42718bf214441388f2f04e20abc04580890bf2143c0558ee3065e0dd4334868911e227ba287cf6f04e10abe05e80b1002a01ec17485f90c62281a138c2af0bf209c428788170e7120a688d8d2c902f205c41480bd017602c400a807b06ca009c00a8217017a08bc05f863110f227ec47d8a1113de236c102864f235920a6043808b0c92225240bc0bd017602ac1ae47398a1e09c405e80bb011602242fc83650e8e19a434489d713dd143e13880bd004e17e49fd80bd0176022c04488290e8d0c4639c83111f1e09ac7ca431184da09bc7e04271855e09c428782af13f61b7404580890bf20c4448f8331065a3b8c34a86930dfe0cdc47d95810ba222f432089bf03fa14cc996450f855e09c428789ed0cd302f405f8669004e08bc9ea450f817e02f433293cc8623022c0448fdf06223eb2138c8af04e217e448e88b111ee205c1a28f81017e02f405d801d0162021c00a808900f6229427c8f4d267e143c0a2819b1196229c45485512569205e058808701160d0c49588ff0c920a5c14e81fd0a160cf473488c1102e26ec0ad89c492570d0c4ff808b049e48bc16988de91ef02fc05e808701161bdc37c829d0cca4f345068345011623dc4f6901513ed24762fc891d1163022c044832d1dc61bfc37c88b084e309c449548b181620054013807b09f2085c74c48af84e222bc4984271810e022c7c982710c920ce414e48af91b61a6c2fc83691162247c1a188ae9163007405d80bf016202f44528edf011602241988ee3061a1a543448b471c3922be1b4830d25051446058801d017602fc05e88a50cca17c2157c511055d225619a829c8a23144450348298d122252288c0bf017a02ec00e80b1010e00540458027011217e403d88a509f218c41b282e91e9a143c41486890d6a14441988145033608744da8f79116222bc2ff889c905317e428780b1002a01ec4148fdd12cd3d3605f80bb011a02244dd88291e9926ee04680890d0e14a2288c08d0d0e022428886b50bf21b3c4b3c65f13da259c0468a0d13a227dcae489baa02b193c91c498da7da2632805c35110753f7605f80bd26b53efe05f80bb0acd3e4e045808913c53b8e0458089066a0cb24f1c333065926d6043808b052e23de47b89f7049e247239ccf931f7e09cc7ee42af93c60abc503450f817e02ec2b4431186223ff2157c0891f5a022c7ef808d201602fc05e80bb0bf21ad415786290e2219942b390150a1e149c4da437385d20a5a157c6b50bb202f40458027011217e49fd85f30d260abc39c8372855f02f401393fb1fa6005499a808b1fbe08ec157942d28490abe0458fdf03c602247d680871f2e02f405d826f1dc60abc187941c93c74d1c4f185ff11b14fb684f89be936b18bc4da53d5a02a176c7e95347919e02f400a8027045e3f4c11d9335843a3f1a92bc59d2239433636e863f0a7e1d4285ad4b10acd3dfeaaf8a3c9ebb1bac7adc60921693cd629c853515013b9e19a8ecd04ba506a766c03102ee571a60cc6e50dc6306224dd57f093636b2761c649077e4332760c29f1d27039c9f54e83864e1a5a08bc11705e939d629c87509c9b1a0437e86fb0116021c8db829d04e1242632189089a7353c42f74c9b84b60ca2281c6a728811386264811509c2053c2818ed719351dfeab79557174d140e9a385028ecf01c4a2d81d88a071a746a044e1a66a132437a84e1093e140c3b38f471eba04fc9d28e930b163dfcae781a90aea502c3be87650306495a3b3d33509c2127c281875907e20fdc79a8f5b027e3a0cae781a92816046c3be87648eb31a6c34c86208a07132437a86990d3a3b3476083f1274a162c66544e189c21a6c34e8aff041234ea270ce4d266a3b0c2818eef1db204fc73a80f52b9e1d843b387590efe13847768e35007a063408f44e1879a0fdc27085751dcd140e99a8f6d0a0634e27b1c69b009608740f582190dfa1bec776850d053934e634e8d390aea3d8a726d33509921bd42b5858b1c9a4f5476685031d654f5607693ed0a163bb403d8ed91c6a00cc09f80d3031a3d5473a4e4d89921bd42c5856b266a1a6c34c804127aa4fb477686211e8e393409f80d3031a3d5474953eda66a0f341fb84e11e8e203409f94012b9e3a4a9eac69b0d323b341fb8620a78f03a44ea51138c8a444a9ced3c70b6908ae0ee82a704554dae0da94e6a69307142c3534782362a4a99acb150d32368c34d93118c12364293dc0e901ca100292bc69d151a046c69c521b89823da28ffc24f063147d635686db06a24e82468c20911a1339e3588ce69b7736eca1447878d62089cac885df0f0e1eaa8c7c34326060db412694c8a30314f49be51758d3a0cf4380511d858217da28dc3990a363ce2889c20d12113a2e74590c4a21742f42fb50f18812108496750d584ba0cba43ec01910f942f61639120a16b0824484506d8c9217427a8c3510d4e180c9bd8f511e393f6e0df906c9f9742cc7ed8fcaa16742cc11e8239238d42ce8d5824323fd42ae06e80d922e942a637f819ea0c7))) (q (ReplayFast.packedGroup 6 0x4662904c53f0a76297a315d2ab0c564822aabc0ef08e954fe37b858aa297452c7005531810601fc834478b82221e2c25a552d898243f2a7cc1bf08aa4c5c01694f8aa4b1a2434985eeaa2f19143218b7aaa2b08249ed85ff2ae946e627791b8a0df41bc1b74a41868629047184f59a9923d64718538f86864e3ca645513829e01ec07580ed24e540f635393e28317062c8248185207927c600a89f0aa03184c7f754fb9ad218fc67c54f7861a0542a78c2f517231eac2c39313172153ae14d8296a9cf30c4a68c63f17f11e3eaa2878e9c8b056c72282f4a99b1ae418647b78f6e296e1a1835114b540b681690a2a99714dc29f8aa4a9930d0c18a54c584123522a61c297046a232aa58cc050236290aa54cdfd0c7a37c212ac2a504a9529e0c294a693af2aac6b094d11bdd27164e289d697071a24340868f0d2a2e0aa39c10b16b92c960bf852896370d444084b0f96362c942a58b0e9b9735fc6e55467824604ac01851d18c864742a31c5352a5951763559514a8af1904a7b4e558a623952859c60911a10abe15790b2863f03a418f534f80564d3a8b4c33b22d14b2637292c89c7b14f471e4e198a72386299ac4ef2669515638a95a69d3b1c4c74e53e58e2a161a10fd3e5043d42ae04394fa9d43036c8554cd9889e3a821a7c067069d00a60148cd8a78306ec9e0544181d2381aa1dc6db299550b636d950084bf0bb412f45198dbe1462a14c3372a61223631e888ca7e31b7c9f853938c7a54fa1bdc53d06f50f2e27583caa69f005c9a752c98de6518a70bc6411c2d352631e8d48963f191458f4cd9802a33623a2c53d29a906be02a9392826b06bc09a40d581aa1d1276fcedf25920f5c1e7900ca5934b241ee90069dbf3b7c96553cfa79e4a62a12c4e90e22160aa0ec12d024a1d2a9f6c2c704653a2e29b83ad09b23a2a9eac4ef1d013ae62a58eb8933313c44cc936ea7171eec18253818a964d1a9bdc87728960c529bcc6b126f54d6e2a5900a801f1ad49e69339001e3fba9aac61512750d361a8834ca697121caa853478396206a99ac12b077612da991c4e909693b962748919a14e246425a490f8e2a0cec4878ee4a63f0ecc259523989d638fa917c4e72bb5486e08a8832a3a314eca9251b99d4a264c7254e9d8d6a3a72723c343062a061472351ad8ed6196a8c0c227241545ee29d881c9dbf3b7c96e51598c2a564a8aac58b274a053a8a5cdf70c9e37ea8a4c45308e909fe048853f263e09fa88dc08328cd41e629f934a850720e475f41e383c60a0a837d38b0609416e3539330a02b0824996500f8d0e50ea2bfc4d30afd3fe60d1819b066e554a7efce29197e0ea467c4fdd8a7620ea7e7c5372ac10d9e2b4817106cd3f360d481d08cef163c35786768bd317a4497417f82f205fc0df85229f97023c13688a29f871c547b04f1781923c5a7dec19f009e06727d9c74d0ce216d27d7c6430c7e37b27cdc04f10a93e5602793ea9f2356946874f819afe378a7bcc5fd0c0a2cc27b3c2090b720be2715c4d91c553d367a68f671f6608e48ac4f67848608dc7d84f4da2963ebc11e91489e8f19c49914f39867a06722dccf7d0b7131b6636907920ae09ac8374dab9a1e190c6db4d799af2152c6d54f279b5e57346e44ee58e2a0cec1c04edf87a6403a755ce391ee110d6298863f081210d472a473f80ce1cfa13bc277034b06941794e878c92175239dc47f0e7539e69a595909ccb0c1c26088109aef093c1894d6d899e11ec1d6853b094534b619b86e50d3a1c02658c6df1961331619d838298db31b491a826f238d31b6139826d237130be0de819a969b0c34366814e8ed302dc9fd473f83d22d3215cc2c129420a7a039c23903ba00e403982110ed21cfa140c2b905012d160758b4497a703bc5e94c0989fa3ce25eac4fd0ad10986133913304c12f4e15f947297a303640384b8383ee099a037c0db00dd0a0614082e696bb070409b4b4d872e3b9206ec337034501ce06e8072968f038c2334b45aa2e01ea28dc4550a35179e9858b3e83ab39e418a40ff81fe0dac0d581d48bc7179c2f14a11867a02640d14a0fa6aa3b4cac84a0d896a38fc75749ff8aea15bc8aa49fba29615d48e049ef8c8a190c5bf49ed97aa0d0c61749d7992e0d0c61449c586960d445e949bf86962f524ddc9bb168a0d445ae49bb86960d0c5a649b5a70252a247fc35117a11e1619a88fe85bb0b743c2498d80ae04ba4b3ce871ece399490d84e092bb133c662492b8d320c347a3423b8476474490482391ff108ee495824104763f0a495d1a1048e3f3a48ec4f70c5923fe19781bd065123de47b88ff1f2a08fc7c848ff8482092482d48f7a0f2283c7cd48cf9aee45ea2b2c56520420332087c10f02f1232e7e588cf055e232c7e588cf055e3f0246fcc09068631b246dcab915c5233e7e58245048e08ec7e648cb847e3ef2461c0eb1183013403d48bd87a24b72459c019005e0f1a458c11b26f922be29e853f19e9144631f8b82803b17e4288801d11b2180c4f646a58d4a35b2454c47b099e1292453c08d0116022419886950a51229608d9180913b4c1c9bc9302912b0ee4755903290f3139c740481b92ba3e7240bc4090c7e206c2894739810e022c37b86f9053d19a619991b68a1f14ec298898c84e31a2434985ec8403024421f40ab8a72533200ec271140e) (q (ReplayFast.packedGroup 6 0x2792454c7fb1eea04544c289630a7622a44d2456189ee2822174cd9f09d21a1c25a41d7a40208e47f840c38142066a060c64922e902ce1a18c35260501960ce8f1b0335008601095be80471b7cadb40218042261401180c100ca018a011d31b0045019e0eb910080c7018c2b040238046008406180b305d222d40338063119623142b0c4ef0ac122d601180c100cb185c1864023818602cc033806305d2273406094cd0042008c03284ef13be249c1cf8ea5116a23544b189b70a7e190c36f9014924f008c0108065124e277a032c06500c6007c0098ec71315249e060806500c613bc0a78115061a3b4446a89e911cb163c7b34023924e00840338023271a26a4768896d11ca23144be8205233d25b627c806500c62e8a011c96d124e008406180b300ce3c8c4c580231da20ba4462897b12fa4eaa791c06500c613bc5d1492781820c34010898502524f54768892713bd3b4630a935c924f0b3c01080c100ce018c18684f9124e27362fc904c924f019c4c288d513d2258cad08e3f0412089c358858f0c860e7c23c8ed12739008e785903b008500864e682cf0182249c033806500c6004c01080231352185430b8b4d043a045446a89e905ea3d3435882270f560daca5f4023939a0b3c79184931e16019c0318013004240644d48043004640ec10b904d9196235281dc33d0c9250f280cc0c109f20c32805c6411159273646a89a50182030c059806705d20c3427c89cd11de27a411391f8939b273426592689e4725b47914ec789f23b1a791cf2309260194031801f00263b1a791c4f914053b1e097814e9d17190c7454731899e1cc429e8f2293530c34060496da99a03022bfc6430b1e4d32060c9a901823b1c80589cd12da15fc433939900ca018c563814ca01756fc032806309de054a763d5bf09ea28224d4c06500c650144d440c18182280a4d4c0c12b7e26a4504c06500c6054a4d4c4c91352276c29a84f5139926a64d484f52a0a2732060c0c12b7d200635a85528183030c4008615124e03041b28067141227a446a834b1d8d2006adf880100853c8e26793609d5b090c7eb4e6183ae43fa5d1c129029d068602b81a0904f121c295468f8d261a2434786950be6209c1384b8385862e0a5c9d4b505e92e1630b83b909da18b437b8eac9703185caf8861716c718b434285d296bf1a1c2768e60968f2e045c984cf17092b06024807a93072d8c5af85511ca91fce3f9894b9746336c449c60d16611fce6748ac1167d1fc68cd857525f51fbe135904c8fb314ec65440e183d2012c0708768836b06a40da917e8f4b01fc042903a8ebf133c6b8465d978a0b4c651460f899e365a233c3350651111e1698bc2839f073c543444389ce12ea1f7caa52b9a2ada1a9c4c124d5075e95a84c12565038646681d701c10b6ea3384b683af233402581d68553123c246803081c303840f4804b043a16744a541d783d24fa2070c0e11199073e412853f19f1044e26784d916210426558863f14f103860f4957502120fbc0f483f100c64c3c9fd82c90546032c06393af29420b042ec9243003a17144b0958b0bda044c0e7958b05b60fc42e285ed0d3e4f341dc83b50b4e4e941f785d9073e0f3407081d706a6532c2b585850a8615a42948177055249bc5a387f10fb2183c2678a8719f253ec6b88c050a7e47d2154c56b05360aa45a387f10fe61f643b5860f0cba133c5438cf929f6301429f900a855315ac15490e486a74d3c2b485852995075ea658da51b3a34146a08da30c7e14eca1d875f03931c542c540e1ab160b6c9e683b90b9a0ed42d393a507de17641e685752996360444985430ad2040c9a7829b22aa1be438a87a5053a075c07084670fe21fbc3ec860f099e261c54389830392189216dc44708864b6a154c05f22fa45cca9882a883af31dc6d28b1529ba2e5a0e7d18d25ce442422380e100be06a493492d724823c8c31791ac82270424089814505b5044e1f881cf022504261f883ef274a07a40258063275e04fc08481d729424fec466930f015e031c06583530772562c3d290192996224e6c085290ad11e961cf83b919421d7e63b8c5b18d645ec65141d78ca223320e7c1e9009608741dc85cd039e224c08483ef274a075a16dd3a52531075e8c993af2942233400794f706720e0c38a94ca839f224c9d281e900c60b04a5093fb275e2334987956f018e032c151926725620dac0d580df04d20b6c3d2875f039e075c0c1856b27a6562ca6b49c9992a27246504109a48600740f4804b00c60424abf5243a486443409f929ea48746441f7959303d20b04a5093fb275e0a8c164926d25ca03840d4805f0aea490c95b92ed01060dac22393d7281d564e9d292e0aaff258410e557580960872ab7c1e90096018c771833528360874016859f0c921e3c3b4555796aa032caab4eab9d56002a248c4af092155b6430898d0ba95586028821c943714dc50d5523a966358261dc6db0dc230eaa65d30b1bbe368c2658d6ea5a3373c6c8854b1be146d605c80b50acd3b3e29e811b2841296e6b58dd88647532c53c85391a35043e0de8323021d291605b80cb1d9d1ede3db8a5b1489414e8da905304da47026e8d5231ba14aae1998328a47b4b5491e862f25a143a60d681b721d146569559561232943ce02f806121e555862b791988ed31da403d52ab8ae2) (ReplayFast.packedGroup 6 0x4648ff898a91634d744a585f909b622c40fe896319ca2dac9948a689163136c4b18fef0c7615044588a68a6bb23e44a585f91cb23fbc31d926f26ba17e47f7863b1cb20e7ca93926f0d4e19bc35f853b10ce34cc6878b7b1a561f0c87d8d77022a4e445fc535d873e19bc9a6c53d0a7629e2339c7ab27124d92251c67309454ca63208ecea22f190488b4d3b89aa136c69d531b849e22728d8c6a70dba348c41a91b0a6330edc61a530f8dc21b745a451d1867a443a738d1d10c06365c6b28e711559209658486031ac9073e41281ce80a3014402a81a2a60b4b5c3018576a5f7339431f8caea5af37cc31f8d28a56b1b74a138962a213442466b51f583fa47d239ac5370e6a5172951c01d0bf2174c348859f0b423b4425c528f98b6191c5ad52858e2a4dc26adc6491d6d274e6ad89d31ab1356e29a8d5aa4df1b6c36e8dfca4d7279484d52558722128c921c53b1a1d4906920860d19ca2fac1278b6aa483504c5655201a40248de58484cf1629285e578853f142d482629d8a14a40f136c584520195f22d04584853b208947d62e986910965474660090c4a35b180c6ea84d91ac9465e27784b2a293180c6fc8d65103a365a68bc02d00364e9c3248d16a18b2c2459594d514412f3e05b8bce8c031804577860319c118063068601166d044e08990c4a28f37f431f8d32a213183459550ff9dba452284dced12b5141f600b83bf235a17e494a869b003a173c348868b0d0a41f26c2d0ff0015355626c95ec9a7b426c8a38187232d345e00e85f912c2393c2e74cf587725682600cc0119ea14d429b860315e1300660091090a76180c68b4b11877213bcacf4aff96222bfc2698c00962313642678d850c062c42600cd550c062c0a57fcd3d0c062bfa5ffcbff09a630026aec0e1267135166ae84d31a8929fea528a7e95db072c9904aeb95d6134c576429da99e0a728d6c01d0bf2175c2e8919f877e393a8cdc34528ed33d629a853719e903c605280f0898f11ec2a584c713460454098814c8747190c1d14cf38a7e33ca59cc017014117ee2fd8b38994f1b846535193867656126e8cdd11b51379e3c9845522a9354e29d8d5296732cd43018de68bf717ec3048b38a2ff12d41f384b8a2fb05440a9917b8092511a8aac487164b2c940818528a21314d429d8af4a203014c0d150ff813e087a872d5e31111431657f84d316052ba65748609192d42c62d290b0a183159c0df85289d9b1a4476684b4a1631a442d18ed10969420e14c956105393a4674884b4a1031a84296854726d141f60d784b89c97101472550778c8614fc710504d88fe391213fc64704fd39162998e449ce314f47384f358fee36da055c963015631126f6c6db274132ae36d86dd1bd9329e36e8c2494c735846538a631b9d329e79a853d153d298e35c84d913ad297e3f98a5e94bb32ac52e8a628a8315049048ca694bf297c433939919b60bcc1048aee9cc724d466e485f90ca4c4c433939902e20cdc7ce85431cc61a5442f8ea9158e29aa65cd3c9107525764ae8cb89fe30d44989944b1022150c18a81570f252f962758ff097bf2f9429b8bdea06b0b042f7501b82364f8a80cc715070d243e870890f27c922a6454942294bf1a9c35e42a98552297a7f8c1a3033a3bb49e0814e96cb258c5b28487075d3e7e2988cac917f11e445f4f7594d214fc6574f5393ca12d2655c5330a7e32aa52ec53114b92996532853f0a7232b2532ca650a6e29727a6c0b7182d31ee63d838088633d342188429084a41f2218d28f086242027a6d083254610b49484f238f7e44a2785c8530b1531feaae8c7e9e03566c68f4ef38a5a3e7a171c2e305313b9e34885f694d706f40ce4a61aa5248e409484eb0976162c2c3805302220192154ca6b099e2982009c01305510b6e00982da835f004c0d74ed18026519a3c7c0130f1d3b36009941c921f004c487474b80261d2a391c0130e452f4e0098bd29d8f004c7734e6780263b32727c0131c9d1596009856499bb004ca0d4cc180265712490c013124132d600994289883004c83b4935802624d261ac01320352fb600995ba97c3004cae34bc1802656323aec0130eb9258600989608827004c2094a0980263bca501c0131e010f2e00983ca8f07004c3c1470780261c1a066c013019927a600993188063004c01849e580264c124efc63d19c9273631f86a48313062461e45418a7a14ec52e41899ada31020b1c9ad0b110036a6483431ea648dc1b780fb0312058c00685408cdf3cb43378e2087b314ec1d68e8b0cda19bc90383d8936f474486249a98412163ca889254934b13dc4a3498b97c22fb24c2c4cf199125f6074847092f70efc81a84b892db02944a7804f0971027619b809d1781258e36d8cea85ff330417f8cdc91e72984a598cb48ac323cc57740438026399c731825d0551008636f932880270084009830b002615840214927822a4f8a47cc1fd29f923562a192848027004c46a48c58c86008a45ac71506760e1a454c54327c9004e00995be83b318fc85841d3a3de407411c92248153046ca82406388c24f72009c0130085007e0ec80a903a5004e27a8f75022a004c50190c10d4e1af42fc860900c6277a009c01310ce280c35386bf130a133c4d24013804213d47ba8013003e04bc19d81150e2a3c2c9cc88a905ee564410488f9221e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30a42fc8bcf28f6312c7384c2998522f7e398860917972cac2698b1491631a9c6e78aab1bd214e436e88af90b63882398cdcf09a63642307d2370c06183c6b242719ac2133c6c841cf8dba22c46b4417384e206c435c817315aa1924588417384e21ae40d8801d0bf22b54aa2864902e60d7c39881fd0bae17441cf896113261a440e781770a511cc698294fd246e180c556926f115d05ce13885f90d722b54aa28231260a0c340d8801d02e60e7c1de83b5274a073c763873124023fcc1209202839f4c140e79149240105ce13886b915aa192498285f90bae07f40b98c152402180c55688af915e4cb20b9c5f90d7209c456a95450c92173c2cf801d0bae0854018930503620cd45f08cdd1cce05cc12d81cf2b2e27a49da91ad24011cc63db8c110e62237e60288df068a2f2a52ecd050c7e3672138c1b117be016c13843ef8d221a1c0a1903484e31ae418681b104e20fbc1af8a5d25050fbe234846b193509c65ef81b110b6180435c869d061a17e47788323237209c41af8a5d0dda4a243eb89c925a20fbc9c38b7f8c122caa138cbcf28f61b945bf82710be2542c160846697bf06c465586b9061a00742fc84f517be1674324878f0b9e4e94080c1550202054a5efccab036213d45ef8225131a4e946594bdf97fa2f7c42d86010d7206c4655846908d60c3464d835f14ba4cb43a6928126e616cc6b0849f05e9326e2fc8681193653b41384c9b866a00742fc950b19360332659c6b9061a0552655c5f9179e29bc985947b17be312eaa293fb0be130a642d86a70c020c8c7104bfda69a33e429f8a8697bf1a9c42d86011c412ec62d894fc93db1b6c4f64b7f8d2a1a24890952480ab0eec02a84ba96e327945b6c4ef096a13bc98f8ed096cf51946e84b659a8a1364a8f4b3d8c8633da4f6c6dd16e252cc55949bf866a00b400b8cdd17c2096c0b980cc8d1f26fc4f646818d021a3a138c2710be20b043c24a758dc21b7456b4a6794ce29d2592d4e32a192bae6bc854726292ba623e90a495bb39b46a98d14952f264c1ff4a7599e62a02536c12909de0552534cb7f0a6e2ec2525cc5f06862ff250dca4b0a7a14ec5244a1594362bd429c8a1494cf14f429d8a7494bf2f246bb8c5894bb297c574834314b9297e56886091389297656e8609185128e61998e62942f562455149db841a54d4a7494ff0ce2565c3d884c90f2a504475248c9942e14f49044893ab2208143da8edb0dd9180636d86dd167a32aa0d8c1b10c011f6619e94928c0f258c77e429d853a0a62154c6b9199506c60d8860705521ae400e85f90fb2297c2ce86492a8a41f4836929503fa232461a47d9855217e40d887d92a8a00742ce8ec313ca192494a86072136299430381b10fb217e42ce906d03fa258c44948f381964fea449c2f30f6a4bec37647d98c0e0f6e35c8a5e836306c430386b905521f644498a5e8363181c1ed87d9055204644ed8bdf1472121c0d886a70d7e53f4433886510e21f0c7f887d7189602cc5b647d98c0e3dd43ec43db91e60aa430386b914be224c1ed4a39ab3a3e7c66643db8c0e0aa451c88f302322f7c353833b025206740d1924102ae3b5c7768319029e0f6c3e24a398c0e2d844b189db0e2a1a9c47982a90d72297c71084c914da04a453449db8c0e2d844b18cd71dfa24962698cc891e7181c3ec88f30c0e0aa435c8a5f0fb2297424389db0e2a299c2648a6d1d1e249408a958b0b0e0bd459285430f560ccc9898811055a0d0451c838294cf297424386a721f60454ad447d98c0e2d844b18877102a0aa45338b650fb22db2536c59d0bf2396425d9367295e51f2533c60712c62d8437687b52b222bba4edc60716d61a9c3038a6516c2258c7108a6512c61bb43da959115d5260e8aa8e8e91e729b429f8cb28fb3260c5b440ab99be31141a580aa8c1b21dc9898f9d069615c442840ab94ce02ac66946078c1a23cc3ec85f90c0e167447c906c8fb3183447987d8929714cc6db47d98fb20aa4303894b1127167400e85f909d6224c91c92951fde41f43438c3503d217ca4c2c98514f214c454d49858a7e14cc687494b8c1a330c95a8af9144214fc77e48f389aa2c52449c4eb0252128425d47d98c1a2cec95a910915f21a9c27d84dd2aed181e30388928cdf2d9c94c44db952e14c453a42a99296167415484db197e252c15485f90b3a41b40fe941f29f9136e2fc906d03fa183490394fc85530aa465f82a90c1a2c22154c2a909b62612250c6ff2a7e4bfc0d142a992961f6426d8b6109420aa22a0c20529f90aa635c85f90a8219bc29e82a88cdf17e42a084cf12c623ca2a0c5410cdd136e3ec894b0bf232f426d894b094317e44ed853b0d4e1afc43388710f861fec3eb94fd21f607f408a84a1092e3fbc37f819d24aa316c5bd817101662fe28ffc1191bb232345d6931b1841276e4ed811523fe4ca6acb9391182947fe35386bf10ce4e64710863b297a3fba65ec4db29fa07f47f7863b269a22c2479c74d26e623ca337c96329fa07f4337839f1cb1262e251866e91631a9c77e90fb0dba046c55847d9a6ba136c5b0894b0bf222c43ec94bd13151f6626d8963099e1ed43ec86ec96c333943208b6a9317133c26d8e591fde18ec37b87d90676136c4b184c90dda1ed43e582f5022a06740ab8a6913162d82534c58b25fe55aa4c5c6b9197a) (ReplayFast.packedGroup 6 0x2b240598ad6965f2cbcac88bb2967b2cf46af472f8d4e0bcc39782372ba533ce1698b9699bf0a7ca2782a099bb04b40928e4e95c73374571959116ad337655c9402974b055c79c4b4997564c845bc4a63a9d22d224dbc9b715510f660328dad1b6a0f646864a5f8c822d6a3ccc63f18b51c8652f8c5e8a0f18f498388650dba1a9c5318e208a0b53a4158c0451d1a164436e86a705ea080c68f8309071603e4390871f0f3212142828507174a3844a6482b1293d334e67b80231a95333629b905a937f0984198493793ca09748b245afa9fa0e7c2d78f00818713ac0614025804a26fa021c93700850f6626c83d8984b0ce46e1466b8cd63092665c4d31de512461ca8490970700b49a747a581021e92190c3211705012637980470092068a65ec6ab1cc924ce07e893299571b747b24c9b80ba4ee2625c4fd21e12486ac0892091371b6c44d4c298c7a50b2613c5351c552476388891c84bf009c12f400f8c22003a612c6e71e8d30061678fca81ff037c07f4a0daaa628325efc1c52169205e2988816914f229c73342d781b60b5a402d5c310092ec6370932c96ff3b8c7634b4fab8633725a4c0b3184929fe1a18b4894fb29fc26c8a7c95672a44559957115452c463438ee6936f019453b89b715092bfe8aa841d01923abc6f34397872e015c1e44a978d2e0e5c25795b494bf297c5a74a638b223c1424a872693b735846f58aaa939331ac6b48b8b263630124c0c94b153214c453b494b8a6614fc686478fab12285c29f8d188dd355ac08191288d7f38fc766947c8c07139c06195a08c0304a479c44db9bd246c46b041738a763552032c17300ca136c36e885b0c021afcab186e882e726040d886030b3a05cc032801d0bf2252cacb8c1502325514324878f20da345c9a749818362180c0b98cf500ca17e431d898111f23fba4a5c065036205cc67a89d30ea2219c9838065036205cc67a930a8c0706c40b98cf500ca180c36e86a7260a300457f8e20914b1bdc37c8298904b14bc921409d8f9e55ac047843e80cb06c427a86b902e60274ad081290776030ca7b8ed7123201940e18584818704a438a858b274a268204ec09d0d7e2094307409d82e606c467a86b9013a05cc0d884f5061a49bc0618115219e0bd491b87ab0f6a4e649c488710fa6252c6359497069635c2061d4f702aa3b5c03b80791e72030a04ec1730d4e06c427a85f90e2a243c9f2858b114a150c08a814502522a5c93790cf05ea1eac3da9313102a4e2404e894b899e252c52e86ec813b35a46a08cf91ae2395473283511a9a0d0404e8c049297133c29d8d04914b0cec27a85872ad6067476b81bf029e51bc8878f329127376429b8d2a905b362429b8d04904b136c36e885b0d4a1ba2301cb3b0c0637ca374caf90c12348a35fd3111629183e6b08609161104060a9810116b918065bf8dce89b737a43048b3a839f13d40e4417382e6073c30081b109ce1a9c4c295db0dd21bac41643ef9296136a0b9c6b902e618040d881cf09ce07242fc860f139249bc353885b07de1d4459887b90fa6219ca4b834b1be1183e273953f1129073e0e788251956046c30790ce8c1b343c31f8dc0839f2ff4614859d0bf2073c93786bf099e183454946bf961253ec37687b505e656440fe906d171518362678a5d1149073e0d881cf185116a6267847b0b511806191860103621afc1dc860d260a17e44ed889309923a94acb49db877253f44ed81fd0c76175a306c1b10646180435f805b198606c41dc85f91cb207f430695d88323055c0c84a1da6c22a4a4c0d4fb09b2376431f8d1a8d7f4c2c73883230c0206c40e7c6a729fa1afc0fe88672a0218ec0e787508c0326045ef860103622ec44edcefd219e565c08a95089303298c30490c48c1b13241dc8ea52b2e224a1d7c6dd1a6e073a0b9c3af036205cc3068981130922c64588a850a7629da458c53d0a7e33da306cbfd02e70ebc3068173198622c24c0c3b9090e46e48198ef0916349bc0d883b90bf2224e3768efd0f6a13248fa82f28c1b05cc661926f0dda1ed477e860d150e133c549460da9662e2cac892368887287429f8af6875f06c4306889308860c8c23483ae8c031cc4458444382e62c6430086ed0f6a1d4c3e7889308ba06c477e937d05e6132408a8e8f13020e7c2d984430e61260658c898113b62ef45bd8c6f1741260669189811555224e3008b108c1b18043538b1102e62c64306882d87de312c691460d8c021a9c35c8c9b162205cc10c89c9061a2c6422e86ed26fa1f5c3da811505e61c14613882d0efe224c3068b40984f2c640d8844307de0e7c691898193022ed2588c173163225145fe86092a6a2b2a416ca3316b62f14aa68bac82e706c44168b110bf2192444a81730e2a0ce43538cbd184d32ae51086031559309e6138caa997b2614659c6e3221d32ae93781b11c421bb430787b5297a5402613c1b10dd64c14a7d914711720e7c40e8a5c928b35844528aaa905b2c4461481b108d205cc1d7c6b915aa1a9c300885b0bf20fbc1d7854328a90fbe3048b3b14422be42c8853f12890ebe42d8d23155637c429f882d075e0d041a8869507de4aac6134c9b90b61afc4338c9b0c122cec51090cd15f1326e6918efd189714fc5554945928a0eba614c85b0c0230a491b860904e130a65fe8efc962306c461486491622)) (q (ReplayFast.packedGroup 6 0x1a9c35e886727320bd408a8503008221949c487c30dba38fc747847917e250c442c834329924c0caf585990e5e03dc0f1409780ca132498586a70d7a219c3e1850303fa192443887d7067a463c9cc82f5022a21949c486dd1c7e12ec7478f3b077e24dc5f894d12661004604b80110d4e2ff407d4097812e0044353818900ca1af443393990dba0bd408a819119863884108853b104a2dec9c8931b17f1084667c89c90a624e446a641918d721a9c35e886727320bd408a811f83860e2a04bc0110d4e025c53780fb8dba388431f94fb120a29e204bc0110d4e019436e80971986274c9984097802200340c4833d0c921a9c03286bd10e21f5c43387c30a0607f48c789d301f501167768c330541004600686a700ca1af443393990dba1ae417a8115002213ac4e689550f5a2fcc2108045130a3882022c627061a4a92008c18900220c8c03285030d4e1af4433939905ea01044329389061221c43eb886f0fbe1dc436e8e210c8218fc52e8a791a3604ccaca8371270e072c2a185490a8a0d1c2bd8d0f01c61e4c04b819080230624032800d0926169c35c8183002203ec08f80450dca04640efc6490e2e45d208fc18900ca169c2498183002203ec37586dd023e04645fc956323fd047e35380650d7a219c9cc82f5022a169c2498183002203ec35c8649023e2fc438b8d2c823f1bac5f9871f02e22fe436e9563184103ee35380650d7a219c9cc82f5022a1cb436e8e210c7e297468d8bf92722343c23f8595260101165f785371819004628186a70d7a219c9cc82f5008221949c487c326360d0ca64889d0e5e0c1c07d81df04220b7408f400d80ca0d2400686a70d7a219c9cc86b900220bd45928115008a070c15894b329750ac635386bd10ce1b7483389da808b34ec4ae400d869206241ed84db0ad6019435c800d008a1bac4eb40458dba01942b58945001b1a9c35e886727320bd4281804110ca4e2418488710fae211c3e186dd0c7a16447bf8e8d008a385c10185071c42347c83b81170a66063c1588481001a408c38e83470f2e1f8ca4f93270822384226dc18306920624032804509b50e2e19e8f3903463b5c1c543db8692062403284db0d4e1af4433804529a61c82022c6a7215a3dfc02286bd10ce211c74685910c7a21949c487c327321b7417a82031c42347c28383090a0a1204241886a869301941a485af07b61cc435380650d7a219c9cc86dd05ea04544aa83ef10b64cc2398c06500220d221edc4c90d4e1ae409481c309760f6c1cf84d51e0a36422d7c0650f3213243538065025212ec1cf8f050e610d2635380650d7a219c9cc86dd069216bc41a8b1920b6218c2d78349031248cc35380650d7a21949898d911b6e4dd46f848358b5e0d2435c88350d4e019436e88af0d4e1af4433939910c70bd408a895507dd20d609481c316a516be1a484eb0d4e019435e886727321b742c887ac869301942d7883482670d240998306906b1a9c36e88351c42373c29b8d228b5f1a9c35e886727321b742d78f7e8f5b0bd445f8d1e8f331a9c35e8867002244ac8668d1509a634023b6c39f1d1106260c480650f5a218c3b6818900ca294435386bd10ce291c3cc84d5149a433462747998d4e1af443488670f32294c5088487149243342998c50949329240118a4e94a71e6436e8f4894a32b5c9ea4a11a7322842523ca47219a30f2508cac72b51218e431818900ca1a9c35e88672732284452994b318cd284631e86dd1436416a431c76d00ca1a9c275903d022a12ec1cf8f0519291eb635386bd10ce4e6452c94b318d51db60c480650d4e1b74528879926611c8636e94ac890b147c0df93de87170c3499b4189890a06244e680650eda0e2c3538ccf0d76219c3d6886314be28449c88c7714be1f0c36e86a50e41284666786dd18c63882431c7c3139a333c36e8f3902ae284429d8c6318be4e444098bc88f5b1a9c3d686ba8edb27341c58ccf10c62d443b694fc939b273456fc6f9066e2982431c33d139a31aa3b6c20515bd0e2e35386b9124e070a0c4c38b00ca12143b686b903861a9c2498ccf0d76219c41887fb0926218c74a81888edb0454353806527c50e2e032848515ae1a9c35c81c30eda0e2c57184d507b52b8e3538ad70d72070c3b686bb10ce20c49cc8ae28edb2d4c667955f0ed92d4e19e81a3013648e42758e9b09751db63b68c66838713d4a7b8ed7033a066c37c85870b16070c78d8017026d2b5e353892694233b5c35386b90c9228445a98c770ff611ec9b08ad728112d4e285948e95af163442c49cd825213ac9ea819d09763b5c1df95b9252512162428ad718ca31c462986dd13992b5e03286a7090a1b7456b8799184d2b5e36e8c612ad231324d8c9611d0d218e6338c73188a3b2c62a476d989a26c461f44858d4e01943b68c43090a4fda3b6cc8d0f321a9c36e8e210a6e316a38fc48729321e4a242d5a1073e4d2c418872d147a33d462a8c8718e6467463e43b18d4e1b74998438b96a6385c63940118d4e1af4433939905ea140c020886527120c2442386dd0c7a16447468f050406218c6f5905b10b2045c866853307161c7c00884850eda13541d8486380821af443388470dba16447468f050406216407c838b10c621d2564c63f004524de4f28695126e0974110943f08cd29fe179806515921cbcac88a7e9593) (q (ReplayFast.packedGroup 6 0x18c35e886727320bcc43787df023221a43f080ab20b6077c43293130ee22fcc38f8157156637641b882731c31077e5d58a310e8a2e245bc93d503bd02ae5ac8c8b14ae1d1429c8c6918b248b4011809119023a249ea839f290e311a031c6a70156019435e8867273201cc006850327c60454031825505622aa4a598d5f12aa34bc6da85331632416a158c0650d4e4f8c08a86bd10ce4e648898a3129662e244aa95a9173e390c23c853310b216b482d425584aa019435393e3022a1af4433939910d24e44597806522262de45cf8b190045095635380650d7a219c9cc87c310ca4e2443887d714fd018e006807301562c6412a811900c5095658c80650a061a9c35e88710fae219c3e1939914c601945d58b79261e3332055c00d0155064604580871ee5045e35386bd10e21f5c432938910ce1f0c9cc850327c601041a1930306da1cbc12a40ab99261a9c03286bd10ce4e649ed8ae480e71a9c03286bd10ce4e64039800d015622c408b94b329f61a9c03286bd10ce4e644f6905a822f00340398ab0815702ac353819100ca1af44339399001a0bd408a807309d62554ad484bb073e045c43c83bf1562019428181fd0d4e1af4433939905ea21949c487c31b3a27dc672893709aa391c61841178d4e019435e8867106221a4158894b10b6019408b905a856329dc55488c5153102ae03286a70d7a219c9cc82b105ba02aca5994fa82e73bb415040ab8562003403986a700ca1af443382dd0dd61b9c05586490a0607f43fd8aa3150a13640b98a9085bb02ac32486a70322019435e88672732003417a81150a0607f403982111a562ac46ec86a700ca1af443787df0396331c9908ce4856301cc0068065056222c41d7905a85630034695819100ca003428181fd0d4e1af4433939905ea04540558649042201cc43787df10ca4c4c559853f20b637640efc1cb03bd084627783b90baa1a4425b41df998e4c844b141179f6634ba055c073001a064442d80638d4e019435e886727320bd4281804110ca4e2418488710fae21bc3ef883110d202ac45881df022e52cc4bf8d571abe34fc0e593871f66080c26981330af215ec1a3854900c633da0efca7d136d02ae35380650d7a219c9cc82f5022a21bc3ef883110d202ac53b8d191a42340c29c81cb1f66134c46e839f1d123432055c0ab0a7e285a055c6a700ca1af4434802310ce4e6417a811510de1f7c418905b0ce2077c1088e891d1e0e7c26484ef0b6a02ac5768dcc84231a9c03286bd10ce4e6408b905b10d2008c17a8503008221949c4830910e21f5c43787df106235ecaee8db51366134c09981cb270e56547d982030af60d1c2a48063874a018a0efcaa915321db47d941c38cea129a039c1910d4e019435e88670f8601cc0069399158e3ce40ab94c90ad621c43eb88652626060c4f989f5186237f40b8834b286a3e7455f8dc106de113406f82ab0aaa21ea0c4c6a700ca1af443387c302ae53240069399158e1fec43486b90386342c01181890a76262c82d83a712c5062660181711a9501ce00681910d4e019435e886727322b1c0ef821100e6346429a81890dbe1b841588d0c80e708440ef8191001a14ec03986e71bb2062632486a700ca1af44339399158e21c43eb87fb0f860cf426c850303fa463c0c48173181e4e446bd417388f605cc9b0407383be14ec10886490d4e064403286bd10ca4e2443387fb001a01cc6c38ecb099e4d8466a839f1172374c59485031dfa38c40fe95dd183e17540b888ba80e714ec324869b0b4e1a9c03286bd10ce1fec13486b909b2140c77e898b03fa1b641cf83a70baa175c4b186910d0a16741bc830d1dee3d041f983f91e7a01cc70a421183be1a9c03286bd10ce1fec00682111a3234846818d550a6a4d8416e86e70b5616a216ec6a700ca1af443387fb1a323af408a8d190a6a348477e93f10dc20f64158d39117ed08460ef86a700ca1af443387fb001a0ac47458d8f1d7a0454108885b0d490ac66c38d6d1b99084665393911a5d077e0c8800d042235a432486a700ca1af443887d710ce1f0c434833d025233d428181fd231e34ac03281df14ba37646188f2b2722332c6e041df8d72008c60c81de842300341088d5719ee34fc59e85370d4e019435e886727320bd4a2981150dc257549c88c0284230034695800d1126216c032905b0dc2064400681290d4e019435e8865262621a415882dd0046084487c84c91d1e371216ec6431f5e363cab88dcc8563126c29b8ddd10be307a108d3291c41078e08a88670ff63b2c0e18c468323003464e418989b211f43b781739a3e0e7c2c685d4823f165c3278ce681f714dc998409799864cc2008c19d1e66327a006c0970d4e019435e886727320034008863f29f652cc53c401180ca1b745fe905a801b01940068011012e03ec35386bd10ce4e6417a811509921b747478879023e261482d411f8c7e297426a8cae81f71a9c35e886727320bd408a80fb14fa4334a598ced19e103ee2648e8f01f64f5407b40fb8d4e1af443488670dba18fc866802320b614dc54a40f781ee137426a8cfe81ef32a42698cac812f1a9c0c480650d7a219c9cc82f5022a004400686dd0d72025c4e681c3023e330c82d849d1a82135465f409789921a9c03286bd10ce1f0c36e80971986046482d817301ee2d1ca0a8bfe81ef) (ReplayFast.packedGroup 6 0x21bc3ef88670fc24e6404f8649001a0ce435c93f3077e0eac160839f012e11b4457826906d21bac31f82f505e6376421b8e9319ca0104360886f0fbe21b43cd80ab08be3f3c1f281ad047207948304437873e0ce4150808f1c0e46d4672845f1f9e10dc72583a4915f22bc57784dd115e025c2bb8af900ca27bc51089db8d4e1af443787df10ce4e6417a89db031a4c824f7ca2100ca1a9c35e88670fc24e644348a1505ea43344ed8023022a16a40b2839f087d22be04b8b2a84a31a9c9cd9590813f027c04b806504a2330c45789d713dd27de73b959093df27bc26e896314ca416a4f7ca2b16ea14fc35393e320b6045436f8e8f173922be23686c110ce4e64ac88323175a2dac5bd8f4908be3dea128c09f00ca1324360886710de4e643ef84c9012e0944ac88b6b16f63f3c5cb854b17890946ac88bac82cb3a24590409f80ca025c4578a1521f22d0204bc065013e0ee427390331d4a1a9c4c286912b2e3a1c04b409f801a1c5434d82510672192488783ef0d1a1a2ca79897b1d0e174400583ab008a4ecc16082c31c0e027c0b24251801a094423b898e84a313ac006898f28aa114423889ef1d4a09424f7c06509d6003438a80a3131e5154228847101da26844d685430d360edc2b48aff03c60ccc7e183830b8e0d04192942318da2f124f6d1cf1fee090c92949e998423fc46f049db92c629947a449d7840a140a4e4cbad09ba2daa251c4a30ea126de12e83aa93670eac7ca80b704cd262e6168c39023e30c24c0cb0d157a2b4c6bb8b0687df1c547ec43618e5e0d8460242559e3a219435086db04aa2c64998425587de09547f88a6692f3545c4bc497f8d421b6c78e933110ce25e4aa08643157525e6562864715ed257612091fc888f03a414b4373888e2cfa05ec08b010e02c405e83729297022c1d5494581921072482cbcf16a9028e051858a91ff1c647e982371fd1111e2238ca08b5716ac7f1489d913a31e245fc8bf166123764f4858a918b190c67c457f875a15fa45fc64315f122f635886b31b3122c632286471a0122be565864715f12276296853715e50ea609b814e85ff0ea417f46418c8234c2449c39f206521ae7cd858a90c7191c698485f872233e2412c9ef10491d7e3af8da48cdb19b4a45484797f214ec60248358c861bb238fc71f069623fa412cd270c8e2ee2400c53b2a5d1f8e19483650f5b0ca40de93568f33133454447978c8a2eb23b8c3e90b151dbe1a8834b17911db641487b68e8b04dc0a64731819651b2397cd7126fe35a2390c5db24191c7e611834319211b66356870d2716222a313c6db1a1117ae31385ea87ab1c7c1ea86d925991c7e97288bd25951b661e792e08ceb190c69843ab9d820a621d4c3a91ac60e9c1d58d2487530ea41d58cfa8bf717ec700466fa94636e2320c3ad1add189e5758dbf0a8a366a2f5caeb1bad0fd66bf8f811b9615146d343898dc654ca0d3c1a703520e249df83f48b6b0aec89045af812250e22d5d235047a47ca26dd57b23ca4cec26d43c7805a0f1a2d4cb2b08be2be22cad1db242608e480243db87b633922c2c713100115ee787929a8af348142ed92a08aab1c0c9fe83828a9315249d18fc9047a470a2a4d1fd1d5a46a229ac057078d040608083808a0f52849d7837e8a0b0b2ca3044dba3ca404a267c4510b0d11de0778c1c8823368c6e385511c010ebe337929e874b0e941d743f98c2224ea1edd3bd19d50f6622f8d30875f36246f085511e4d0e96ae68c851e4d0e2e23d8da486e3032ca2441b9870e0e040dc82bd18150d264128b00868f0efc0968e8885bb3c9442982510b090ac6513853f16dd09d613a853f0a6228a213aca250a662dca12acbf50a7e28fa108c12916a5078e243871f072614a20efc5330a6229ca0c4c2431935045ea9094a705e902ce32190f8815713749908477261101ceaa2821304ba17ac0fd4063873e25e2006c00d00ca01cc35393e3022a1af443480ab00c6169c08b80b3031222c44aa8980831327340c4939117ee14ec60141898dd62e6c669411798b214c429f853b1902295c9198c6880e701cc661800d00ca140c0c482050d4e4f8c08b905b03be287c08d8b0683bf019435393e3022a02ac4aa95968313003403286a700e64f8c08a81170156018c518811b17124f544aa8b9516d2390c66195aa822f003403986a700ca045c35e886710ca21c49cc87c327121f5c53f80630156003403286a700e6045c9f18115139a0cdc9c8819d1986416c36f81891a19045e055800d00c61a9c03286b918b231d44e68c69099e433c0f186ba815702ac00680730d4e019435e8867273221c43eb886527121f0c53f81de81671a9c35e886727320bcc43887d70f8602cc08b41df96b2564457240ab801a01cc08c878f001a01cc03186a700ca1af443493e3022a219c3f0939905e607f408c80ab10de1f7c0ef82110c8e09d403295a306e229da108c63b175628c43a281cb171208445b084dd1691077e006807300c61a9c03286bd10d24f8c08a88670fc24e6408c80ab10de1f7c82d81df2b220954158800d00e6018c35380650d7a219c9cc886927c604543f080ab20b621bc3ef81df2b22287a158d4b3160d0956353800d00ca1af4433939900e6018c9f1811510de1f7c08c88690fc202ac82d81df2b221b7c590800d00ca1a9c03993e3022a)))) (q (q (ReplayFast.packedGroup 6 0x44021a4c4cf0b150c6602789b285531fec25142758e3223fc7e3425189ce2372127c69119ba12e20f2c5d507e217420e6c00b06ea035a0bec1052ad905962759455131e260ca554125a9e6002a08fc6e91e4503de1f68770813f14dc87c406b877a0ed465a40138026027c03580f6823b30d401884b10fb103de35380652b2e047a035c0f700d6003404f811d182a01943538013023f02ac2bb9330823b19248b4833d02e2079445d8e870342078c1e18395124103de035809f002601943538cc3023229d499880ab965614dc57c409f80d61a6c05584c9013e19240068eb722d24f940e4868b08a23a1c72f906c81833b0c98c409f80d602ac661809f00260194acb80c10d4e1af499889cd27c6219c24e87c31301030603580ab099200349f281c908a2256404fc06b00ca00340b281cd001a0cec35386bd2466027a055c06b0d4e019434d86bb10ca4e24055864901820034a798eb722d23f0c345800b1d0e41b41a085051ee2210c08e95d301ae118c207840d060e0dd441f8085089606a422085d92a9d030613a80ab80d6273403286a70d7621a4055959719860d243a640ab80ca1a9c35d806b001a0cec0b281cd013f219c66187c327320bd408a819d02ae027c40983191bfa093c5e2409f9872211c87c40138d4e01ac0328013001a02ac12880f7023e19248b494f30d7a21949c483e500ca047c0608739068e0ee435386bd10d2027c154411f89921a9c08f89271d01047e35389f7139103de12880ab00d6003400986a700ca1ae435d88652712047c324916929e60f940608739068e049403286a70d7621949898869055205f46878d3301ee2fe21a3ce8719ba4282092c0c10e7219248b4869b07720edc1df846d17da24dc09285c10c3e1a5c2f1807308b624d465a41258e7241b472781250fb10aa66ec8daf1592346a128c0130d4e019412884c9124e3a3a128c013213e01ac1a38b831c9e02ac032811f1d0e078c0b886a70d7621944f4817d1a663fc45fc417d8d4e1aec43387c30a6e0ec208fc6a70d7621a41288119261e330c5d6908916f502ae03589cd002702ac0be864900d6003434d80131d0e1a2c942930a8027004cacb8349015613240be864900d600348b480650d3604741549501023e53ec82d411f89b237646d794911ba9047638a928527ca07244a6845108e20fa41c240ab80d600340be86490d36004ca79916900ca1a9c35d886527120f9494283690306565c03286a70d76219c3248269023e019435386bb10ce1fec055811c823f0e7c743858d0b3a216403286a70d7621b43d3811f08fa35c421b8cf8823f37246e0811f1b79047642f8d0e8157019435386bb10ce1fec1b083ef19de21bc3ef886d0f4e1f8421b84a9072204746d78dc1023e36f4a808cd11f223f3c05595e5087d10de03286a70d7621b43d38d691ab2353408f90811aca54042cd43efa9f60e4430643e58d16002c743906d0682210cae980d728be4fd422043619b920e446b8401382fa192403586a700ca1ae435e886d0f4e09d4006801307ca01941548b652a020d844c584d91ea237521f2c06b02fa09d400686b90026274c03286a70d7a219c3e183b1982a1a9c9f18efd022a3ce40ab94e71026451a16dc63f1bf9004e3249169067a32cc39c817103ca4fccaef81a10026248213ac6e30c921a6c75b800c82fb019413a817d261609420bec27502fa330c3538065261e2e2c6138bac84eb019413a959104a21ed44388f1d0ebd09d6006817d00ca2d2c13a8bc509920d44454427582fa4c3c6618b7b171614ec77e417d80d60034032869b0dca046494281cd02fa13249f2854304ea56443d587b5102a21c478e8d331ae233f46fe8ae91b9109d60358119001a05f426486e50d364a140e693e50a861a9c03286bd10ce1cb45de8b7b17162e841a48ae882fb1a6c035800d02321b9494281cd06761a9c03286bb04a2219c3fd872d177a2dec5c5817d1741073608c833b02e242a47de82eb10a622d40e681c883cb2e0c810817111763a1c1de83b512c2010c5bf8bed04ba07141ac874682fb578490d90a282cb0cec34d928507de1a2ca7985d500164b249d98f2481ef0d44ac1406b80d62ff403280f71ad253ec1d840f78d4e019407b86bd10ce4e64a59810881ef01ac5fe80f700ca059207bc0f715610596353901a81ef01941d84097823640a4a59406b8d4e025c03583b902ca132475280650d7a219c9cc817d0d4e1af443393992b22330c13a8e432661025e0b284c900d6025c03286a70d7a219c9cc83b900ca03dc0bece870d2257fa0b2c06b077200340be83390c923a1c348859f0b424cd44a5816482fb019404b806b07721a9c35d886701ee4e64661959109de3a9413a8e431e91059627782da81ef4e643538cc3142a0bd499881150dbe1b740b2406b80d6025c07b80650d4e1af4433806b012e10dc04fc4dd124901ae035809f001a025c0be81e506463bf436e8d2a83cb019436088670dd6219498987c30c920ce435c93f3077e0eac045824d076e34cc1898bf917da097468286d50e760d044538d0e82fb01ac04b8d1a80d7019435c809f0c924fcc1cf88af001a09a404b836903ca27bc29b86070a6e1b0443787df10da1e6c43387e10156117c7e783e5087e06b403589db02f927be04b80650d82219c21bcaa5219a37620f2c0650d82) (q (ReplayFast.packedGroup 6 0x12ec37b873f1279045e3eb87b50f96045a4f4c215042600c2198cbed0661279e4f389e9202608fc7e949e9849208f490e49e7a4da3fa412091f886a70d4c93449dba4321304877407581b201d24e6d38513932724124824123ed27267f3823f1fa126ce1a884a89317176c11f8b3691b72ae446d820516ad260e92e9211047a4002267c4cf1171260637c86f705ca5204209829e92ff18448364979992a2aac0e58dce84c70464131495984e20032337c66f16ce364a4a5cfdb0ad124de1af800a9267083451b492782522b7c0d14925825236c2490c5ff0b1e1782337cb670cdd0d4e1a990f480cf54b4033490995a24d0246ac24723b6497c1219004848f23547f38247237923fe6798c7691ab09141248fc491a32d540778c169193032c9d648bb844e28ba45ac23f1fd922c61608917052d0f1e00b83c6915f22bc7bc860b1bc922be7bc8b36915302dca6344b793ca12da453c6ad1971225e02e8ff4895b113494e4491895a12441fe487188b217da437c6110c5121b659882d31769102e423883f206508be3248235045e102c05b829c90d312cc1db8ed090cb577c423485f8c9208541df93f2908f19242d082130ba920fe3488ec313c920c61dc9032904b165c655481d84de48c2409d19f049d0e4656f923307211fee44886d48fef040c01847df971a046c51a45fb841a082456544438bf6110a3ecc6f70dfe0e1a3cdcddf0a6e34c22bfc53b0afd1dc635585510a5e189a3afc6db2a551cee872945c83cf117c0f3472d9a6a0eb46b943d99bbe0f6467446e993fe47aa360cde30a6e34d235fc25d20c50e4627395a102520eec1c8416d82da4d5a138c06504e11af634191d284e309c400846bb805e485235cc2f524360c520b1c1bf02c50fce1f483f309651a9e2c795108d431fdc6d242558b4e0952335c40916750956335860904aa2be2335c5e304e307f428142558cd6095429f86430bc607f4138866d8db64cb212ac66b0a7e190c2f181fd04a919ae4f385e303fa2422307cf55060d183698993891979181e1dd84ba86330c6466f409f8aa2027a2f1c011001916a614d8e0707f90ac6158853b0a7a28922cdc0ed08e1077e29681de8b1b2d7c5c245418dde1b8c2af858b083e002c23494508a0b13bc35f44dd8dbe2f3226cc6ab26b5134e02f8932899f0fc46ae44a98d563ae2251c5432329110e51e93ff1be910be0d181032a3103ee1138dd4813f11fc40b401180ca027c00880b31eb62d02059c6431a65027e00880131be10046009801109ba02cc04f84d2816700442a090b3165500460098d2301f6110c05985411e3a21bc3ef88672732004400982f5022a18042518d9102ae3cd207dc5410026373a059c5410d421b6c009842f09ba02cc2548c270a0902ce00984dd0d421b6c07d86db1e3a219c26780b31eba2c0a217c54100262b746e78d230d42358426c90f925a236449b4842f1039150622180110026150430182108a833c7443386db0a82163426784d28b1b42cc58445418026216c69190f90a763582282d0b315e9133e29d84ce89bb42cc45f44a39d1e13bc96884a319b5110e2218f1d10ce4e6400984dd0a0a43e47ad8a148a0b4f6c45f44dd8d421b6c0098aa72662004c42d44d3a1662be2267c6430ea1110e38a86a100220ce4009844328aa263c275854328460d041c0849d0a09110e2218f1d10ce4e64a918aaa8887216c22144a9a1662bc2221cf5b119243e221bce0d2151103e7ed856684ab19ac33693308023004c12a801104e352346f840118db60ca4008860904e202aca9a42718c121ae43f98af92a6a14ec29f860f0c062882008c271088612a42078011086e4114267853715ed004619d84c9025200448c944cf8b1a394a254c2710d421b6c56e8b25081e3882221c2710db62a9c20786ed0f6a1374a2995911625103e4bc864711623454269854084e31b6c35c87f31632103c3018271160a2bdc3528b1284e3081413894fc881f1ae43f986db081e139c254844326fa04544c789a1274a12ea254caab1a4641e4ac8440f94ce09c482243299a222ed212ac25500260ca42078979099e315c36d8ac3199a2aea207c01304aa0ca420788250412444c3358a692659103e009825511a20ca619484a9099d0ca62078f1d10ce4e64194959116ed0ca678e886727321a8436d83290c8e03ec26ec77f05e510de3bf94fc86532e9c29b84dc84ab09540098437099e263c3508329274a141649389a0886f14145868acf166a2bf41d684371efa4f62282c9790db63c74433850518ae2aec55e853b0ea1141657b8b050a7625fa207c9d71771095612a80131be2444c5e242558a0a103c2cd8f1d10ce20c40098255113e0e7c194c6a109d6249c25d4255865209522cdcf1d10ce4e6400993db0b350ca6275945511aa0ca22cdcb771632166c207c4eb081d166e44b8a2c8a0b004c2828f1d0b1b219c9cc95908a0b3c74433939927b62e1c5bb853b09bb2c6487c44cf959e444c59a44a9964e2bdc29b897e894713747e7449da74a116e0a284ba8653103ca2a898f08a21c541998f93070627e40778e370826278c194882705da2db2207c129121e103c4d04437959e53a459a440f9e660514ab543efa7da232a165c2cb07050fb619d8fd887cb04a45f243b1867a32ca1c8c2dd03450e162d48aee86eb08148dd4361824e) (ReplayFast.packedGroup 6 0x8022d2c63f18dd04ce359813280e71694039430796820774510805515ce19dc58494b302361eac1839313167e141c7ce467796820154573895509d6045417a83070f562cfc989871127923e72183d0cf05ea1eac9899389060e3e722ccc71109a907760ee8b40860f1ab41a5830709822c520eec05515ce1ab41a586db030615ac46b88d31676003459f8eb50a864fbc7ce9353020e131440d888903ba06a406f93991f9a0bd43be80f50082134c38e859910b10b769198925124e13ac56f836105b9015602a86771612030e061892480ab1c5402a830b09ab3b2427b89470b0e221c1fb888522fa005c4044055967e178c02a8023162a135447c40558cee2c24a2a898f08a213ac2bb8a2111b211ac57c85e30a7e07f402a8b71005e07ac51c8bb115b119de58a86a5167e29cc23d8a771442046c29e94b3061613dc74e87b30f6a3b2459b87d10cee129459884cd14dd29de35283db167d1a9658a857714e61a9457c4a75874e008a539c6db168129be30b80228aff17641a586ad0db615fc29d932f0ea24e844c587b9060929a63088e5894bf0c2c52f44c78dc6131caa44a6783fa004a0ecc59703b1299631f904094c70ed445c4a5f8e260e0252ecd951d05197632e8b40853f192414f4a5782363562529d3cf004529464b49558942f184450b4217804e005481f8216949f046c5c9444b8896112422692da88974b6422592ea8c570e9c664405980b217422cfc59f0ba915e62bc862a949b487488682fb256d29266a88b35040a2ee2523c935255514ae4be819e86cf07141b345218a4214aa4ebc69b1ab51826199825b06b20cb21c8c22724090dd65ae815086530b4c1a59350831f063c3a6425584aa291c1948bb513ae2cc2194c255148e17ec2814255948e086419487f3061a0dd432294e90c12083412a87b515f23b6c376853b01560e44584437585ca21b41ba8b30948f0b941b9821909ba0c348dd48fb9f4a447c11e91228fe30074043808b1e5e31b447d47d98dfe1bdc63d87d88947128c3f89198885b4b5484e842d25e922d67eb88b5203d28fe05b82bf1a7128f619294e0806f00dc51dcbd128b63c6251bd0c10abd28d61eb80229463117c011441b89fa106a517c0df1cb528b601d8bd08ce719cc17a43df87be008a515c10b026d28a60c68a3b2b9d06960d29456944b211caa286172bbd288e10c82e5238d285e35a862c871f13349d441a7834e10320f0c1151725008636f93250dda21dc9be8021071e1ed440a82f30a2a078402095e690731ed49ed45bb85ee20e43d985bb03871f440e14a158c8e1d32504c6db29bd27561859158906f106c4ea846d10fa0f044b990e31d451d9e06c8766813b20dc08a809c93ff172c1e0406780ce39824f1cafb040a2df24efc4fd0abd258e5e984590b11243e10c84dd1ddd23a60288216825b04b44f244ddaaca1372408cedf0045158671b838289bb2ccc1028bb6898f006c1c482fc8857002c065944487131b9403d80b927620e221d1c1c514110d3638888e8808b1ad4ad64023804633a42f181fd0a06008c0328ce8804733ac1a68cd70046011466d896319921b5444483a3195d0d3627b8ceb0d5a0d343888023008a336c6578f750c8632e21edc30b09ee243a1a6ccc9069a011466d8caf0c861c440118ceb12c6298465f8fdf0a7611ec43b860d1e590d360228cdb195e190c0118ceb19920d342748c7f1bb633421a6cceb19921aac0228cdb195e190c0118cbf0a0e3f72098c47f0aa21372011c02315de011466d93db0f6a258c4ef8f750dd9008e675834b18920d04577804519b64f6c9b9835117d632bc321813113c605c40118cd08263011466d864315de4f6c3d887cd0f2a1ed41048963049a33947818e1108561bb2022ccc919d60f6c5f58351098e0f6c5f5804506be33ac1a88a15250e18343d582f5022a0544098834d098a335c283c5431d69011667583db17d60d4450a871310de332467084c71d3e4cfc3428aef13fe1ee49cc82f305ea56440fe811516d6055432483390089131e67586ad099213c427b8cbf19ae11ec2a586d5267a222a1edca1519d60f6c167856118920d2c28386b50c2256b443784c909e213dc66486f7197e335c7f78d5d098d141e1678561189233842838cc90a8633ac2a58eb519ad141e675834b0a0d158650a8ceb0e260ccc1bf901910de33241a08cd719c2152c283ca17020d0f6e50a85610e260ccc437850707b62042283c50716d628542b0871310de33845778205044e46ec48b91a0902333243898a1519d607f417987ab2626517466b84f7203214340804507942a1584389886f0666288c2838aef07b6197c408486f8d6a21ba408ca15279a20449054a238c92285449e8ce107b6197c92c891723022bba2b0cceb0d5a31241a5888326a20db40fe87d327321584324893d07b520461138ce0820f1ab418281071021287e1028882942f089c5774a15942a3384675830b15de3124717834b0e6622441ed8f08942b258c35a8611142a18b42648a171fde396431d839f199213c427b8cbf196e350a50bc59d0c221ad42f9806d05924f3250acceb0dee1c4c388893d1892335c0fe93ef0a963322508c2272b220b4c6dd49ff86a24de2022c0451d0d27de5d48a2290db21b464a49ef97420b4c591473f8d0e1a4430885f309161a54346869d0c5a))) (q (ReplayFast.packedGroup 6 0x161c0ee81991e66214c00b8809029d0776040807f2071015627b81dd287a388c13d862b00aa259429889b884f713dc0ee943d1c461c442b58183014e00040408a611d6a150c44c881f1c821f143e393730f761fa40c0827b124625bc3598343271e183c17a427b8c76020c03f827b163e21b44f58023071e269a436ca1710d9207e483853b12050776388833714c23ad42a1889903ba241c480890b099a207a44cc0810106238c47388e10d660c5c47e481f810201fc8498197227d0776040808322a608140ee41e783ce28143b9c4f702011bcea1e8e230c57261c29d896487db3d5c75341e7939e0fb4502862b020213c44ba84f9127e26544e181e712ad18ae08084f113a6388c27c84c901020214379896f0c564be2379c30b0e26040427c84f10de6207c3e58e410ee60ccc4e98081113226447628efa9133151423f810109f213c437988190fd21ff42648081010a4be41cf8899272e27aa44cc8990046518c765895e8ee71bcc40c87e90ffa241c485890108fa1514a31838f122621bc4f546f381020214707930112dd0fb6040807f140a1a6438981010de613e4278899b1286274c6ac8e2307da22ac4ad8e3d0ee63b2a379c8f911da1bca315c62b12a5249e042807f211d228629c8537114123e647c80810106273c45b891b13ea14e471688fb8c7e259247cc7130d320cec7ec89cf11db388c29b89648f1b1b9449b470da6261e3438693271bfd23aea6082a091d300c45f690d491af552c10e45fb8bf62ed2469cfd50aea3ec235fc6bf023122fe25d804d1ea522b635686b31b4d094638a825082030c2c080486783d255821cec39d004520462368810908311fc4d446e98ae21ba22ddc9350655136e26d80228b0b0b0448b8298850708242ff828283e708d40f993ed08cd15ee2e4861a875b14ec1048643075a16ea21bc2a1086e0a5a1bfc42300920e220a8c2bd072104060a881008243133401141018b0a21046ea8713267e1614090884102020dfc30b8df910ce365c2a584d121964a9c8da8ac10af5219e389933f0b0a0484080837f0c2e37e42a986871992219c1a0835126b22f9a433c9a3096632ea425c4b313a50dfe010837f0412048417b87b10f2a1c4c99f85f90412500c2c28df286ff16146f2410182020e7c0908713267e17e42c2837f0c2e2eec86d8de486ff21042c28dd50e264cfc2c2861b0b9604046cb8bbb166e008c2688205239d040619c8713267e0dfc389810090831c4c26a48339b36359c5578ce308f614f4266902e900f2abc08d8d668bd7295c5504121822a04840a8858527c216140a88d65022a1c4c2a9868702a216149918e8f0bd6201c6948dbd08fe4cac6f9480782a216146cb437f98660e1a1bac22700410af69f6891706fd05462c28021044e4814057d3ed122e02ba090c33b0e26154c3448a5f070e05441ba82bd1dae070400b81211e1a1d1a1bac71306ea0e021d7c3af004517f62fe80228fcf1e0c1c1468d8d1a3c1c259475f8dde15042c34063908213240d184bb011e018a36bc8fb1f5208dc7d3466b817e1d2c43845ad919600822bfc2d3175915de9f7834b26a608dc08344fb89a21d7a21ecd6b1ba50be642582f485531ad4476420b8236070e10482f91ece070c3d941e38412008202ac17100a9044e3218537202902ae7a5802080ab078c7524021967613ec5a086db00aa02ac3f380138042004c154811311d62cfa089c021022623e40084021962a0154595820b05522b9c9c88b230a5a1b7c0c1830f11ae234c359847f0a8a10f401087510f7204ca21ec2a904161bac573833716820d2c4198efa85530aa4183c959167d0aa651082a900aa2cac29c8013162a13c474e8e8f166e2c8c23f8577115a2cea154ca2100aa2cac0098ae709e23a3c5918b150a8a4d1c5a0420b8026082c59f82a92af22c8a154c0551656004c1058b3f162a151427e82a915f213c4183802308da117c2af92f6855313241548023060f082c59f80130b1a22fc5988e8f164601540558af915b21b845d8874f0bf61e7c1838a21067a12ec0d1839f011e19ac21e430784162cfc009858d117e01540558ad90dc22cac43b88150dae2c52154c0551656134458a420b95b2044c02a80ab0dc23bf4a7e8a67117d044e02a8bca8027015458489d304162cfc089930729fa219c0fe8af900262cc445f83ad0551082e02a8b0916560c1c5a086db04161ab431889d50c2e2c5459b8b3108f6132c2a5858f10b2201c9d4420b860e082c59b86150d6a2b9c5a084f90c5a1bdc58a834b0d5a01544e98b09165611ec2a5889b27de20ec0fe85ad2a022cc2105cae700aa2d0418389d316122cac354857f1662185c58a847b0a960d2c9f7883b113607f431d820a8aff2c245a085a715ce2be445f857e860f2c2458a802300aa2cac5a081e715f101565a0805515ce0c1c5918b1503ba2884299834b0aee51da194c6ad065123660d58a2e8cd319a452344cf899e540245ec645126522c646688b088170ee420541e7874e079a100c53f0401169629885a4910f1a7475b407385da01ca1ebc3d714591cd62ce897e8de71b9475846a38d4622f233dc67b1eae1bc437986ef279623a4146940d037a1b8ca9b41658186059238ec6a92a1d062601c818887cb2b7c1f246a5828a3d3a33bc6db0e6912760a5849c812f14f404b42018c8e) (q (ReplayFast.packedGroup 6 0x1a640668a3f0c1b2b5415a45dd8d363dac66082188aaf520434c830d0d36086476c88db171e29241a58f30894b1a6c34c890e856b1a6432f914b1f150ace6f4864f1be10a561a5847b05ea1eac3d993990c1a1f443e984a506de14f4099c34b0f721f4c444936502660db47ce9435056a037c2ab8484845b1d443768889056505462ec8150838b1b940e2811881fb08243548593044e0d2c2ee87db11060a5483786590cae03f411645dd86961aa42c78f091ca2222c2d887eb0bb903e637687b50ea222243dc86a90b1e4c94a1a82f5069639fc7ce8851141203e432c8657098608b2318c6e5038918ae37595148c4b08249cf460f8a7a293a1d5c25d04260eaa2dbc2e52375167e0a5929e8b2726a437395148b0b172c05541f98dbe07e20ccc8a303321fbc83845838b8605f22b4c28d002110be19d842f22510b2e15f82ca8acb019c6cb85158a2a4ae228fc54b0aed05660db8158856750d47ce844d06961f5c3da873306da0dbc179936501be06b4159411d89722fcc08e4519ab223b4ca4d4517900e20ca28ac721256d144e96285712309065e0cb88b489a70edc2cf437d89120df20bec69b02f90a562bb87db098626a2000c001052906260008188890b000443d443d8002553a21dc00109a510ae00093dc85670004159422d800208b2208c0010ea905660008158880f00043ab43fd800252da1f6c0010c490e6e00093ba871f02c44604363919a16121a8c2052a0d0d3e41f886909690c5e30c81d10c350a7e3e08512824b192409242899a6a341c67d89a31a390a162788100850321bc37b893c84f7191410685b684ef52cc08d941884cf13a4080423b93de320a0f3c6bf1969077608d82f883a313e408041c5866e50f20e0c26d04e646ca0ccc8a3180209bc8dd4197832e08f41249226832f257493e4163873617da07fc3390e2623c449d8685253e0e1c17080ff0c62142c836811f915e008a07fc71306720e041a0838705be0b8449d8917253e23c43448ec91a26008411d80ff050204540a68ed703821d1a07fd2050482197c7fd85db0e5e10f46cb89a31bf102b611d8020814f197c2bc408f8586022c4de4085a0da26c430f40839dbe0ff40114081811e30dc9f295d106761c5406184f51ade020c6d180230102371c2038d4f022a068c0ce808502ae3d8434d84111bde14543fc9124811f030c9f2833b1ade020408a819d02ae13d46d18023011e0c543e287fd1d9634c2047c3511c010216047845d0c7634c429d87fe810335bc9f284c92ba20cec0428c3705ea40b43d58dc7289602044e08e00810b35bc9f284c92ba20cec041902d1b8d020e0b88081833e149c27a93c680ff0ce414f407d8e2a44a40b1811e806f1924a9e89d6801b4f143194001800200dc1b4800c80ab08241834037925209c4000c1e7125200dc00088f4806f00dc0104043840a008201bc07f01060b4c102827680131ad4308891c8003282c4fa80090002390448d40098002021404187c70f9a3a3431c89eb1236278450280810106192449e81fd22a5000600489f5066a00dc4b28a05008600041f68085010622dc29f905d221e2782021c711139d00de00088a10db623ec45b8e1f0eee1bb2004c1e71251000650281e7000200dc0048118806f02040418037141624a448d83170d56269a01bc9cf1416152c4d34009806e157c021808500fe002484c80370749010e01b95872afa274c07f8964806f002419e94db00120cf4040807f010624a4053903106c640dc5058345123500260048081010a273c4948a0b1372145c2a387dd111e3e72004c0ad139e24a44b28a0b0012008c22f834b006d00264e78a0b125202040418055015a282c4b2809b00fa02140218b8313ea150c474863f2a8612344f585290c2a002201bc1970132026c04080850106450c8989137058600dc0218455038a15920cbccd91e2e5272053c0a7139d03fe0408085010627d44dc863f0a3102b604080850106273c4b28537014e02b44e189fd05b61462056c537125202044dc8593134d029e040808302e224a4505805592363a141a289a70f961fea01bc5370102021403f80831252282c4fa891b0c7e3a1421d87cf0f91002666c8393276d00060c181e7014e00240568081010a020c2b5871100020cf40cb943d01fe0a2c0ee912f032a430c8b5819900aa49142c583cd006e07447f0877d07d61d6c43a923a8333065c19e819883bb1c4413384d7083e160c27981dc84cf065c19e943d051602040418eb50a3e44b20eed3c7134903fea98833d032e03fc0ccc4e90de503fe388858700fe02140cc87a5067a065ca1e828920a20a1483a82690e221dd484387a5037e01fc042856b0306077482f90470692162c07f834f048603b47cc41dd8ad6060c042807f046e03fc8234199867a067c19e8197033205c426b841f284a1bca0ccc1990a3e3ad20ccd42f289a1efa0cbcea727961b8c37294e5147a10ac13340018e22021403f808300023a9ca418e3b1e26505ca7c85888003079c00040558e22251c1a4897c800326940cb805508d613cc388856b0306161c4ce8199032a00041fb8145267d00061e68485000202b4042807f208e28ec7cc419989e611ac4ce86ff03463ccc42980170e22161c0df83a8832f01542798711287a251c23485870332065c0df85690a3e249a0ccc71109e6) (ReplayFast.packedGroup 6 0xda4152801f0efa516403b800510561d9c03a83a513ae00cc01c82d701ee0f2401786bb0aaa415c14882ae85af4774149908a80ef073c16b8077200d0b5e38a93a501ee404a152c1cf0e2a0a9416b93a501ee3eea16bc0771f690a9638a83cd018609a419d818306d2001441583a513ae0b5c821829305220a2c8a89171054a459a16bc18304d20f34415836101ee0f2482486bb05220a2c8ab917722da0a9615282d680ef01dc44292cc8c570d2c453411d907e047229ac4af0a69187646881010c410ab638882ac874f008c1d38d328c331704181460d82362e2a2f7c8bb05a629622f1c8ef1b2d00460088a5c8bbb0044528439780220e5a2dac011152d157e00885b48aaf004494241af802206ba281c0111f851386008910a89bb00444ec44cd802225a2252c01121790de60088378893700445eb41058022041222fc011178111660088e48880f00443ae43a580223ada0fac01103e90e6e008912083ef00440fb429380220a4a0f7c01103dd0c5e00887008607004434b42e7a722004a11dc44d090908ae06f839a8363178c0fe81b10a05061694f82411fe9004e009830305ce0084687822b00460e9c2498303061606141e0823b1a1e08ac011846d2522117c6d7418586061c4c0c2833b10de0af490282271b7908ee18183db0309004e0098c828457004c18181d11905004e18180131b920d2c356818504760e94115871113a64dbc23c8317161e226c2c8849a845708ac18b889c84570d2c0c1856b09ee3ad45c8854305e64f6c40d9353098a041c06f8fcd0f1208aa1d2c23b0606004c6e4834b0d5a06142c7862b074a227427b8eb51722107c2a182f51136125c6a643a58b1e1c444e9936f08f20e9444d423b8026372407c8407002503e636d80f8802737240c283030026107c2af834b09e20da422c833706be08ec2c68daf08da250211dc1850606004c20f823a88b3061418181292afa13c40ce8ed7029e56e4460858d1b6d107e9b7869509e21c4456f8a611d6a0d244a5423b8cde1162009c4a51b9208ec20f8d4d1afa0e94a828577022a004a20fcdaf04770c0c1b481851d6a107c2a1823b26a512962528da91b92519422c8dc8894b37241818eb50a8611662bb8b1c883f269481d841f0f1910e61a587ae882f283c01043e3882e10e21e7c6db1d2e20d213bc337286506164ac8dc71b9206141e784f70e221ab41f1834b130a32e20c2c18504ee08ec6418dc91742287c010418592b20f3c0c287111b8d061600881850c763922208c2270ce5061613b8c8312b2371c0c28daa880f18f46e04185879e13dc50b8dc91536306c0108dbd0d5a0d0c7ac82270ce6061483743e384ee320a07cc0f904590f3e6e482771906008418bc3a50aed09de13b830392b2371a13bc10109ee09dc1738d7d01522a6a173c2851a9909de14289d303a2008c54a8d5904ee35d2138c41f2b0e0fea125c7810ed6101c2088061060505ce06f8015835a0e6a008c01109921bd400a858b08b2004200ac17304e2005434d869907ee547456a8f6c802309c41258011002a1a6c33e86790dfa1a6437d82e70c3200842fb80e11dd60b04102820905322ed2173c24b0d323e1434d8ad504e200447948f85002a19f433c85ef01c23bac1228020856b1de42034271802a3cdc09f814b028a259c00a8f37028a09c40b9c01500221bf437d82e702e60ad2173cf6300290ad600a8eed002a3cdc0a2814b0046256437e86990d3a068c15a82e7062e3acc71a8eeb031a1e64270431792b21a6c34c84dc85cf004472b8e5d04e6409215ac0230d321a745c687df1cd613345cc4271802a01e479b813f0296004437e86f50d3253dc72687e684973cdc0a580148447573c3a183e284430f3c01140959ac2022e08d8aaa802b1a6418380150116386c11e8efe802b386c045802104860054770408b80223c8200ac0110d361bf437d81e90582420c10c4011802a004434d86990c4200440458095168a389a045c67d0cf2088404585f28443004434d86990c3a3db204ac01100461a6c34e8759078201a47b680951c35022e0088758802b004434d86990fe5004600880150116009c0438e031e5d004615a8271044217e4173801104460b3c34c869d1b4635bc6fd82090d6611ec36e859104961e4439542238d321a6c6f7801184e25284008822285cf1a64183427184e2088c15a869b062d09c615a82e70d3619f433c86f50d3209c427a858728ea4212138c22304e21a6c34c8def0cfa19e42fb84590c9a1a744e986991bbe368c7008d6f0c821cea22cc6990d3a532a173c223056a1a6c33e867905760afc170c5f7062d088e17082bb0d321a6c37e86fb04aa088c15c42e185c21a6415a869b0c32232433e86790cca17da170c2bf0cf219f415a869b0d32421215ac959056a039c170869b0cfa19e437e86990df624ac2ab82b90be62b52170c0b9016a1a6c34c82e10bba137477042b58c66256417384a505be0ad430686652a390ad64ac84a505be1a6433f82b504665474229845708b2073c29183f51f0d0ad64ac867d0cf217cc15a42e78c66256434d86990cfe2b54a8e82e708a6115c22c81cf0a460fd47b442e78d321a6c56a951d0c66256417382df0cc918ce4ac86328c1b1a6c34c860c85cf1a6c33e86790d3238dc12b82e7094a28fc56a46339192520434d867d0cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb43ce85af059e092447b821b1f1d059e30587f308ba0e7c1fa85230cf6059c2a2843509ad059e30583e708ca1cac0d884b5022a19340b381710c7339f41b0416783620f9c25a860b02ce0eec1d98f1708ca19343958523003a18e47578bed066a264c20780648c9b3bc4028463989e611741cf826504021e7c5ee83b08a2b148c2d284090fca20541fa93010cf5059e305851502ce0fac3f9451588a2113c305845d073e12bc09480650a821b7c23285230e9e145426b4167823e17e422985f10192032c31c8167026d18e60a7860b07ce1fca28ac79f0b49099e104872e823f047c38784e5023e0ee456a411f84ce182c08f82670c1617e41f583e71e2e2f3c080866306ca18e46f28c951be20d2c11985148c73040478b8bcf06ca00845aa82330bfe27246fc834b1931182e1dc846c8c0b06c425a42678c0a0f9c1dc85f915aa0ba408a82670e22182c64a94f11be1182e13386390c16326231cc5f905d2045438882f5172237e4305c5ff00411816302871104ce569c2a184e5004237e42bb8c988687328c6d28c390686019a302c70f09cb16ec01043718d3a0dc42a28388879b14b4298850080e30f3403844df879a137a271c3cd09c50e861e684e480470e8401143d387a6008a2ddc60500451586305802287a30f4401143dd87ba008a1f0c3e100451346268802289fb13f4a22442189fa1082292c4fd0f7d004e29280128a4f149c00945298a52004a0b5c16b002505d60ba801288331064009455b8ab6004a2aec55d0025147628e801282ef05dc009417182e2004a246c48d0025123e24780128a6b1b8c00941318d5604c2295c3330b75124637f852a81a7034c5144487890e124220fd233083d0e561ca853486fb0edc1be41258dc604920b6c33702d908be423822e8003017c00041bd837a1582008c6e500210f9691983e48313036c0c444cf8dc24dea0ecc5970d521b6c0ec847d0fea2122215d22f002509ae29b84ce81830304259413386961f4c099836e838310ac0e0906904d641ca0e0c1c110391506291853f09e5120e2a084831df1150677c84c125cd13ee9748d968907276c26085db25c90fee8bc86cd23190f561fd83d5004512060f788d688c30ffc26d442ba366413c13691be87b70754610416d85de05b21aac4fb004505be0b7801280c7164431e86dd0cfe0f6c2a086390c9a1aac29b854b0cee39f45d8883b0caa194c08a8041264a080c1aa806309061204230842a87570cd432484eb069e3a441d5473b94e2004a397c9591bdd02064ac80808e5b2564456470d92b21c32395c9590f351c864ac87f08e1f25646fb470192b2278a37ec9590e591b064ac86c08df7256488a46f592b2218a1ecc95907b119064ac86408ceb256433a46f392b256ba373c95918750dce4ac83728d6725648a546a592b226d2287c9590a1d05864ac81608d4325649e8469d92b236ca232c95908c91a6e4ac896a8d3325644d5469792b2281a345c959140119fe4ac892c8cfb256449844df92b2137a271c95909c513964ac84e48cf725646d1467992b2304a337c9591b1519364ac8bda8c732564647463392b232822f3c95919f515a64ac8b7c8ac72564683454192b23172291c9591a6114064ac8d1c89e7256455a44d792b237ea267c959165911064ac8b42885f25645c6442392b22eba206c959178d0fd64ac8dde87b7256465243b192b238021d6c9591a690e264ac8da686e325646f1436992b22fea1b0c959186d0bfe4ac891e85c3256456d42d792b22bea165c95917310ace4ac8b16855f256456642a592b22c2a149c9591add0a26ad980cc84e32564ac7426592b22f0a11dd4ed12c619920f2cda1002507361598de48363121c00941a781be0aac11d409d887215c49f74093858208c49f6906280fb151c6ac4077943a2a1a03ace89002501be7b580bc80cb148c00940518f26004a01bc76f1495002e00f833b0dca1bc437786e300260144005829907060e1c1b88e0d10e651140ce81450ac5002e17e833b00a20194378868b1dda079442d86ef001606740a28381068207440a38601022a007c4e986e50ad23d0c6f7806f05120eb42f3400b8676014403282df0d161bc400f80371dda07949e586e30d161a0c37786e527f652141c0800b02960d5c1708270806f4efca3f86e3006e0534280830b0ad20fd2032c6f10dca337c9e5819e80a30cec03a86ef0dc61b9400f833b03060da41c18371275e10bc4398287288a014420681a70882108c2808463288651c40308f1104c9014637186e506761bbc1c1842f050e007c1c394690682014400986830de20e240a2819d02ae4f2ca42870f21060b2c2678f71229635ac032925b0d4101d6146867b033d01be73e8c06806f1b8c26b81cc806713cc080401f87b6030c0198037003e00fe0d882fe803f00dc01980c307821c541ed856b04d20cec0c183690fe618848c48f5f003e0e943be877b28b250dc037956b211a034c049803f006a477c352900880df3d7c7768293052240248ef806f24c900de01987150c92275c1d8850300fa3bb417e403389ea4f9403b83db039e030c0198065006e563c22e8d6f1bde37ec69880210a7608241d6809d1e0500de2fc839f006e01d2019c4f527ca00cc03bc54113ad00ce01980c307b6256403ac6411bdd00ce38a83cd018615ac134833b0306) (ReplayFast.packedGroup 6 0x55c039872f0e5a135c36f85910fea206498e8522805301cc3978337013200a4196824d09ae16440b6884902631b7c39687f5025b11fc33d4029826200a491c8f39022a04b20b6ca650a4504b6039872f013211943208523052614c45c94029868204c400f802900e60cdc34386910d2a0cbc126825b04ba0684a768a6b025a54e40b641a18d2a04c400f83371d5105b623284d70e5e1c3c35986b10e1a223441786fd0885026619b819f0262007c0148337013602640d0855b02da1574144416d8262007c014809b034202640b641a183ca004c24688e882db04c400f807308ca156c1d181a1076104c6039872f09ae1644098817107621ab4103834102da07dc294854308f2226a0b6c207068204c40b881d90c123094039872f0cea135c1d88405011a0d5c9e189350e1e106422a816d03ca1a1c34888e904374c342fb420783b201cc397867509ae04c40b883b1066e0cac34a8529002605b420285432a861c3a0ecc13102e20cdc38b8459040e0764196420780e61cbc33a813102e20ec419b81a103b30a2c0cf41a18682135c0b8833726ae1a5434486930a52004c20280c1109e4f0c16385f70e1d04c61fa83b100e61cbc26b859109ae14b42918409026219ea0b6c609066e14a400983571cf6115401785a32a76103a0b0c529080a4172039c073023b135c36e82710a46102429887530fba0ec4a3c867a81830cdc6a3832c80e701cc01484d704e20cdc37281710342443c2a187170aba156c7de819f0132033412d816d26ae0cb447486950d1238e41638529080a058c387807daa860ec2039c3370dca007c03981710342443c7df807d08aa14a434a848d091e0cac4f488e906ee026c21b407d8342007c0b88609184a3efc19b80cd0a5624d413b86950d260bbc176832d1f7a0a1c2948c411d0d01ce00f89df003e135c03e80730182016c23683d906e2148c20492ef09fa108408e80cb005e4fec0b1411d88ae13f2060c07d003e1c3c359865f19ea0a0a039c07d0d6e0cdc34491b70d0a1924343897b00e6030408e84b12acd01f600f83cd09ae09c419b81d90d121a7c8db8207043601f403981610a4601ac1d8840906821a7414f938280fb135c38786b300f9086e00f82070c9222e435b420789ae0f6428a852314ea0a4a0ecc21f10ca007c10f83d903b21c3c26b821b073e081a10dc3d908da135c2918293081229d4967821b11e613f210fc1d90e1e007c26b86492a02298c30982130842148c204822f043e5402141c46d07b2176430f84e525f907662ec86b3003e135c138807d8a460ec420481d900fa550a117c37125e1087e30988b90b3a007403593af0be5086e2048c4b259e13f422b8162840f148c20485a50fca20541d883f510160a4a0d0c171066e07dc0f28013011a1a441cc864911d227a40d085d483f70cdc0b8869526ae0cac16181190da2156c3328b1083ef05c429341c9820605ea0dec47b094d06963798541284104960de81a50326192409281fb112a0a4c23e84d703fa00cc38785970dbe1ac439387ab05ed06960e481930c9207ec27e801f03ee049442b81bd0672172c1fb822f1b0a064c3248887024a170c0fd81c9003e069435b817c824b064c38a812484030064015812e824b0ce488781250d6626ba0fdc535074907de0e781bc839306f42348d810e1e135c2cb8271017e064c0de840b0a86156c0b086b3102e0eb42f387710ac506f6387861f09ca06f20d2c0330cbe135c35984fd034a437a0dec1930c921acc32f8f8d07490696204852283271cbc23280210e1e00cc141416585960e246bb8678810313cc1b0904d0cf500ce0b280330ee61bea019c1150e2a55ac19d801f033a064c2c480e9037a00cc59c9316806704540c9801f0e2a0cecab5858901d24f940b3814b01423c7c00c808100661b3423b85550b5902060408193822a55ac0c9871501ce331405c80b706760d9c0ce4193822a0cec0ce819302ca55ac0d281c909ea055c00f8eed03ee155c00f863b21c2150c0fd855b19620a4a0fdc4d7126a09941b08351004107dea4194f91d56109c231862f09ad07260c9857d1349069608a81930afa26940b2833b022a067400f871506760e0c12b82cf02ae072426b81a50e0207dc29d8265222e0d820fbc42f040a0a920d2c4d704ca06941b041c9837e2f540b84193aad6072419d819d037e007c7998853002e0ea20b3c387062e039c14887d882cb04544a88db0823f17e408f80550d6a367c30585f900aa047c35a8d9f179e0594348947b0bd905960b3811f00aa05941f385f90d6a367c5e7917f05521bbc2fc86b5003a2dc4858868109ba0e6c0fb81fa82cf17e402a811f0d6a367c23641658bf2015408f86b51b3e0eec236405580aa0eec1df87f280ab01541dc89ad02ce00749d2820128aa114423880b702ca1c1c074821f098d059602a83b90402059ca2a845108e2264c4d681650a061bfc2fc811f00aa4e9434083b902ce08044eb847725fe1c544d6845d073e02dc1c184eb0b0e464c4d08e39022a17c4160874702ae148c132819309e508061868055077223449d283b702ce00742fc84eb24d655141b9925307c23f9202ac72f0fe601540b383eb0402081c23285410cda0ec2103c01f061a29b2100c0210a460fac397816708ba0e7c97f8265040e0804279860304a908062fc82010122)) (q (ReplayFast.packedGroup 6 0x941a38318801b044c0278125032601cc1dc81b100ea09c435984d7108e07f410a800d064e02243fb400d822a1c3c2cb807302260df4202800c80fb09c426b80730d620dc4050837d080a01f2050c27104d9013e089807304760ee402785f9003a02842738879112a1bfc230814507950286027811300e608ec1dc86b30cbe06bc951404f8d66197c11d80730e1e1ac408981a501421c542738879009e3c2a050c0730de60ee4050826d036201d4193819512d9028603983b9003612241be80a1014a02d405c91b5013212e427e906b00a1069612781a504b1073e0d88064834b01cc11d811303fa172435081af0066073c2ab81a4835f1c3c7048f89274e01cc11d86f302260ee4358826d0a6a06c403a86b7035d09b626b842106e2277c1e692f30c4e10241d6425980e608ec37981130e1e135c2cb8259081a0b2c2b4809f036220c433b842284b31c3c26b85970de61ac412c8635109221343f5879d0bbe09b4137804304f109be039811309ae1c3c11d86f3077209cc29191e108662092136c4d70de618d4426879d20b243ac83d8237060d096684b826f23cd095e2b38bd50855093e039823b0de6044c1dc870f09ae197c359859704ae1c842e991f10d22093c25c85411f4232ac132826f2139095e9d3825924fe095c54e841d085a148a12cd2d504b2107497a8523085a109478f92fc84b301cc06580b90192389492482591e3e1c8c216909d04da15a212cc4ef07a908ee32f86b30e1e139430f92ec83271c3c272861f08da0f64970411387621b6c0c9872f07ea0084089852284370a940d881ee810b06c404241cf89ce1d7a0dec0c7272905fea5e802482674d240d0410fa1ba135a039c17f026609a414985230a7609c41d886db021e01cc00f836107ea136433d417f8526148c29d8271025b0ec436d812d04c904ce0bf81330a8209c437d8e7d03f60d820bfc27102660a4c27984d70dba09940218ece82ef0d1436d86ed0f6a1f2c35c4133830609c40bb80990ad6135c36e868b052618cc1d885230cf614ec3a8813282ef0a4c35281770c66105c13241778d4a0d8413885230a7639f408a8ba5099d058e08d81bc82c302641388638828706c4277860509660ecc042c2f7064d00fe0bf85288053420c0f488a4804b07ec01f835b066a05d419684d70192050c12680b50a560bb434986890d2a009401485410a521014042905d0e5d021692b8084821f09c41a8403f83f600a401f80b701960b7c1ac825b0cd20a5c34a93eb0036107403282950acd00fe0b0810f02c607ec26b86e513ae0a5410d81770a5201941928e390ab60a5c06680e9131e073c3f98621007e0f0491e417783f61c54014840504760cbc14b817704b20c7c2c4423b83f61b944eb84d70e5e00cc1268e111ce6212210dc161021e07ec37289d703260cd401486870d22086c1ab8521223a4d5a10dc1fb02c2043c0b182950e2a086c76e946b0f06114c2c4421b852a1b944eb81930e2a0cd410d80cd047614749ab82c1162108ee2938589064a111a10dc6910d0e00a405c855b0a4e0c9414b821b27d5058e0fd86e513ae064c38a8cc10ab6162411d8469089e18848078064821f07ec37289d703261a543448693021e33042af855b00ca0d5c2fb410f8d121a540fd86e513ae064c014839b052a043c193852906ae058a14ac7152685058601481fb052a1a2434983b10d4209c417786e50d2a0e6c1bb838302c20d9c066438384e21a4c34486951982157c1bb83678a8201942a1887106cd0dde39784d70a8210141ab85f70d663dda193c5291cf6004a0b0c1fb1dba1a8426b86930d121a5401483350dca09c4177872f02c222941c1810f0a52004c20285432a86138438741618d2a00a42a0824d064e05821b3c6a30d66189a177c02905de0d462a086fb26f90bbe34982ed05de26c432484d310be2fb214ac0290a820cd41d886db09ae13cc1fa82950e5e1924138874f1cea1f344448ed50e1e540433d83d906a90a5601485410db6135c31e9015004107ee0fd846500521504397863301f20ec20fdc29500520cd437284d70526443c0fd8716852b0ec4249802909e61bec3458633280e0a5433d431182e2004a186c6ad20dd0bde081817f128a3aba152c02b05da4d7c0f587ad02f50a7e8e083dd1f810a2e1ee8ff485133e5c1ee9090850f44f41ee8fac8507032c1cd866a84ff415418883dd20a509de62d863f193908be287869a843f0994291853f0de61a84a10827f00660dca103c02104ca1cac37995910f6a53bc1d841fb8cf618cc1d886970a8207ec1a583ab036209c4a3b41fb89e6150431983b10dba0d8408b82710dd907de9ed8440825b39e401040e781ce010c03940e780e61bd4073812d033b14c4291412d81ce1b7c0968115284104b60738337033a055c26b8523025a14420ecc08d0a51075e0eb83b0834306842c341d78052075c32580e683af148c39786db00e614c4aa38a1483430d245ea416d8362014429484b30ab6562a073c171013205b419b8029034207dc2948695033e0cac9ab88230746039c0728e3900521b443728557005207ec3598373060e075c8e441a181321b942ab833700520684009819f1f7a38cc4e380c0834302640b6848d083905b63728557066e03242ad80130d2a3aa204cc029023101ce1328029805205c4096802902e2) (q (ReplayFast.packedGroup 6 0x1ebc3ea81fd0f7624f49bc8d64801700341858021001a02bc00581850ee6274c019810109920e446cb81192a063562057c033015d0466005818502321eac3d993130fa23af40938d710666152c58d8c0482330bd4005c00d02a2046419c803300161c4c15e818b87222ab20a8c11b02320ce4093c00d006606146b2871302a10466006818500661c4c0c581190236069419982bd0722359208cc00d0ee6049c0c289d3001604645198a8708f6402c55841a5801a06143b989d3001652c4aeb8bb083170614102860d001628ca093c03300162ab2019c00d001606149aa83f9127617e401080330ee6274c6ac8aa51b9e38a41054033801a00cc49d85f907f24d5409381850ad6274c01095051b22059e71481c2824f00340c2856b13a600841fc8d711ac21b6c0c54033801a24ec2fc83f926aa061401989d30016008409386db02ce35840c5c209118a4cb20b3c00d0232061401989d30202132408d847b155638a49c98ab0824f002c0c28d7102362ada08cc1851526046c6a040ff831630aa056c5430a8e0c4203fc6a90d56365a00fce292a35002e0d2801f08da002a00fc7730019002e006800b034a061400f83c10b9603fc08c401f801a0cec3898387001606942868a528017003408c833b0e26002c0b381190372069400f846d030a02b403f83c114a502b60068119030a040419d8713070206e409381a5003e11b400582c1064202b4361849b14a506e6006833b034a04040a38eed0345046600687730232003419d87130371049e00680170e260cec1c0812716ba05320ddc209039906be7a693fa834b0744006419d846648120cac561113d064e2a8854715190616142800c82ff28c45d641778e46073a0b7c16f07be0f44803416fa0260f4c966416582e20ada0b0cc6b18ee132c5704131801a1ad43089338825b08cc11880c70e350496006806d27f60a04459411d8a96365a08bd2ad1ffa28d495941139fe6472c121924a81cf153c3a240c3830a4812060c00d0c6211b2046c9c50bfe2422040c00d04320404172827480fb1b7c63b8c8715c2210464440758a8e3212039c00d0b1a11b2031c00d0202250460884d1253501560a2839c808705140414025801a1c444a389ad034100360068633008615040128073023a044a021c043001a07ec1b083b104e21b6c43b944b0ea2222403983452a42055c0314025801a010c1d881fb00e60094046867d0d3208bc34d8fbf05fe135c0e7863f23350096012804300e604b41dc8847107e2db2021c05500ea081c13284f30086087a03ac07d010201cc01281b1014a039c0b7881300ea1bfc2ea83b924721bcc1ec872b024901d603e80e702d6055c06086f3022e01d408a80c302c101d6039807503465704039958b0ace073a08bc07300fa044e0d8923881cf01f40408073004a06c4028832709a61bfc4cb82dd2369030603981b1001a039c39d81710a5226748548e33016e0302040d3a70101030e0b2817e810301cc03e81b1018602040b781e503362174ad491b4810301cc012807d018601d42e680e70b960ee430281b12a9607f4052800d00620dcc172808103d20f941ec846d24ee47ec928824102963faa061c12900e5029604481d88103110415780c305c101f6379819d0cf601f42a883b080fb1b7c43b881509ae39542914063813219ea012c11702261194012826700f9009608b872f00e6020409881d7001a009419e84d700c611940898441014a05da0b2ce7d03aa0d1436041318e5e158c321800d022e044c0408025067a31dc1c485630cde14dc0bb411780e602040eb80250252249491c84eb1e72084450681bb0222053c9d28d80822702040eb8360821f14dc1e740c380e60bcc3d59313068a434450781570566026635593830a8615440284081801a00940fd854108ca015427983610e5e1b9c376874d26e6045c0fb405b91d622fa02ac00d0c65013e34a87ad104e4d5a012c255001b016c039804f036214d4006805513ae020401284eb0965009603981b113e221f446b80248103013c039800d00b601540d884e720660ecc748816d011205d40128b7117da07ac955835904a10156006807300b6140c027871509d651541a4855d00aa27e412b864a80ab01cc006805b009e263c0d884eb0966264c294850300aa030c38a80a326860c9432585cd0b8e31b4132405b81021b9c006803304ca016c0108541040a1bcca10408180e6013c0d88535001a00cc4eb84d70e5e01cc01094c504121fcc4499554809f0034019867b009e007c04c83b10aa2020204cc00d009e135c00f867b0dca275c39785910762150429181311032043a027c265009e148a02dc07301860032027c00d0066191c29886df26f9003609680730326026400684d704e2013c02d872f0b220f343738112809f135c1e683710dce1bb443b804f0f962054204957302c9064e03981b1025a55440968099028601ca0bfcc210a6e0da2096c72b01320f641fa8361076219ec26889b2822704c43a6409984e21a8426b81130132150437688770f6a20541d8867b025a4374291412d8d2e05fa092c3b10cf60d541fa41138de602642a0812c814b09ac16b40a189de12244f28ed10c0d01f63958bb0809f0eb42b1850109b20da2006c65f0226013c092819300e60ee4423864906721c3c359807d0a6a01d4887800d0e72) (ReplayFast.packedGroup 6 0x20dc006434d869a00321d4c00b12f10e9e0058a22874b002c46843a1801623221ccc00b11fd0e5e00589088727002ca404045808a00321c4cb6300190e1e0059556870721bc006438180164a3a05ec00b01790646005819086fb002c482437b80161cc21bbc00b0e3d0dce00587e285d30ba400643718b1a00321b4d03b00190d9e5c0800c86cb002c3db400f801e00321b0cee500190d7e00589c486bb002c347435b801626ea1acc00b10410d5e00588de86ab002c49c4351927a00321a7cd9f00190d1e0058c10868b251c006433f80162ea219dce6900190ce6477800c86674dbc00643218956003218fc00b1d510c66abe800c8623002c50d430ba9120032183d3cd00190bfea1e800c85ef284c00642ef80161982175ceb500190b9674c800c85c3002c5aa42df8da6003216ed36d00190b6e367800c85af194400642cb80160cfa15ec4f900190ace27b800c855f4cfc00642ad8c5a0032152c6c900190a7e388800c853b1b14006429b8d86003214ac6b500190a4e276800c850b002c52a4283801631aa13cc00b18b509ce0058a5884e3002c1af426f80163252136c00b06b909ae0058c9c84d3002c64c42678c220032132c6150019098600582e484b3185c00642578d9a003212ac62900190946311800c8493154c006423b80162d6a10bc00b1919082e0058ca283db1b1c00641e98d9600320dac4e9001901a60058bd880bb051494c4005801a01a400284f9080100e600589f6800b07a486b81ed253204ec90b800d0c2a185c94c86c5000a017448b90270bd20de49f68233238243dc7509279054600e40da80710e6e0fb4705844d24e2146c93a420780160b9410c91c083db003400580210c2a07b41138c9883db00340f480210472185411388831bf107a611d90d703d207b4010800d0b1a4a64813800500d2092491186c5090e13720f6c1e921ae0084124824323da469c006861525321b14002837900d2121a0f4d0d703d207b402b8207004200340178249048647b430b83c8840f00340f480210492090c8f68207234d07b6006806909f2020a0f4d0d70042003494c82cf000a092412881e924461b149fc81ed041507a600681e9204e52bc32485c5119a1ad40be8105067a085c4b04251a53201a4128814908050946006929900d21b34041409b867a068c18b809b05d5093e2f1800c848315442a28de0847b003442180b7009a1da41198611116508ee11e8020845f4edc00640338066356410fc9a5001908560808a8683c71b6c43b938906964de41164033801600cc2b589d318d60d2c2548d40813b04045404033801631ac04e803303c63582019c00b18d60d2c01085770ae200ca109c00b17bd08460058c768417172c1cb42078c2a08c20fdc0710e82138a0fbc00d0d86170408241d19bc239bc23681d1097a052c79f41d18042002c4e984c91bc239bc2368d711a663694651837b074e11ec55b936110061ed40e88f3d05b63cb20e8c00d0d9656449ed8bc523a237c20d2c1d11bc239bc2368f7b034a07664ef803e83a337842688da4834b39bc7bd92f7190a00fa0c2c00d001613c419a864903220d3c00c821303090206040803e832f16ec6fc4081801a13a40124053866a12d425d86950912122c43e83c5117e014c0d1814f009e3b5c5ae825b04c100fe0068535036202940d28081038606e430284b31d22048c03c803f032e1ad485884070902117c3408393039e14a41418011146e1c4443581190c3a0a5a0cbc00d0362069404081c30372181403c803f0966008430d8197267e55640a2805503e61aec46589f908d9065e00681a50102070c010871110b629ec80a8df082eb00bc0eb403f8362069404081c30372181403c84b30246556c01f40f780160bd47b39399192e271443f40798372008403c81d10286002c0d88e910c0a048c25983b303b2029405081db04d2124c187833504ba23a40ba81d706ca2ea415182c72b160a740e786f7146e15ac07b8401032e047c1d0880f2856527c2d541d9801606c405280a10196050c19a8bed04ba1f8a0ebcbed04ba119a0bbc0c90172032c228817683a306c474884b3001606c405280a10766050c1938bed04ba119c0ba8b8e80f3003400581b1014a0284259860507e20a6c03c8145267e188c37b86f90d1223ac4649481171e104c23381428387003427881b1014a0d3c042c1b109660edc74886050c92084c0428185866a26da040c00b001a06c40528535004202042c6865d05ca13c430284b31d22048c1db8031030a23040a293a502a246d48b78de0830b0034278858d249e3fa4006926907c249b42e586c503ea1c62040c1a5010203460d881b90966253c3028a49043206bc0e1813b0016086452484930cba0b940c2904b21da3f04068803500e21cf43b184e3074213042b589fb1de247120e1c145035f002c32e85b6810300340d881b9096618145248219010223040a293a50b3245348e78de1236a1ba2040c1b9036212cc43e8021038606bc04041c380160864524865d05ca0a7c0c241b989e200320d2c00d03624dba0c2c00b0432292432e82e5238502860508b6c82a300342748711004a13540a28604824f003427884b3004a06c208cc2ad001904066a080af1ae2002c63593811ab102be6b880210016003463585070aed00ce005800d18d614645c5864906de)))) (q (q (ReplayFast.packedGroup 6 0x8842ba8341005600640118d590d7e04bc09f8171029208f486941719ab204fc0a482fb217505260d580d302364dac839949511b104feaef91048213439c17d915a8003017407690d700024b74011c12109a23562000c03d031a06ac02e80eb01da076c08495df220e4dac07a80012816008c3be88d924c504260d582230602444487b898906d60a0a031c1092565003602e8063027e03bc01380ed068a0032084d2b104424ab2006c0b7017202d41368567081225041ab898925ba4b8c2b9800c80c7017407680b9016a00ac09b821f0ace018a077c02700ba03b4aef83d481830a0c08d8284810738740104027816a017401380b901da0d142b381cf0362562c259407f8aca0d741a3848325d1009e03f812900fe045405c802f00ba03b400c802700560d1405a8be90dbe05ec09c81df028a018c4748cc326f9018e9d88063081101fe02e808301da039425a80b51ff2209c414834503be009c1d880190dbe0cfc0d2807f03260214084817507f220ea042ccc30dda1d443da88890e1653d455895912055020e43e805d01da0d1405a86df01ca03ac01584b309761a1c08a814504920bdc37c88eb1632020c292819f03be4df2041c0eb01ca03ba02ec085005e009c00c833f03ae2fb405a805d038a1afc15b86f702e1017600c8027005601747278149067e021401781d7010607045f686e5016a030414f81a103620c0c14e83cc80bb017430d814881e300bc013801903ae192c0e240e9853e161a060c46d01e1020e0a4805d0c36021405a802b004e006472795df010603a414380c10baa11b40f790a902e306840b841efabbe0064013802b1c9e03042ea80850292020c143846d0b0e1bfc0e08019005e008419f8b4f17c207c4008829d1e95030604281492bbe020c14385c901820bc419f802f0032009c04281eb016a161c0a486e50662365414481ee85e3577c4084289853a4692143c29f08d9070604280270032098419f81748293017405b84db016a577c1ce846d053e161c1ce846d07f6136c08f836104662932077c8eb005e00640138bed016a02dc015831f06e6098c0bd408580ba021405c80b70cce0e7407793b1016a00ac09b8233038205242b3856513ce0e5a0e0c08510fa136a042c085016a02e40158149038204dc2b3814f0812010c08a84050ae608e20e0c08508da052605a802f053e05240d081b1141a0c9a0a4c149016a02dc13680ef0772577c08b839706ae0d6c01b8a7524c20b4c1664149abbe020a042c61b00bb0cfc0a4805d04ce00bc0138019010a075c325408580ba099c0178019078a0a540a486f7049202e4041846d0b0e02140888491005600644cf83c1024e04ba042c05d04ce00bc00c83c5010603bc19f811702921bc414a81f503de02120a4c14900ba099c05a81c111660e5448c814e8383052402e8295017202d405b802b0032020c07780e9038223ac37c833d066a0924853817904da0f0408b812f03620d1c1b281a117aa090469e84d106ed070604180e901de052402e8267016e0cfc08b8287072e0d6c0e0821904e90706160806d03810a1e19f8695004e00ac00c874b016e00bc76e830b05820dcc19890630df236542c3846c84733edc1ee800c840f081c8498187227d081e1448187050d0526013802b00321d2c14a80b9016e00bc19f94d903ea199418540c5822e021613a839680bb0a54013802b00321d2c05c80b70cca17b202bce6f1bc1010e96f901107ba4b8a019c3972505001610f802121ae4a640a48005028a0e742fc840500860e7c019863b0b8e0bd43d88795018a373a019d0d70086015c2029299000a05140a4805d073a0a7401084bd0066099c1ca8973083202140378459080e0bc4138837703ea483c7ff823923a902163bf82070afe085a019c0052532435c0a281490086015c202805d073a0a7409d84bd0066186c0948123095e17041db83170b6a02144ef840913a22fb2204c27106ee019c6c44085814a00c45f680850595010e86b92990292010a202c40b080a001431b8408880b1024002929921ae05140a4839d080a4a6414e90d7028a12f4257841923c6435c257800509a2084494c829d00420514206841d0486499a20ec4bd1f723fac11b836b1faa12947ff440da1ae12bc00284d104224a6414e80210276051425e82cf0abe10347d188d305ea0bec440440d8472485a204d299000a435c0a28149073a0a7401084bd202e10349698409095e10648f48243047249cc2af921e8833172c26e440da532435c0a4839f0809102e002929921ae05140a4839d0042124c4c49017010610264ff91e9048608e4939921f0e06245c13388b2880b010c94c440386ae38a41af4033800a00cc96e812113123622019c0331ae1017600290d7253207a4152805525310016002900d00ba435a0b0c5a9052d002e005816087f7002c6a3408d8016023203ec00b00f909de0058276801b0fec00642e380160b8a1fcc00b0ed90d0e005834287eb002c2f7406f801601ba01bc00b006d0f9e20f800c87cb18c400641c5838a00321f0c99900190026004800c85030a0400642cd80160b321efc00b1edd0f6650b800c85530aa400643d380161e321e8c00b0cb90f3e48e800c879b166400643cb94d200321e0c00b16990efe0058b8e87771cd400643b9944a00321d8c73f00190eb600589808757) (q (ReplayFast.packedGroup 6 0x4a6451889d3001613246828cf9003e348c00d804385920c1a013c00b0372274c264813108da4a645188d051a4633e400fce2903664f6a00dc28100da04c2009c00b057a006c00983cd08da4a6400f920527da245c46680930042044c01383768037002c0dc83cd00260af40a3801b016e03b41199299240a007e00f8021044e34a200fca3101f6008200dceed0336230403d801b003e03242a78c2f02d205ac60484310089007e03d80491182142c77691af003e011c0658043067a068a021c26308da4a64021819916f5011e0cd8089019a11d494c81a3067a0cdc0218b7b03320b0c022c0372505007e04d82608027002c0dc8013003e0a541c1859d050204c437b86ef01c205f40a6401f842a002c1e68021008a481407d801f028e062c08d90af03965414108401f808a0f340098021006a0bf40a6800b01860a6c02381f7020a294c2df8387003d011e430898d1e960e1c5294045806a08c41008044803f002c4678f4b0536160a009c3cd13a6004c01a804b0042007c1418101013a2a0c54595150db603f200fc00b09920174a82801f008d01766cb805d0b76059c6c9405d842210446cb404b806a004c1e68115008a008490282271b2e17ac28b854b0aee0302022c233046202dc00c90b6806b0af4005401380160af4010800b079a004c0f680450ac200d42cf9404808b274c00584c9013a022c02280471be236449c0826e80270a541e689d30016132412a85f904ca004c0108035013a011ca828d90808f540c6c14045951e541454f403593a6059c10a401380420a5412a8265012a002c1e689d309920854714811b00ee20e4401400b8016021c00982db04b2086401091cd040a17ea009c00b04c200d2005c045010e004c025800b01920e8409b80211e96233c12c89148017011c00580830026011406780db0cbe03ca005c08300963b5c00980d7010e033c022805d066a570c195832d0d2a1a24176810b058a09441a6813702aa096494d8393014213747a594f500160d2c945408380963b5c009837b067e51cc138808f065d012e0098152808f004c1c991a48027021c067804500960e4c1d080eb077e104c009804708ce1a24176824904a20eb412c9574808f481408492828027012c075808707420e4c20983bf06b2033c1aa83df008a0174023828f0522020c95482eb01ca04e48538ed7026e4324196802b00260fdc1f88709096e127c6ac83572b79004e02e85791b2e0d7491f801281cb012c1c983a106b20a3c148808301d6104c1df80cf06aa01140728c3304a2008c344846681cb021c025828d06ce011c1ac828f0522020c175805d01de3a4a041c1bd053e1af41a6404b806a0a7c043804b07ee162a025c04b008a020a025c04b05b600d2025c04b010e09641f8821d01ea1bdc37c829f11d60394043825900ba4fac077c31913a603ba07ac08707ee0fc42c580f482130d74113839681eb0924343884b010e096402e80ef90b603ba043c3cd01e9011608482c1025e021c14a80450492219c4524087821204bc160808704624fb4466892f003222940ba82af01e6493c8e69283048608247fa835f027f096477640f3a9ea03ca097c393074242aa084c2c111620a5402282490dee1be415c802881e70e5c94540ef80421b6c80a81e304dd010e518817f0086085c01082d32499029e1d080f280bb017405381090042245c90280e3844e37e202ed29b014e01741d2929880bb029c110805d11864a32053c0a7019f0a5416b826504920a7c07a40a79bf2038c15782510dee1a1406785d1119a029a067c0e3055e1be437b8021019e0d8c1c840e381de493c07182c7019608c401794d9119a0b2411a802107a22294458812f04b24a840e694a92a2904be00c80b70042186c03d884723a227b414594412531038e11980ee81b748149998ff4819f086452481ae80e334ac699864f1a5100d607a8109249e038c94c8ef1179e3c5c94e8663254212b415580db252e3364391907f019e03b444b8ff522f200d40d6807081b704245e786632542036c94f898b0339036e778929d02122f3c33192a10556036a084c26505ad036e22483f707d2225c7fa928d01b604240d69178821300ec038c3ed0e6e01c2071d29b01c615d48bc40e381ea008492780e31bc2362410b89cb05a204242228559056a094a084c2171bc215dc01040f5a53603d4776846d2532042446080b922f241fc2ba8d1b0852562c94b4109a53611b494c8221251903d694d828b08da4a62079c0eb0a1a3bb41d640ef87220082069c54301d101fe6f089891ae1018e1a5821680bb0a2c94d404394ea28c46ac403d801a010c1208346804f28c401b402384e201fa006d2b125660f747fe400180ba03b4031918b00ba03b4013800d01de018c86b8109007a006405b80b50e360d1418780cf03b600040c68023257a544c8888ef5248e07ac70691e9228a1d240794023821201740768027001a03bc03190d7031a00f405a871b068a008c88381a901ea573c069876113122432084c05d01da018c072909080c702d438d806281df00ac02e80ed00320d14097833f0d7d018e077805d01da042419f80628213009caef40ef80ba03bc013813f231a08848c3823d021104fe015802700320174006834101da0d1435f812f01de0394075813f01d6039484990d924d206341b58272827f) (ReplayFast.packedGroup 6 0x1dc03e815b02ba057c6f0855101324b048c192bf11124e6417982f500820e343b2407da27244ec18a84bf09824ddc3e240779dae019a02dc11900a218140ab811500b5005e4ef8c210a8601dc355938311124e6417a8115002d01de37081d880b725041ed40238066016c37b86f903220284017801906e2006c041829f00ee029c03e803907263c540eb89190ace10041ac82bf0be2008a03ec0a700b61bdc37c8191014200641b8801b01060a7c03b88eb24f64fac23981830c020ccc094884502ae3b5c23c869503623ba442d85050cbe112c01186bf04ba1e1450182a30156008403e84a3016e0d4c6c4407d81060a7c03b80c100fa0d4c05c84fa81830a7c03b823f00fa02e49108575244902e603b85730ae24b7203ecde11b1201f42a88576816f037c87984a31a36121429890e903f102ae041829f00ee00848b980ab01f608fc25140ab8cbe0a7c03b916322be45748b0856f14b5029e02d86f70df20644050802f003201dc05c80c906f60e840eb88eb141a18049f5405b850e1bdc37c80330322020c03b839d0016029c776805a814700846c8809d841239441a5800727b608242bb87ab0872220c2269389035a0aac06f9365049608fca62865a800f001c060409b8b720bca030c0cb10b1005e0dc8604800f001c11380610186005c2c786570cb21aa436d834b014639fc05b80ab0fa62164261809a800f005c32c86db01820d2c9b2809d0ce60c343dc87bb0bfe4e643ea82f306da16c40c78006819711ec10840c3802e1b6ca748645041a1ec43d593730f2a4e2435388bd1d7e11e41cf85db0bfa4d943a68495232e0a0a00bc0170183193c13540178696105c32786570cb21764010822704d60d2c2bb8e2f061a1ee43dd81ad27321f0c3ea82f306da07f40ff8189048a073416a82cf0aee0d2c18681ad0ce6005c32480c1061e07cc19a89f305320a841fe93e7038e030c19286d7027e449a061cfd1027e484a060c9f31862446c18940ab86de02ac1b640b7903602ac9a9409b84220d2c32b86590d52026c05b85ff0bb60c1446380a2816f08441ba809c815706a411540a38e661eec44887d527060dbc0b9836c813b163c1a586a9060a1ef43d385e08137163ca74827b0f56176ca5f40559bca35246f9400b80aa002a04ac3c10015024e24e800a811f04ec005408b828a002a043c14b0015020e152800a81030a74005407b84ae002a03bc1e9001500560808a2680270a0c0098b8a800f163c03b8203041e037c03d820d06961ab436d801500c2001c18482f90db21ee43de864f0fc221643d382d901aa17843d087a90e5216c42d985fd082a1de407c856d092e13fc392825307c5005606f801500ed01ee0d686ad0db611342a694351112222c9cc88590f760bd473f843b0efa3f3203bc58f06961ab49f78f9d020e131444d881b040608341078889045206a406f939905ea10ec3d1406d84122aaa02fc43927de1f6c7288883035a017c0d3405d853e18aa025c2b308c10126010829f0dbe4f6c5c88080808f06e41a28349004a11c40d880a50002426a022c00b03720fc422d4033837200840228e3f03621b7c1f380330476085c29683811cf100ce02283e7004200cc0238bad040a220c6f04047808a008401981b91c7e06c40238b970a8a4d4c5e24047808a008401981b91c7e06c429686df040a39e44419344808b008402280470092004c10285191106072c55b404984e6082cac885390db64dcc1c0874c808f01140108047042e564414f87b10f2a012416f837104d225dc13740498042011402395910f621e7c0c08795042e0a7c139820503720984051815104f20e04093853f01220e7c13e843f032a093422e826f073a172c13f4047808a004c01082052b22220c3d88ab7030216bc6994045804228cc5cb823b03722f142bb93810a8603a45d64033802600cc1f38bac806706e471f81b10732004c2a285771789005e0098017175a00b6159802981a615da00bc5770a960e62009c2d30041002e022800b057a005c01980470c3600a400985850059004e00582bd008a00cc023861b00520a6c00982fd002e0acc2a790a7026e042c18185c30155011e00b804501860082019c01700160acc0dc82bd008a004c09880330be253b487f813725320f1c0b740338016004c15982bd008a00cc09b854f005a002c15e8013006604dc02283930372005c4ff80aa80670114023800b0372005c15e81310566004c76b802b02160f1c48a802d11520e1c4df8f4b0065011e00b800b057a04c415981b9008a004c5ae83c7008e22a4016404785de004a016c00b057a294a00bc013002e0b1c177401780160acc0dc82bd008a004c0238295002e179406b802d214e031c2a7812514a500b61cd8303018e28aa00bc00b002604f415982bd008a005c07383ae802f004c0058047052a095437c86ef03720af40158017005a042c0868805060616741e3928d08064a0a023c12d0025011600981410015010e5188278806b0cd418f402980160bf4159801307260e1c09b90a702160ebc529829b0c31009e36d8d9104222e5c322822c803f09bc5558d91270237c2009c00b057a004a00dc6f90dee0b0401482bb29420b8a009c02700260f34010801f0036010c098401f801606e46ac89d30992373c00f8d88804f008401a8013079a11b4013800b0372))) (q (ReplayFast.packedGroup 6 0x34cc00082f30f6a2444057403d841637e45088bc48077274c9a28e79178900d600082bd05660742019c0df06961ee44448e7f26ca50d47ce81a9054e11340ac86d5090900c61a582f50ce61eac9cc931327121f4ca1a8f9d1cfe0db41b78007089a0aac0db80df087a092c614865a805700046b8402582ca09ca011c0230421005e00b82cc804736945cb824f000e0ca200bc34b1c25004613c864304dd00160008215042202a413940038e0a0e9a000c0230002000c14a8004800700040128119036a0044259811f069e1a2474882dd00460d24074800307c2005c42a802b08d600cc037833511622dc47ed865f04be06840fe803b0062001c02a4031800204640da80110966047c976402b804a005c00082e9036a0044259802b10fa3812015c02500560004174808f023206d400884b3023e03a401892ed125e38e45264031804a00440da8e910232000401183e110aa0ba40458033298653d2015c3a50231009600880250372022c25a4025804a00040dc846d0739009600082930802004414984b3076612d47488025000600ac05f80c906f6079c0e480010526008c15680c90d1200c4001402b80560a4c0118001055a1a240018f17006300d4019402b80220a4c25983b3096a3a441b880250006022408180311e2e11cc0bd833f01e100960008025039e00ac14983ff076652e4200402b804a073c008802b007a00fc0dc84b2807f01ccaad403d802212e403983aa8057000401e4025800200940bb803d00020a4c20040258056009201ec1b9073900ae00183350065009601180030002103c3448004802300040118687000b06e4156400180f60014022808b00020e3c25d400580f6005c04080030dca0014019806f066a028400c802b02ea09745ae8ba30436013c1f9833f00720582002c0170046001402386bb0021001603d8017006601bc001802300a604a408a84590c7611b40d2803d000a010c00f832301f1004603d80170c3600cc03780030046014c09490b101020094ad389f910d605b40088296807b01ec00b803300de000c01180530252045422c863b0bf211b40d280050db60e146e7937d298a1e3a00bc0030dca008c01991d1030900360218216800306e404588bf09760004460400b88a22f52001c003001600342b589df03620ccc0a1400d80160a4c0018271001a00f44a0801707e601d40d8403d801a002c149800304e20d1c2a2854b0c0a023c1a1403b80f20342006c00b0526008c16f8371000609c401d81b10c0a12cc08a839f001a0d7c1ae808d008100ee005802305be0dc40018271001a0d1c1af835d08fe164c1cb400d852615ac24989412582460c006900301b2005c1f484bb255e023c01d806703f5005e4a08023055a005c343811f09650036149802307ee0fac5df82ac801706e4011800d055a1a1c25a800b0046003415686870966000c2b582710106047c00b834709a24b9200bc51325850036001856b04e200f400689df1282005c049814f0a9e246200bc017000615ac01e8271001a277c4a0841b07a6020403985dc801b000c2b582710c0a022c236800c807b005c1cf80810bf2000c2b5834709a200f429a81b1014a18142668115011610641cb812902463b441b2800103ea3e5401f80830f1600141038238807f15241678605022a000c02881d302f2152c71b81c3007e19c407b403d80060d1c00b856b13be1514024803d118202c400088be807b000c1a385450ad6277c00b804904e2053c48c80b5019211bc01e404980060d1c2688f830102023c04584af203a10641cb81d323de157c1218352802f000c2b58271096612ec0d8808b13be045c1a384d10a8a4b8a001c02300060ddc0da811901d2150c00b807d022a016c03884b307ce11e40d883651c8a01dc1ec835f009201a203bc00306ee046402d8023036a005c03e917b00e212cc0d881a1018e0b8409580bb13ca0f9c13883490d1a08cc062857b05fe0b2c423861a80b7000c1bb8119036a03a401182ad0d0e12cc748811f23220f9c42a83650f1642540c39140802f000c1bb8119036a008c1b882df06be0d7400b82ad05d21a1c08a9033073e047c020c8e5072d005e001837106be00dc321834700460b7c1ae86af06ee04640da85f907e60fdc1cb847903621b7c0d080c7072608cc13a81fd1d75000e00182710082005c0da807d00ee016a03ec1b501d20ba425d84b5133e4e9404a40418232005e00b8d888007005c011837105be365c00181191b06363467f864326c6001c4168dec8007008c16f8271002e000c6c4846b05260fa425d808f07e606c41fb84932b4e0f9c01981a102223e54458839300fa010487e407d9e8a260c50c404189be20343b194010e7a04d47d580e9022244641eb913480070a4c0118493055a1a1c8bf84b3011e047c1f592c3220640148c284df01b206a440681fb2802000a00bc2710046005c020807d0526019c04784bb096a0fa4190406785263bc4033407d80fa005a041c54f17c501f6236804184e2010403bc11f256e01c60da827100460d24346808107d213340118046808306d413880e9004612ec25981b10342031c020805b06e2146c331811507ce216c36f827100e2290c299937c80e339f40ea85310a1201c495d405ba2f6045a020c1b50976008c16f808b022d005e08c8c2104e2124c00b81b900b6) (q (ReplayFast.packedGroup 6 0x14324807b06c6089c1bf8369001a11b400f8216800f005401080170016006c0008007000601ec00282270506176401181f30cbe006491440238002089c358828304e60b340ee401b8016082a00ac00f04de002e00a80210036002c55b40158002005c01080150016000c03d8649000a176419e8363044e0dfc1b4846d00ae01fc90f401f9312487a00ec0011ac1006e01080010202046c11394b30ce61eac6fe926f0b2e0e2ca884015802a003c6f840198242084200bc0170042000c2fc85d90079005e0108007044e57cc00185f9002e1e1c2cb826a802f001c11395f30475004e0008cf8801f00040078283002600560058020802700ac007c0210b1e17fc104809b0b26089c10486b1093217d441e89208017001c11395f280130994001400584b2000e0008003000a008401a8009013a0a0a004c0090006001401080350db6027410b83cf04220a5423d89a904d1002601a8003000a008436d809d042211ec265880104f1000e66180010012274c00181fd0cda00d2004c00100060864010803505660024466800b0c761bfc2e6865f0096022c79981a3042a4d3402e827904e608ec1348091000e4192005c0010006086400488cd079e1a142b593a704c200840fe80350b9e01641cf83c30046002c10a847b001e025c02f400f8002085404b827280170acc14f802107ca2534138801713990016000800303fa00d40058183000a09bc4ee8d231ac20bcc44187db08724fbc02f853b0f664e6401985710fa25802002c005079e1a0c1b44005801e00044e9800303fa00d436d82f30f561ed49c486ed000a09da005c00b052a0f3c007800303fa00d413783a90871002e000800303fa0bcc3d59389042a4d3400282730236000c0fe82f30f564e2400280350db609dca104005804200d40f18e2f25ad000e000800b000600842b080130672001410982bd006a082400a8283042e0844265854b23dd00560058021013a00d2009c0210bfe00d404e8268800b000400580030042158415e85ff0b4e001401a86db05520ce44e98019041246f48eb80150036009c009932d09961e5a00cc00b000600842b08339059e0e841c985670016000c010856106720af400280350412453c8eb91d90ae2220c10b4015a37a08fc8d1400b80020014001802100160a5400a8fef07960eec37b826106760ab499c95df010e4ff4123401580160a541e78021006a09bc9688576801700040108005006a1b6c005828304d209ac35693790b2e01843dc400b806a008400185770a86002c0f1801512e209147284015806a001c96b400b80020bac4e94005800600140058001068200d436d8021002e09bc00a826900120eec4e9803a802b00041358283003a00d400384e50b2e0af41b383bd076a08441cf827917da11ec04b809f0049002e0008005000600d436d802127b615842ff87b504d20ce44e9883504f100161a5803480070084018801700620d0400f8005079e1a2400180bd2266119c12d800b05d6000415981bf002a156c228817b044a0f5200ac3cf052a0acc14f88dd0b1627e42cd80148017087c175816502d2002a001c01f000a0f3c14a82b304c200540458f3301ba000a00ac001119608c400c802f07921182001c001003e001458c8261079e1a7c14a829f006a1b6c0458f3300060b041198c6d148a0ac400a937d0a86046c0424003800209841e78295000602bc08d90bf217208dc863400380da000c1fa91aa8063007c0028021079e0a5401b803123b6082401f9213046e497c1aa8038807f24bc01cc1cd258d00c61e7829505660a7c138833f00720dec018808b01d204cc1d182e729d500de1e7829504c200c4799808b0d06197c32582ff006e476c0dd92c6806f0984138831d06360cdc07f8c6d1465007e00283cf0d0a0a54159829f20da0e24130894d003e0084018c3ef11a9007e002829f05660e2417283cf0d0a41b401a834b00020d041e786890506007c29d852f0622059401b401f80020a0c1cf863b0c1e09cc1cf863b056607842504005800a060c00f8031007e00d401085770a96028a01fc0010042274c01a86db04de004480a4031800200844e980350db600c401d83bb2a8a09a432f8231044e001c915403b870239e411d4031800200140c1801f0042274c01a834b03c615dc31d85430a8e0d442e885d70a6a079434886850b4202b41bc806504e231040268594803f008401a8063042e017c5078209175a373c1dd8a5b01f61b62002c001006a00146ac80630042085c552811b141e19cc0188bad01f60eec6e74005803e008401a80050076147c549403baa9a00d200fc001042a274c01a86db0fa61f549cc87510fd618ec00f835129662ab438e8ab0803f00849ed801e806b49bc000803b13a600d40108df1041202cc996403b800235c41e78295006a00846d28df91be211ec4d44035800200d401d8649007e0a7c1e782e50d061a140fe8369129202bc1cf82f30f661f446d28ab70a7a058a01fcde1041600fc0158da501522ada01fc0210076003c01f802b032e00746f09545046200d46d28df90996089c020824505e61eac8af938906d64de2020d545046200846fc8227006a29048fe8c3900720df4035822e807f000401d8de12a8a003c11880351ae200846d284cb01c6489a007c649001d00ee0008021007600845e28205268a) (ReplayFast.packedGroup 3 0x4004800b000e09a40018021013a3792001c0050003001c00080030042099c0068269005a37e2006c0010006099c003800d1baa00040018267000e09a4000800304ce0084003811d0aed0036000800304ce002e0038df8800349bc010800b000200346f8885b03c50036001802100f6002c00680e90a8615dc6f840018042000400185f91c52082400786eb0c4a16f2007c85b20290006015801d000601ec010800b00520824000810f002500060008d58801b00044e9400b800e002c001826504d1002e000826f050638a400180110bf200841048580800f003c005826f0002005c003833d00160a0c01085d90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37738 : (runProg 6 (evenMask 217) (s37738,get4 s37738 0) p37738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h35 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z6852,(R u1 Z4 1)⟩,⟨(R u26 Z869 26),(R (R Z4721 u56 56) u120 120),Z7587,(R u26 Z869 26)⟩,⟨(R Z1869 u99 99),Z5544,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2674,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R Z6995 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5015,(R Z7733 u28 28),Z1103⟩,⟨(R u57 Z2097 57),(R Z5628 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2953 121),Z6200,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4375,Z7262,(R u65 Z415 65)⟩,⟨(R u27 Z1361 27),(R Z5149 u84 84),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2297,(R (R Z5719 u102 102) u107 107),Z2297,Z2297⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z6424 u35 35) u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z651,(R Z4576 u117 117),(R Z7457 u80 80),Z651⟩,⟨(R Z1655 u80 80),(R Z5268 u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2488,(R (R Z5795 u107 107) u127 127),Z2488,Z2488⟩,⟨Z3489,Z6688,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3742,Z6889,(R u65 Z26 65)⟩,⟨Z917,(R (R (R Z4918 u56 56) u84 84) u120 120),Z7624,Z917⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5569 u56 56) u120 120),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6008,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4079 u102 102),(R (R Z7046 u35 35) u99 99),(R Z296 u102 102)⟩,⟨Z1128,Z5037,(R (R (R Z7753 u28 28) u35 35) u99 99),Z1128⟩,⟨Z2154,(R (R Z5650 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u57 Z3019 57),(R Z6256 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4418 u127 127),Z7308,(R u76 Z467 76)⟩,⟨Z1484,(R (R Z5168 u84 84) u117 117),Z1484,Z1484⟩,⟨Z2339,(R (R Z5739 u102 102) u117 117),Z2339,Z2339⟩,⟨Z3321,(R (R Z6506 u35 35) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R Z703 u110 110),(R Z4602 u107 107),(R Z7491 u28 28),(R Z703 u110 110)⟩,⟨Z1713,(R (R Z5289 u56 56) u120 120),Z1713,Z1713⟩,⟨(R u121 Z2542 121),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R (R Z6757 u35 35) u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R Z6937 u80 80),(R u1 Z43 1)⟩,⟨Z980,(R Z4975 u117 117),(R (R Z7669 u35 35) u99 99),Z980⟩,⟨Z1977,(R Z5589 u107 107),Z1977,Z1977⟩,⟨(R u62 Z2781 62),(R (R Z6074 u35 35) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4120 u127 127),(R (R Z7111 u35 35) u99 99),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5065 u84 84),Z7791,(R u71 Z1167 71)⟩,⟨Z2196,Z5670,Z2196,Z2196⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6318 u80 80),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4486,(R (R Z7381 u35 35) u99 99),(R u76 Z581 76)⟩,⟨Z1553,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1553,Z1553⟩,⟨Z2370,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2370,Z2370⟩,⟨Z3359,(R Z6555 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R Z4646 u127 127),Z7517,(R u71 Z748 71)⟩,⟨(R Z1759 u102 102),(R (R Z5309 u117 117) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2589,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2589,Z2589⟩,⟨Z3589,Z6795,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,Z6966,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4993 u107 107),(R (R Z7705 u35 35) u99 99),(R Z1072 u117 117)⟩,⟨Z2045,(R Z5608 u107 107),Z2045,Z2045⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6132 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4199,(R Z7173 u80 80),(R u7 Z343 7)⟩,⟨Z1222,(R Z5120 u84 84),(R (R Z7825 u35 35) u99 99),Z1222⟩,⟨(R Z2264 u12 12),(R (R Z5699 u56 56) u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6374 u35 35) u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z620,(R (R Z4540 u102 102) u117 117),(R Z7420 u80 80),Z620⟩,⟨(R (R Z1602 u91 91) u127 127),Z5248,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2449 u107 107),(R (R Z5776 u56 56) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3424,(R (R Z6632 u35 35) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4683 u56 56) u120 120),Z7545,(R u1 Z821 1)⟩,⟨Z1838,Z5522,Z1838,Z1838⟩,⟨(R Z2637 u35 35),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3663,Z6823,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z6861,(R u1 Z12 1)⟩,⟨(R u26 Z879 26),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7595 u28 28),(R u26 Z879 26)⟩,⟨Z1879,(R Z5550 u127 127),Z1879,Z1879⟩,⟨Z2681,Z5968,Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,Z7005,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,Z5019,(R Z7738 u28 28),Z1109⟩,⟨(R u121 Z2117 121),Z5633,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),(R (R Z6208 u35 35) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4386 u107 107),(R (R Z7274 u35 35) u99 99),(R u65 Z424 65)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2304,(R Z5725 u102 102),Z2304,Z2304⟩,⟨Z3231,Z6440,Z3231,Z3231⟩⟩,⟨⟨Z656,(R (R Z4580 u56 56) u120 120),(R Z7466 u80 80),Z656⟩,⟨Z1659,(R Z5273 u117 117),Z1659,Z1659⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3498,Z6708,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,Z6901,(R u65 Z30 65)⟩,⟨(R u27 Z935 27),Z4929,Z7629,(R u27 Z935 27)⟩,⟨Z1928,(R Z5576 u127 127),Z1928,Z1928⟩,⟨Z2729,Z6024,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z304 7),Z4092,(R (R Z7061 u35 35) u99 99),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5043 u117 117),(R Z7765 u28 28),(R u7 Z1137 7)⟩,⟨(R Z2162 u58 58),(R (R Z5654 u102 102) u107 107),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3029 57),Z6272,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4459 u56 56) u120 120),Z7332,(R u76 Z479 76)⟩,⟨Z1495,(R (R Z5174 u84 84) u117 117),Z1495,Z1495⟩,⟨(R Z2346 u110 110),(R (R (R Z5744 u56 56) u102 102) u120 120),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3326,Z6518,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),(R Z4614 u107 107),Z7497,(R u7 Z710 7)⟩,⟨Z1724,Z5293,Z1724,Z1724⟩,⟨Z2563,Z5817,Z2563,Z2563⟩,⟨Z3551,Z6768,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R Z6944 u80 80),(R u65 Z63 65)⟩,⟨Z989,(R Z4980 u102 102),Z7687,Z989⟩,⟨(R u7 Z1992 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z6084,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4154 u84 84) u107 107),(R Z7128 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R Z5069 u84 84) u117 117),(R (R Z7798 u35 35) u99 99),(R u71 Z1174 71)⟩,⟨Z2242,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2242,Z2242⟩,⟨Z3115,(R Z6332 u80 80),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4502 u56 56) u120 120),(R Z7398 u80 80),(R u76 Z588 76)⟩,⟨(R u27 Z1559 27),(R Z5231 u117 117),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2406,Z5763,Z2406,Z2406⟩,⟨Z3376,Z6572,Z3376,Z3376⟩⟩,⟨⟨Z761,(R Z4660 u117 117),Z7521,Z761⟩,⟨(R Z1763 u102 102),(R Z5510 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2599,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2599,Z2599⟩,⟨Z3595,Z6802,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R (R Z6975 u35 35) u99 99),Z141⟩,⟨Z1076,(R (R Z4999 u56 56) u120 120),(R (R Z7714 u35 35) u99 99),Z1076⟩,⟨Z2061,(R Z5613 u117 117),Z2061,Z2061⟩,⟨(R (R Z2877 u117 117) u127 127),Z6148,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4220 u107 107),(R Z7200 u80 80),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5126 u84 84) u127 127),(R (R Z7830 u35 35) u99 99),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2280,(R (R Z5705 u56 56) u120 120),Z2280,Z2280⟩,⟨(R u62 Z3182 62),Z6384,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z628,(R Z4546 u102 102),(R (R (R Z7427 u35 35) u80 80) u99 99),Z628⟩,⟨Z1606,(R Z5254 u117 117),Z1606,Z1606⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3441,(R (R Z6642 u35 35) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4698 u56 56) u120 120),Z7557,(R u65 Z840 65)⟩,⟨Z1856,(R Z5528 u117 117),Z1856,Z1856⟩,⟨Z2646,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2646,Z2646⟩,⟨Z3675,(R (R Z6832 u35 35) u99 99),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R (R Z6866 u35 35) u99 99),(R u1 Z18 1)⟩,⟨Z887,(R Z4732 u127 127),Z7601,Z887⟩,⟨Z1893,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1893,Z1893⟩,⟨Z2694,Z5984,Z2694,Z2694⟩⟩,⟨⟨Z267,Z3886,(R (R Z7017 u35 35) u99 99),Z267⟩,⟨Z1118,(R (R Z5025 u107 107) u117 117),(R Z7743 u28 28),Z1118⟩,⟨(R Z2131 u107 107),(R Z5637 u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2961 121),Z6224,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4393,Z7283,(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5158 u84 84) u107 107),Z1461,Z1461⟩,⟨Z2313,(R Z5730 u102 102),Z2313,Z2313⟩,⟨(R u126 Z3302 126),(R (R Z6468 u35 35) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4587 u127 127),(R (R (R Z7472 u35 35) u80 80) u99 99),(R Z676 u30 30)⟩,⟨(R Z1680 u35 35),(R Z5277 u107 107),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u57 Z2512 57),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,Z6718,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,Z6920,(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4933 u117 117),(R (R Z7636 u35 35) u99 99),(R (R Z967 u84 84) u91 91)⟩,⟨Z1937,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1937,Z1937⟩,⟨Z2738,Z6040,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z318 71),Z4104,(R Z7073 u80 80),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z7777 u35 35) u99 99),(R u7 Z1145 7)⟩,⟨Z2177,(R Z5661 u102 102),Z2177,Z2177⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6292,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z493,Z4464,Z7338,Z493⟩,⟨Z1499,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1499,Z1499⟩,⟨(R u62 Z2356 62),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,(R Z6534 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),Z4624,Z7503,(R u7 Z719 7)⟩,⟨Z1734,(R Z5297 u127 127),Z1734,Z1734⟩,⟨Z2573,Z5821,Z2573,Z2573⟩,⟨Z3568,(R Z6780 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,Z6953,(R u65 Z67 65)⟩,⟨Z1038,Z4984,(R Z7692 u28 28),Z1038⟩,⟨(R u71 Z2012 71),(R Z5600 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2837,Z6104,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4176 u84 84) u117 117),(R (R Z7138 u35 35) u99 99),(R u7 Z335 7)⟩,⟨Z1187,(R Z5102 u84 84),Z7806,Z1187⟩,⟨Z2247,(R (R Z5684 u56 56) u120 120),Z2247,Z2247⟩,⟨Z3119,Z6351,Z3119,Z3119⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4518 u102 102) u107 107),(R Z7403 u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u27 Z1566 27),Z5237,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2413,(R Z5767 u127 127),Z2413,Z2413⟩,⟨Z3385,Z6588,Z3385,Z3385⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4664 u56 56) u120 120),(R Z7529 u28 28),(R Z780 u12 12)⟩,⟨Z1830,Z5514,Z1830,Z1830⟩,⟨Z2608,(R Z5842 u127 127),Z2608,Z2608⟩,⟨Z3614,Z6809,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3864,(R Z6982 u28 28),(R Z163 u12 12)⟩,⟨Z1086,(R Z5004 u102 102),Z7718,Z1086⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5618 u107 107),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z2942 57),Z6172,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4240 u117 117),Z7223,(R Z386 u80 80)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5138 u84 84) u102 102),Z7840,(R (R Z1282 u90 90) u91 91)⟩,⟨(R u76 Z2284 76),(R Z5710 u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3197 126),Z6400,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z635,(R Z4556 u107 107),(R Z7436 u80 80),Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5259 u102 102) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2461,Z2461⟩,⟨Z3452,(R (R Z6652 u35 35) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z849 65),(R Z4706 u127 127),Z7566,(R u65 Z849 65)⟩,⟨Z1860,(R Z5534 u102 102),Z1860,Z1860⟩,⟨(R Z2662 u99 99),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3691,Z6838,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z6875,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4912 u84 84) u107 107),(R (R Z7614 u35 35) u99 99),(R (R Z912 u84 84) u90 90)⟩,⟨Z1908,(R Z5562 u117 117),Z1908,Z1908⟩,⟨(R (R Z2714 u84 84) u120 120),Z5996,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z287,Z3947,Z7024,Z287⟩,⟨Z1124,(R Z5032 u117 117),(R (R (R Z7749 u28 28) u35 35) u99 99),Z1124⟩,⟨Z2145,(R (R Z5644 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6240,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4408 u117 117),(R Z7298 u80 80),(R u26 Z450 26)⟩,⟨(R (R Z1472 u25 25) u30 30),(R (R (R Z5164 u84 84) u107 107) u127 127),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2320,(R (R Z5734 u102 102) u117 117),Z2320,Z2320⟩,⟨Z3317,Z6488,Z3317,Z3317⟩⟩,⟨⟨Z695,(R Z4594 u107 107),(R Z7484 u80 80),Z695⟩,⟨(R u65 Z1703 65),(R Z5283 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),(R Z5809 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3524,Z6725,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R (R Z6925 u35 35) u99 99),(R u1 Z38 1)⟩,⟨Z973,Z4966,Z7659,Z973⟩,⟨Z1947,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1947,Z1947⟩,⟨Z2745,Z6052,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4112 u56 56) u120 120),Z7093,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5060 u84 84),(R (R Z7781 u35 35) u99 99),(R u71 Z1158 71)⟩,⟨(R Z2187 u110 110),Z5666,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3071,(R Z6304 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z574 76),(R Z4478 u107 107),Z7366,(R u76 Z574 76)⟩,⟨(R u126 Z1541 126),(R (R Z5186 u84 84) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2364 62),(R Z5754 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3352,(R (R (R Z6544 u28 28) u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4639 u56 56) u120 120),Z7510,(R u7 Z725 7)⟩,⟨Z1752,(R Z5302 u127 127),Z1752,Z1752⟩,⟨(R Z2584 u58 58),(R Z5827 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3574,(R Z6788 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z6958,(R u65 Z71 65)⟩,⟨Z1049,(R (R Z4988 u56 56) u120 120),(R Z7696 u28 28),Z1049⟩,⟨(R u71 Z2023 71),(R (R Z5604 u102 102) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2843,Z6120,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z7154 u35 35) u99 99),(R u7 Z339 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z7820 u35 35) u99 99),(R Z1205 u56 56)⟩,⟨Z2254,Z5691,Z2254,Z2254⟩,⟨Z3124,(R Z6362 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z606,(R Z4524 u102 102),(R Z7412 u80 80),Z606⟩,⟨Z1581,(R Z5243 u117 117),Z1581,Z1581⟩,⟨Z2420,(R (R Z5771 u56 56) u120 120),Z2420,Z2420⟩,⟨Z3413,(R (R Z6604 u35 35) u99 99),Z3413,Z3413⟩⟩,⟨⟨(R Z784 u12 12),(R Z4670 u127 127),Z7536,(R Z784 u12 12)⟩,⟨Z1834,(R (R Z5518 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2613,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2613,Z2613⟩,⟨Z3620,Z6815,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3874,Z6990,(R u76 Z185 76)⟩,⟨(R Z1098 u30 30),(R (R (R Z5009 u56 56) u102 102) u120 120),Z7726,(R Z1098 u30 30)⟩,⟨Z2083,(R (R Z5624 u107 107) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6184,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4246,(R (R (R Z7250 u28 28) u35 35) u99 99),(R u1 Z396 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z7844,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3203 126),(R Z6412 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z646,Z4564,(R (R (R (R Z7446 u28 28) u35 35) u80 80) u99 99),Z646⟩,⟨Z1643,(R (R Z5264 u102 102) u117 117),Z1643,Z1643⟩,⟨(R Z2477 u64 64),(R Z5791 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,Z6672,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z856 65),(R Z4714 u117 117),(R (R Z7581 u35 35) u99 99),(R u65 Z856 65)⟩,⟨Z1864,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1864,Z1864⟩,⟨Z2666,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2666,Z2666⟩,⟨Z3707,(R Z6846 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,Z6853,(R u1 Z5 1)⟩,⟨(R u26 Z873 26),(R (R Z4722 u56 56) u120 120),(R Z7588 u28 28),(R u26 Z873 26)⟩,⟨Z1870,(R Z5547 u117 117),Z1870,Z1870⟩,⟨Z2675,Z5956,Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R Z6996 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5016,(R (R (R Z7734 u28 28) u35 35) u99 99),Z1105⟩,⟨(R u57 Z2099 57),(R (R Z5629 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2954 121),Z6202,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4379 u102 102),Z7263,(R u65 Z418 65)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R Z5150 u84 84),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨Z2299,(R (R (R Z5721 u102 102) u107 107) u117 117),Z2299,Z2299⟩,⟨Z3228,Z6428,Z3228,Z3228⟩⟩,⟨⟨Z652,(R (R Z4577 u56 56) u120 120),(R Z7458 u80 80),Z652⟩,⟨(R Z1656 u80 80),Z5269,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2501 u110 110),(R Z5796 u107 107),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3491,Z6692,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3747,Z6892,(R u65 Z27 65)⟩,⟨(R u27 Z919 27),Z4924,Z7625,(R u27 Z919 27)⟩,⟨(R Z1923 u117 117),(R Z5571 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2722,Z6012,Z2722,Z2722⟩⟩,⟨⟨(R Z297 u102 102),(R Z4080 u102 102),Z7055,(R Z297 u102 102)⟩,⟨Z1129,(R Z5038 u117 117),(R Z7754 u28 28),Z1129⟩,⟨(R Z2157 u58 58),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3020 57),Z6260,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4431,Z7309,(R u76 Z470 76)⟩,⟨Z1485,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1485,Z1485⟩,⟨(R Z2342 u110 110),(R (R (R Z5740 u56 56) u102 102) u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3322,(R (R Z6508 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4608 u107 107) u117 117),Z7492,(R (R Z704 u80 80) u110 110)⟩,⟨Z1714,Z5290,Z1714,Z1714⟩,⟨(R u121 Z2547 121),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z6759,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R Z6938 u80 80),(R u1 Z44 1)⟩,⟨Z982,(R (R Z4976 u56 56) u120 120),(R (R Z7671 u35 35) u99 99),Z982⟩,⟨(R u7 Z1981 7),Z5591,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),(R (R Z6075 u35 35) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4140 u84 84),Z7112,(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5066 u84 84),Z7792,(R u71 Z1169 71)⟩,⟨Z2202,(R Z5672 u107 107),Z2202,Z2202⟩,⟨Z3105,(R (R (R Z6322 u35 35) u80 80) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z582 76),Z4487,Z7383,(R u76 Z582 76)⟩,⟨(R u27 Z1554 27),(R (R Z5192 u84 84) u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2401,(R Z5759 u107 107),Z2401,Z2401⟩,⟨Z3372,(R Z6556 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R Z4647 u127 127),Z7518,(R u71 Z749 71)⟩,⟨(R Z1760 u102 102),(R (R Z5310 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2590,(R Z5833 u117 117),Z2590,Z2590⟩,⟨Z3591,(R Z6796 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z6969,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u117 117),Z4994,Z7707,(R Z1073 u117 117)⟩,⟨Z2052,Z5609,Z2052,Z2052⟩,⟨(R (R Z2874 u117 117) u120 120),Z6136,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,(R Z7178 u28 28),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R Z5121 u84 84),(R (R Z7827 u35 35) u99 99),(R Z1229 u84 84)⟩,⟨(R Z2266 u12 12),(R Z5701 u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6376 u35 35) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z621,(R (R (R Z4542 u56 56) u102 102) u120 120),(R Z7422 u80 80),Z621⟩,⟨(R Z1603 u127 127),(R Z5249 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),Z5777,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3425,(R (R Z6634 u35 35) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4684 u56 56) u120 120),(R (R Z7547 u35 35) u99 99),(R u1 Z823 1)⟩,⟨(R Z1843 u35 35),Z5524,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2640,(R Z5852 u127 127),Z2640,Z2640⟩,⟨Z3665,Z6827,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R (R Z6863 u35 35) u99 99),(R u1 Z15 1)⟩,⟨(R u26 Z881 26),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7596 u28 28),(R u26 Z881 26)⟩,⟨Z1883,(R Z5551 u107 107),Z1883,Z1883⟩,⟨Z2682,(R Z5972 u80 80),Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R (R Z7009 u35 35) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R Z5020 u127 127),(R Z7740 u28 28),Z1112⟩,⟨(R u121 Z2119 121),(R Z5634 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),Z6212,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4387 u107 107),(R (R Z7275 u35 35) u99 99),(R u65 Z427 65)⟩,⟨(R u76 Z1439 76),(R Z5155 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2306,(R Z5726 u102 102),Z2306,Z2306⟩,⟨(R Z3232 u64 64),Z6448,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z657,Z4582,(R (R (R Z7469 u35 35) u80 80) u99 99),Z657⟩,⟨(R u1 Z1668 1),(R (R Z5274 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z5800 u107 107),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3500,Z6710,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R (R Z6910 u35 35) u99 99),(R u65 Z31 65)⟩,⟨Z940,Z4930,Z7632,Z940⟩,⟨Z1929,(R Z5577 u117 117),Z1929,Z1929⟩,⟨Z2731,Z6028,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z305 7),Z4095,Z7066,(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R (R Z5044 u56 56) u120 120),(R Z7768 u28 28),(R u7 Z1139 7)⟩,⟨Z2164,(R Z5655 u102 102),Z2164,Z2164⟩,⟨(R u57 Z3030 57),Z6276,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4460 u56 56) u120 120),(R Z7333 u28 28),(R u76 Z481 76)⟩,⟨Z1496,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1496,Z1496⟩,⟨Z2347,(R (R (R (R Z5747 u56 56) u102 102) u117 117) u120 120),Z2347,Z2347⟩,⟨Z3327,Z6520,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z713 7),(R Z4616 u107 107),Z7499,(R u7 Z713 7)⟩,⟨Z1726,(R Z5294 u117 117),Z1726,Z1726⟩,⟨Z2566,Z5818,Z2566,Z2566⟩,⟨Z3563,Z6770,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,Z6948,(R u65 Z64 65)⟩,⟨(R Z992 u28 28),Z4981,(R Z7688 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1993 7),(R Z5597 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2821 u102 102) u117 117) u120 120),Z6092,(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R (R Z2821 u102 102) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4160 u84 84),(R Z7133 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z7799 u35 35) u99 99),(R u71 Z1175 71)⟩,⟨Z2243,(R Z5678 u107 107),Z2243,Z2243⟩,⟨Z3116,(R Z6340 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z592 76),Z4506,(R Z7400 u80 80),(R u76 Z592 76)⟩,⟨(R u27 Z1560 27),(R (R Z5232 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2407,(R Z5764 u117 117),Z2407,Z2407⟩,⟨Z3378,(R (R Z6576 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z774,(R (R Z4661 u56 56) u120 120),(R Z7522 u28 28),Z774⟩,⟨(R Z1764 u102 102),Z5511,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2602,(R Z5837 u127 127),Z2602,Z2602⟩,⟨Z3596,Z6804,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z157,Z3861,Z6977,Z157⟩,⟨Z1077,Z5000,(R (R Z7715 u35 35) u99 99),Z1077⟩,⟨Z2074,(R (R Z5614 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u57 Z2938 57),Z6154,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4236,Z7203,(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5129 u84 84) u107 107),(R (R Z7831 u35 35) u99 99),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2281 76),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3191 62),Z6386,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z629,(R Z4548 u102 102),(R Z7428 u80 80),Z629⟩,⟨Z1614,(R (R Z5255 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2454,(R Z5784 u117 117),Z2454,Z2454⟩,⟨Z3443,(R (R Z6644 u35 35) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4699 u56 56) u120 120),Z7558,(R u65 Z843 65)⟩,⟨Z1857,(R (R Z5529 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2648,(R Z5858 u117 117),Z2648,Z2648⟩,⟨Z3677,Z6834,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R (R Z6867 u35 35) u99 99),(R u65 Z19 65)⟩,⟨Z897,(R Z4904 u84 84),Z7603,Z897⟩,⟨Z1894,(R Z5557 u107 107),Z1894,Z1894⟩,⟨Z2695,Z5988,Z2695,Z2695⟩⟩,⟨⟨Z268,(R Z3903 u84 84),(R (R Z7018 u35 35) u99 99),Z268⟩,⟨Z1119,(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z7745 u28 28),Z1119⟩,⟨Z2136,(R Z5639 u117 117),Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z6226,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4399,Z7287,Z436⟩,⟨(R (R Z1469 u25 25) u30 30),(R (R Z5159 u84 84) u107 107),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2316,(R (R Z5731 u102 102) u127 127),Z2316,Z2316⟩,⟨(R u126 Z3303 126),Z6472,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4590 u107 107),(R Z7479 u80 80),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5278 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),(R (R Z5806 u107 107) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,Z6719,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z6921,Z35⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4934 u56 56) u120 120),Z7639,(R (R Z968 u84 84) u91 91)⟩,⟨Z1942,(R Z5582 u117 117),Z1942,Z1942⟩,⟨Z2740,(R Z6044 u80 80),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z319 71),(R Z4108 u117 117),(R (R (R Z7075 u35 35) u80 80) u99 99),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5053 u117 117) u127 127),(R (R Z7778 u35 35) u99 99),(R u7 Z1146 7)⟩,⟨(R Z2183 u110 110),(R (R Z5662 u102 102) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z6294 u80 80),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4466 u127 127),(R Z7359 u28 28),(R u27 Z512 27)⟩,⟨(R u126 Z1530 126),(R Z5181 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2358 62),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3339,(R Z6536 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R Z4635 u117 117),(R (R Z7505 u35 35) u99 99),(R u7 Z720 7)⟩,⟨Z1740,(R Z5299 u117 117),Z1740,Z1740⟩,⟨Z2576,(R Z5822 u127 127),Z2576,Z2576⟩,⟨Z3569,(R Z6782 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,Z6954,(R u65 Z68 65)⟩,⟨Z1044,Z4985,(R Z7693 u28 28),Z1044⟩,⟨(R u71 Z2013 71),(R Z5601 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2839,Z6108,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R Z7145 u35 35) u99 99),(R u7 Z336 7)⟩,⟨Z1193,(R Z5105 u84 84),Z7808,Z1193⟩,⟨Z2248,Z5687,Z2248,Z2248⟩,⟨Z3120,Z6352,Z3120,Z3120⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4519 u102 102) u107 107),(R (R (R Z7404 u35 35) u80 80) u99 99),(R (R u76 Z597 76) u80 80)⟩,⟨Z1568,(R Z5238 u107 107),Z1568,Z1568⟩,⟨Z2415,Z5768,Z2415,Z2415⟩,⟨Z3386,Z6592,Z3386,Z3386⟩⟩,⟨⟨(R Z781 u12 12),Z4665,(R (R Z7532 u35 35) u99 99),(R Z781 u12 12)⟩,⟨Z1831,Z5515,Z1831,Z1831⟩,⟨Z2610,(R Z5843 u117 117),Z2610,Z2610⟩,⟨Z3615,(R (R Z6811 u35 35) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3866,(R (R Z6985 u35 35) u99 99),Z164⟩,⟨Z1088,(R Z5005 u102 102),Z7723,Z1088⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5619 u107 107),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z2943 57),(R Z6176 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z387,(R (R Z4241 u56 56) u120 120),Z7225,Z387⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5140 u84 84) u102 102),Z7841,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,(R Z5711 u102 102),Z2285,Z2285⟩,⟨(R u126 Z3199 126),Z6404,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z637,Z4558,(R (R (R Z7437 u35 35) u80 80) u99 99),Z637⟩,⟨Z1633,(R Z5260 u102 102),Z1633,Z1633⟩,⟨Z2463,(R Z5788 u127 127),Z2463,Z2463⟩,⟨Z3454,Z6656,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4709 u56 56) u117 117) u120 120),Z7576,(R u65 Z851 65)⟩,⟨Z1861,(R Z5535 u102 102),Z1861,Z1861⟩,⟨(R Z2663 u99 99),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3694,(R Z6839 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z6876,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z4914 u84 84),(R (R Z7615 u35 35) u99 99),(R Z913 u84 84)⟩,⟨(R Z1919 u102 102),(R (R Z5563 u56 56) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6002 u35 35) u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z290,Z3967,Z7031,Z290⟩,⟨Z1125,(R (R Z5033 u56 56) u120 120),(R (R (R Z7750 u28 28) u35 35) u99 99),Z1125⟩,⟨Z2147,(R Z5646 u127 127),Z2147,Z2147⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6244,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4411 u56 56) u120 120),(R (R (R Z7300 u35 35) u80 80) u99 99),(R u26 Z459 26)⟩,⟨Z1475,(R Z5165 u84 84),Z1475,Z1475⟩,⟨Z2332,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2332,Z2332⟩,⟨Z3318,Z6492,Z3318,Z3318⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4595 u107 107),(R Z7486 u80 80),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5284 u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),(R (R Z5810 u107 107) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3531,Z6729,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,Z6926,(R u1 Z39 1)⟩,⟨Z974,(R Z4968 u102 102),Z7661,Z974⟩,⟨Z1948,(R Z5586 u127 127),Z1948,Z1948⟩,⟨Z2772,Z6056,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z324 71),Z4114,(R (R Z7100 u35 35) u99 99),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R Z5062 u84 84) u102 102),Z7786,(R u71 Z1161 71)⟩,⟨(R Z2188 u110 110),Z5667,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6308 u80 80),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4480 u107 107),Z7367,(R u76 Z575 76)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2365 62),(R Z5755 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,(R Z6548 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4640 u56 56) u120 120),(R Z7512 u28 28),(R u71 Z742 71)⟩,⟨Z1753,(R (R Z5304 u56 56) u120 120),Z1753,Z1753⟩,⟨(R Z2585 u58 58),(R Z5828 u117 117),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3575,(R Z6791 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z6960,Z88⟩,⟨Z1051,(R Z4990 u127 127),(R (R Z7698 u35 35) u99 99),Z1051⟩,⟨(R Z2024 u99 99),(R (R (R Z5605 u56 56) u102 102) u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2848 u56 56),Z6124,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4184 u84 84),(R (R Z7155 u35 35) u99 99),(R u7 Z340 7)⟩,⟨(R Z1206 u56 56),(R Z5113 u84 84),(R (R Z7822 u35 35) u99 99),(R Z1206 u56 56)⟩,⟨Z2256,(R (R Z5695 u56 56) u120 120),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6363 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z609,(R Z4527 u102 102),(R (R (R Z7416 u35 35) u80 80) u99 99),Z609⟩,⟨Z1582,(R (R Z5244 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2429,Z5772,Z2429,Z2429⟩,⟨Z3415,Z6610,Z3415,Z3415⟩⟩,⟨⟨Z811,(R Z4672 u127 127),Z7537,Z811⟩,⟨Z1835,Z5519,Z1835,Z1835⟩,⟨Z2620,(R Z5848 u117 117),Z2620,Z2620⟩,⟨Z3627,Z6816,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3875,Z6991,(R Z190 u84 84)⟩,⟨(R Z1100 u30 30),(R (R Z5011 u102 102) u127 127),Z7727,(R Z1100 u30 30)⟩,⟨(R u57 Z2086 57),Z5625,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2950 121),Z6188,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R Z7251 u28 28),(R u1 Z398 1)⟩,⟨(R u27 Z1358 27),(R (R Z5146 u84 84) u102 102),Z7846,(R u27 Z1358 27)⟩,⟨(R Z2289 u107 107),(R Z5715 u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3204 126),Z6416,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z647,Z4566,(R (R Z7449 u28 28) u80 80),Z647⟩,⟨Z1650,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1650,Z1650⟩,⟨(R Z2480 u64 64),(R (R Z5792 u107 107) u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3470,Z6675,Z3470,Z3470⟩⟩,⟨⟨Z859,(R Z4716 u117 117),Z7583,Z859⟩,⟨(R Z1865 u99 99),(R Z5540 u102 102),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2668,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2668,Z2668⟩,⟨Z3708,(R Z6847 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,Z6854,(R u1 Z7 1)⟩,⟨(R u26 Z875 26),(R (R Z4723 u56 56) u120 120),(R (R (R Z7590 u28 28) u35 35) u99 99),(R u26 Z875 26)⟩,⟨Z1871,(R (R Z5548 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2676,Z5960,Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R (R Z7002 u35 35) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z5017 u117 117),(R Z7735 u28 28),Z1106⟩,⟨Z2105,(R Z5631 u127 127),Z2105,Z2105⟩,⟨(R u121 Z2955 121),Z6204,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4382,(R (R Z7265 u35 35) u99 99),(R u65 Z421 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5151 u84 84),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2300,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2300,Z2300⟩,⟨Z3229,Z6432,Z3229,Z3229⟩⟩,⟨⟨Z653,(R (R Z4578 u56 56) u120 120),(R Z7459 u80 80),Z653⟩,⟨(R Z1657 u80 80),Z5270,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z5797 u107 107),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3493,Z6694,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z6894 u35 35) u99 99),(R u65 Z28 65)⟩,⟨(R u27 Z922 27),(R Z4926 u102 102),Z7627,(R u27 Z922 27)⟩,⟨Z1925,(R Z5573 u117 117),Z1925,Z1925⟩,⟨Z2723,Z6020,Z2723,Z2723⟩⟩,⟨⟨(R Z298 u102 102),Z4084,Z7056,(R Z298 u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5039 u56 56) u120 120),(R Z7755 u28 28),(R u7 Z1132 7)⟩,⟨(R Z2159 u58 58),(R Z5652 u127 127),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3021 57),Z6264,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z473,(R Z4434 u107 107),(R Z7322 u28 28),Z473⟩,⟨Z1487,(R (R Z5171 u84 84) u127 127),Z1487,Z1487⟩,⟨(R Z2344 u110 110),(R Z5741 u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3323,Z6512,Z3323,Z3323⟩⟩,⟨⟨Z705,(R (R (R Z4610 u56 56) u107 107) u120 120),(R (R Z7494 u35 35) u99 99),Z705⟩,⟨Z1718,(R Z5291 u127 127),Z1718,Z1718⟩,⟨(R u121 Z2548 121),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3548,Z6765,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R (R (R Z6939 u35 35) u80 80) u99 99),(R u1 Z45 1)⟩,⟨Z983,(R Z4978 u127 127),Z7674,Z983⟩,⟨(R u7 Z1986 7),Z5592,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2790 62),(R (R Z6076 u35 35) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4150 u84 84),(R (R Z7121 u35 35) u99 99),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5067 u84 84),Z7794,(R u71 Z1171 71)⟩,⟨(R Z2210 u35 35),(R Z5674 u107 107),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3106,(R (R (R Z6324 u35 35) u80 80) u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z586 76),Z4488,Z7388,(R u76 Z586 76)⟩,⟨Z1557,Z5222,Z1557,Z1557⟩,⟨Z2402,(R (R Z5760 u107 107) u127 127),Z2402,Z2402⟩,⟨Z3373,(R Z6560 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R Z4648 u127 127),Z7519,(R u71 Z751 71)⟩,⟨(R Z1761 u102 102),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2596,(R (R Z5834 u117 117) u127 127),Z2596,Z2596⟩,⟨Z3593,Z6797,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z6970,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),Z4995,Z7710,(R Z1074 u117 117)⟩,⟨(R Z2053 u56 56),Z5610,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6142 u35 35) u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4214,(R Z7191 u80 80),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5123 u84 84) u117 117),(R (R Z7828 u35 35) u99 99),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2268 u12 12),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6380,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z623,(R (R (R Z4543 u56 56) u102 102) u120 120),(R (R Z7424 u28 28) u80 80),Z623⟩,⟨(R (R Z1604 u91 91) u127 127),Z5250,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2451 u127 127),(R (R Z5780 u56 56) u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,(R (R Z6636 u35 35) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z827 1),Z4686,(R (R Z7548 u35 35) u99 99),(R u1 Z827 1)⟩,⟨Z1844,Z5525,Z1844,Z1844⟩,⟨Z2643,(R (R Z5854 u56 56) u120 120),Z2643,Z2643⟩,⟨Z3671,(R Z6829 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R (R Z6864 u35 35) u99 99),(R u1 Z16 1)⟩,⟨(R u26 Z882 26),(R (R (R Z4728 u56 56) u120 120) u127 127),(R (R Z7598 u35 35) u99 99),(R u26 Z882 26)⟩,⟨Z1885,(R Z5552 u107 107),Z1885,Z1885⟩,⟨Z2686,Z5976,Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,Z7014,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5022 u107 107),(R (R (R Z7741 u28 28) u35 35) u99 99),Z1114⟩,⟨(R u121 Z2126 121),(R (R Z5635 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),Z6216,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4390,(R (R Z7276 u35 35) u99 99),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5156 u84 84) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2308,(R (R Z5728 u102 102) u117 117),Z2308,Z2308⟩,⟨(R Z3233 u64 64),Z6452,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z663,Z4584,(R (R (R Z7470 u35 35) u80 80) u99 99),Z663⟩,⟨(R u1 Z1677 1),Z5275,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2507,(R (R Z5801 u107 107) u127 127),Z2507,Z2507⟩,⟨Z3501,Z6712,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z6918,(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4931,(R Z7633 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨Z1931,(R (R Z5578 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2732,Z6032,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z308 7),Z4096,(R Z7070 u80 80),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R (R Z5048 u56 56) u120 120),(R (R Z7769 u35 35) u99 99),(R u7 Z1141 7)⟩,⟨Z2166,(R Z5656 u102 102),Z2166,Z2166⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6280,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z484,Z4461,(R (R Z7336 u35 35) u99 99),Z484⟩,⟨Z1497,(R Z5176 u84 84),Z1497,Z1497⟩,⟨(R u62 Z2351 62),(R (R Z5748 u102 102) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3331,Z6524,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4618 u107 107) u127 127),Z7500,(R u7 Z714 7)⟩,⟨Z1729,(R (R Z5295 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2567,(R Z5819 u117 117),Z2567,Z2567⟩,⟨Z3564,(R (R Z6772 u35 35) u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3809,(R Z6949 u28 28),(R u65 Z65 65)⟩,⟨Z1023,(R Z4982 u107 107),(R Z7689 u28 28),Z1023⟩,⟨(R u7 Z1997 7),(R Z5598 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z6094,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R Z4162 u84 84),(R Z7134 u28 28),(R u71 Z333 71)⟩,⟨Z1177,(R Z5071 u84 84),(R (R Z7801 u35 35) u99 99),Z1177⟩,⟨Z2244,Z5680,Z2244,Z2244⟩,⟨Z3117,(R Z6342 u80 80),Z3117,Z3117⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4510 u127 127),(R (R Z7401 u28 28) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1562,(R Z5234 u127 127),Z1562,Z1562⟩,⟨Z2409,(R (R Z5765 u56 56) u120 120),Z2409,Z2409⟩,⟨Z3382,Z6580,Z3382,Z3382⟩⟩,⟨⟨Z778,(R (R Z4662 u56 56) u120 120),(R (R (R Z7524 u28 28) u35 35) u99 99),Z778⟩,⟨Z1818,(R Z5512 u107 107),Z1818,Z1818⟩,⟨Z2605,(R Z5839 u117 117),Z2605,Z2605⟩,⟨Z3610,Z6807,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z6978,Z160⟩,⟨Z1079,(R Z5001 u127 127),(R (R Z7716 u35 35) u99 99),Z1079⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5616 u127 127),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u57 Z2939 57),Z6160,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4237 u117 117),Z7204,(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R Z5131 u84 84),(R (R Z7832 u35 35) u99 99),(R u121 Z1279 121)⟩,⟨Z2282,(R (R Z5708 u102 102) u107 107),Z2282,Z2282⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6392,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z631,(R Z4554 u107 107),(R Z7432 u80 80),Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5257 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2458,(R (R Z5785 u117 117) u127 127),Z2458,Z2458⟩,⟨Z3445,(R (R Z6646 u35 35) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4700 u56 56) u120 120),Z7559,(R u65 Z845 65)⟩,⟨Z1858,Z5530,Z1858,Z1858⟩,⟨(R Z2660 u99 99),(R (R Z5859 u117 117) u127 127),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3679,Z6835,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R (R Z6868 u35 35) u99 99),(R u65 Z20 65)⟩,⟨Z909,(R (R Z4910 u84 84) u102 102),(R (R Z7605 u35 35) u99 99),Z909⟩,⟨Z1895,Z5559,Z1895,Z1895⟩,⟨Z2700,(R Z5991 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z269,(R Z3931 u102 102),(R (R Z7020 u35 35) u99 99),Z269⟩,⟨Z1121,Z5029,(R Z7747 u28 28),Z1121⟩,⟨Z2141,(R (R Z5640 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u121 Z2963 121),Z6232,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4405 u117 117),(R Z7294 u80 80),Z440⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2318,(R Z5732 u102 102),Z2318,Z2318⟩,⟨(R u126 Z3306 126),Z6476,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z683,(R Z4591 u107 107),(R Z7481 u80 80),Z683⟩,⟨(R u65 Z1694 65),(R (R Z5281 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),(R (R Z5807 u107 107) u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3519,Z6720,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R Z6922 u28 28),(R u1 Z36 1)⟩,⟨(R Z969 u91 91),Z4935,Z7641,(R Z969 u91 91)⟩,⟨Z1945,(R (R Z5583 u117 117) u127 127),Z1945,Z1945⟩,⟨Z2741,Z6046,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4110 u56 56) u120 120),(R Z7080 u80 80),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5054 u56 56) u120 120),(R (R Z7779 u35 35) u99 99),(R u7 Z1148 7)⟩,⟨(R Z2185 u110 110),(R Z5663 u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3046 121),(R Z6296 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4467 u127 127),Z7362,(R Z515 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5182 u84 84) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2360 62),(R (R Z5752 u102 102) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,(R Z6538 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R Z4636 u117 117),Z7507,(R u7 Z722 7)⟩,⟨Z1741,(R (R Z5300 u56 56) u120 120),Z1741,Z1741⟩,⟨(R Z2581 u58 58),(R Z5824 u117 117),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3570,(R Z6785 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,Z6955,(R u65 Z69 65)⟩,⟨Z1046,Z4986,(R Z7694 u28 28),Z1046⟩,⟨(R u71 Z2018 71),(R Z5602 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2840,(R Z6112 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7149,(R u7 Z337 7)⟩,⟨Z1199,(R Z5107 u84 84),Z7817,Z1199⟩,⟨Z2250,(R Z5689 u117 117),Z2250,Z2250⟩,⟨Z3121,Z6356,Z3121,Z3121⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4520 u102 102) u107 107),(R Z7408 u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1569,Z5239,Z1569,Z1569⟩,⟨Z2417,Z5769,Z2417,Z2417⟩,⟨Z3388,Z6600,Z3388,Z3388⟩⟩,⟨⟨Z782,Z4666,Z7534,Z782⟩,⟨Z1832,Z5516,Z1832,Z1832⟩,⟨Z2611,(R (R Z5844 u56 56) u120 120),Z2611,Z2611⟩,⟨Z3616,Z6813,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3868,Z6986,(R Z166 u12 12)⟩,⟨Z1089,(R Z5006 u102 102),Z7724,Z1089⟩,⟨(R Z2081 u120 120),(R (R Z5621 u107 107) u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2945 57),Z6178,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4243 u56 56) u120 120),(R (R Z7241 u35 35) u99 99),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5141 u84 84) u102 102),Z7842,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),(R Z5712 u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3200 126),Z6408,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z641,Z4559,(R Z7439 u80 80),Z641⟩,⟨Z1637,(R Z5261 u102 102),Z1637,Z1637⟩,⟨Z2472,(R Z5789 u107 107),Z2472,Z2472⟩,⟨Z3455,Z6660,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7578 u28 28),(R u65 Z853 65)⟩,⟨Z1862,(R Z5536 u102 102),Z1862,Z1862⟩,⟨(R Z2664 u99 99),(R (R Z5865 u117 117) u127 127),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3696,(R (R (R Z6841 u28 28) u35 35) u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z6878,(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4915 u84 84),(R (R Z7616 u35 35) u99 99),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5565 u127 127),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z2716 u84 84),(R (R Z6003 u35 35) u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z294,(R Z4052 u84 84),Z7036,Z294⟩,⟨Z1126,(R Z5035 u127 127),(R (R (R Z7751 u28 28) u35 35) u99 99),Z1126⟩,⟨Z2149,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2149,Z2149⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6248,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4412 u56 56) u120 120),(R Z7305 u80 80),(R u26 Z460 26)⟩,⟨Z1476,(R Z5166 u84 84),Z1476,Z1476⟩,⟨Z2334,(R Z5736 u102 102),Z2334,Z2334⟩,⟨Z3319,(R Z6496 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4596 u107 107),Z7489,(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1706 u99 99),Z5285,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2535 121),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,(R (R Z6741 u35 35) u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,Z6930,(R u1 Z40 1)⟩,⟨Z976,Z4971,Z7665,Z976⟩,⟨Z1949,(R Z5587 u102 102),Z1949,Z1949⟩,⟨(R u62 Z2777 62),Z6060,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4116,Z7104,(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5063 u84 84),Z7787,(R u71 Z1163 71)⟩,⟨Z2193,(R Z5668 u117 117),Z2193,Z2193⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6312 u28 28) u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4482,(R (R Z7378 u35 35) u99 99),(R u76 Z576 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),(R Z5756 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3355,(R Z6551 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4642,Z7513,(R u71 Z745 71)⟩,⟨Z1754,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1754,Z1754⟩,⟨(R Z2586 u58 58),(R (R Z5829 u56 56) u120 120),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3577,Z6793,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R (R Z6964 u35 35) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z4991 u102 102),Z7701,Z1054⟩,⟨Z2030,(R Z5606 u102 102),Z2030,Z2030⟩,⟨(R Z2850 u56 56),Z6126,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4186 u84 84) u127 127),(R (R Z7156 u35 35) u99 99),(R u7 Z341 7)⟩,⟨(R Z1207 u56 56),(R (R Z5114 u84 84) u127 127),(R (R Z7823 u35 35) u99 99),(R Z1207 u56 56)⟩,⟨Z2259,Z5696,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6364 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z615,(R Z4528 u102 102),(R Z7418 u80 80),Z615⟩,⟨(R Z1600 u91 91),(R Z5246 u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2431,(R Z5773 u127 127),Z2431,Z2431⟩,⟨Z3417,Z6622,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4681 u56 56) u120 120),(R (R Z7539 u35 35) u99 99),(R u1 Z814 1)⟩,⟨Z1836,(R Z5520 u127 127),Z1836,Z1836⟩,⟨(R Z2634 u35 35),(R (R Z5849 u117 117) u127 127),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3641,Z6818,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z3876,(R Z6993 u28 28),Z194⟩,⟨(R Z1101 u30 30),(R Z5012 u107 107),Z7728,(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),Z5626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),Z6192,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4251 u127 127),(R (R Z7258 u35 35) u99 99),(R u1 Z402 1)⟩,⟨(R u27 Z1359 27),(R (R (R Z5147 u84 84) u102 102) u127 127),Z7848,(R u27 Z1359 27)⟩,⟨Z2295,(R (R Z5716 u102 102) u127 127),Z2295,Z2295⟩,⟨(R u126 Z3206 126),Z6420,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z649,Z4570,(R (R (R Z7454 u35 35) u80 80) u99 99),Z649⟩,⟨(R Z1653 u80 80),(R Z5266 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2485,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2485,Z2485⟩,⟨Z3471,Z6680,Z3471,Z3471⟩⟩,⟨⟨Z864,(R (R Z4719 u117 117) u127 127),Z7584,Z864⟩,⟨(R Z1866 u99 99),(R (R Z5541 u102 102) u127 127),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2669,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2669,Z2669⟩,⟨Z3710,(R (R Z6849 u35 35) u99 99),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R (R Z6856 u35 35) u99 99),(R u1 Z11 1)⟩,⟨Z877,(R (R Z4724 u56 56) u120 120),(R Z7591 u28 28),Z877⟩,⟨Z1876,Z5549,Z1876,Z1876⟩,⟨Z2680,Z5964,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,Z7003,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5018 u56 56) u120 120),(R Z7737 u28 28),Z1108⟩,⟨(R u121 Z2115 121),Z5632,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R (R Z6206 u35 35) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4383,(R (R Z7273 u35 35) u99 99),(R u65 Z422 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z5153 u84 84) u117 117),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2302,(R (R Z5723 u102 102) u107 107),Z2302,Z2302⟩,⟨Z3230,Z6436,Z3230,Z3230⟩⟩,⟨⟨Z654,(R (R Z4579 u56 56) u120 120),(R (R (R Z7461 u35 35) u80 80) u99 99),Z654⟩,⟨(R Z1658 u80 80),Z5271,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z5798 u107 107) u117 117),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3495,Z6702,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z6899,(R u65 Z29 65)⟩,⟨(R u27 Z926 27),Z4927,Z7628,(R u27 Z926 27)⟩,⟨Z1926,(R (R Z5574 u56 56) u120 120),Z1926,Z1926⟩,⟨Z2725,Z6022,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z302 7),(R Z4088 u107 107),Z7059,(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z5041 u127 127),(R Z7763 u28 28),(R u7 Z1135 7)⟩,⟨(R Z2161 u58 58),(R Z5653 u102 102),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R (R Z6268 u35 35) u99 99),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4458 u56 56) u120 120),Z7330,(R u76 Z477 76)⟩,⟨Z1490,(R Z5172 u84 84),Z1490,Z1490⟩,⟨(R Z2345 u110 110),(R (R Z5742 u102 102) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3325,Z6516,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4611 u56 56) u107 107) u120 120),Z7496,(R u7 Z707 7)⟩,⟨Z1723,Z5292,Z1723,Z1723⟩,⟨Z2560,(R (R Z5816 u107 107) u127 127),Z2560,Z2560⟩,⟨Z3550,Z6766,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R Z6940 u80 80),(R u65 Z62 65)⟩,⟨Z986,Z4979,Z7678,Z986⟩,⟨(R u7 Z1987 7),(R Z5594 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2792 62),Z6080,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4153 u84 84) u107 107),Z7126,(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5068 u84 84),Z7796,(R u71 Z1172 71)⟩,⟨Z2212,(R (R Z5676 u107 107) u117 117),Z2212,Z2212⟩,⟨Z3114,(R Z6328 u80 80),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z587 76),Z4494,Z7392,(R u76 Z587 76)⟩,⟨(R u27 Z1558 27),Z5227,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2404,Z5761,Z2404,Z2404⟩,⟨Z3375,(R Z6562 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z754 u80 80),(R Z4658 u117 117),Z7520,(R Z754 u80 80)⟩,⟨Z1762,(R Z5312 u127 127),Z1762,Z1762⟩,⟨Z2598,(R (R Z5835 u56 56) u120 120),Z2598,Z2598⟩,⟨Z3594,(R (R Z6799 u35 35) u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z6972 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u117 117),Z4996,(R (R Z7713 u35 35) u99 99),(R Z1075 u117 117)⟩,⟨(R Z2055 u56 56),Z5611,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6144 u35 35) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4219 u107 107),(R (R (R Z7195 u35 35) u80 80) u99 99),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z7829 u35 35) u99 99),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2279,(R (R Z5704 u117 117) u127 127),Z2279,Z2279⟩,⟨(R u62 Z3181 62),Z6382,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z625,(R (R (R Z4544 u56 56) u102 102) u120 120),(R Z7426 u80 80),Z625⟩,⟨(R (R Z1605 u91 91) u127 127),Z5251,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5782 u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3430,(R (R Z6638 u35 35) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z830 1),(R Z4690 u127 127),(R (R Z7551 u35 35) u99 99),(R u1 Z830 1)⟩,⟨Z1855,Z5527,Z1855,Z1855⟩,⟨Z2644,(R Z5856 u127 127),Z2644,Z2644⟩,⟨Z3672,Z6830,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R (R Z6865 u35 35) u99 99),(R u1 Z17 1)⟩,⟨(R u26 Z884 26),(R Z4730 u127 127),Z7600,(R u26 Z884 26)⟩,⟨Z1888,(R (R Z5555 u107 107) u117 117),Z1888,Z1888⟩,⟨(R Z2687 u56 56),Z5980,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z247,Z3885,(R (R Z7016 u35 35) u99 99),Z247⟩,⟨Z1116,(R Z5023 u107 107),(R Z7742 u28 28),Z1116⟩,⟨(R u121 Z2128 121),Z5636,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),Z6220,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4392,(R (R Z7277 u35 35) u99 99),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5157 u84 84) u107 107),Z1447,Z1447⟩,⟨Z2310,(R (R (R Z5729 u56 56) u102 102) u120 120),Z2310,Z2310⟩,⟨(R Z3234 u64 64),Z6460,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z665,(R Z4586 u127 127),(R (R (R Z7471 u35 35) u80 80) u99 99),Z665⟩,⟨(R u1 Z1678 1),(R Z5276 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2509 57),(R (R Z5803 u107 107) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z6717,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,Z6919,(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z4932,Z7634,(R Z966 u84 84)⟩,⟨Z1936,(R Z5580 u127 127),Z1936,Z1936⟩,⟨Z2735,Z6036,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z4100,(R (R Z7072 u28 28) u80 80),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5050 u127 127),Z7773,(R u7 Z1143 7)⟩,⟨Z2171,(R (R (R Z5660 u56 56) u102 102) u120 120),Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z6284,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4462,Z7337,(R Z491 u90 90)⟩,⟨Z1498,(R (R Z5179 u84 84) u117 117),Z1498,Z1498⟩,⟨(R u62 Z2354 62),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,Z6532,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4620 u107 107) u127 127),(R Z7502 u28 28),(R u7 Z716 7)⟩,⟨Z1732,Z5296,Z1732,Z1732⟩,⟨Z2570,(R (R Z5820 u56 56) u120 120),Z2570,Z2570⟩,⟨Z3566,(R Z6779 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R Z6952 u35 35) u99 99),(R u65 Z66 65)⟩,⟨Z1032,Z4983,(R (R (R Z7690 u28 28) u35 35) u99 99),Z1032⟩,⟨(R u71 Z2007 71),(R (R Z5599 u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2836,Z6100,Z2836,Z2836⟩⟩,⟨⟨Z334,(R Z4172 u84 84),(R Z7136 u28 28),Z334⟩,⟨Z1182,(R (R Z5072 u84 84) u127 127),Z7803,Z1182⟩,⟨Z2245,(R Z5683 u117 117),Z2245,Z2245⟩,⟨Z3118,(R Z6348 u80 80),Z3118,Z3118⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4516 u102 102),(R Z7402 u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1563,(R Z5236 u102 102),Z1563,Z1563⟩,⟨Z2411,Z5766,Z2411,Z2411⟩,⟨Z3384,Z6584,Z3384,Z3384⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4663 u56 56) u120 120),(R Z7527 u28 28),(R Z779 u12 12)⟩,⟨Z1829,Z5513,Z1829,Z1829⟩,⟨Z2607,(R (R Z5840 u56 56) u120 120),Z2607,Z2607⟩,⟨Z3613,(R Z6808 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3863,Z6980,(R Z162 u12 12)⟩,⟨Z1082,(R Z5002 u102 102),(R (R Z7717 u35 35) u99 99),Z1082⟩,⟨(R Z2078 u102 102),(R Z5617 u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2940 57),Z6168,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4239 u117 117),(R (R Z7220 u35 35) u99 99),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5135 u56 56) u84 84) u120 120),Z7834,(R u121 Z1280 121)⟩,⟨(R u76 Z2283 76),(R Z5709 u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3195 126),Z6394,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z632,(R Z4555 u107 107),(R (R Z7434 u28 28) u80 80),Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5258 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R (R Z5786 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3446,(R (R Z6648 u35 35) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),Z4704,Z7561,(R u65 Z847 65)⟩,⟨Z1859,(R (R Z5533 u102 102) u107 107),Z1859,Z1859⟩,⟨Z2661,(R (R Z5860 u56 56) u120 120),Z2661,Z2661⟩,⟨Z3689,Z6837,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z6874,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4911 u84 84),(R (R Z7613 u35 35) u99 99),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,Z5561,Z1897,Z1897⟩,⟨Z2706,(R Z5992 u28 28),Z2706,Z2706⟩⟩,⟨⟨Z270,(R Z3939 u107 107),(R (R Z7021 u35 35) u99 99),Z270⟩,⟨Z1123,Z5030,(R (R (R Z7748 u28 28) u35 35) u99 99),Z1123⟩,⟨Z2143,(R Z5642 u127 127),Z2143,Z2143⟩,⟨(R u121 Z2964 121),(R Z6236 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4406 u117 117),(R Z7295 u80 80),(R u26 Z446 26)⟩,⟨(R Z1471 u30 30),(R (R Z5163 u84 84) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,(R Z5733 u102 102),Z2319,Z2319⟩,⟨(R (R Z3315 u120 120) u127 127),Z6484,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z686,(R Z4592 u107 107),(R Z7483 u80 80),Z686⟩,⟨(R u65 Z1695 65),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R (R Z6724 u35 35) u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,Z6923,(R u1 Z37 1)⟩,⟨Z971,(R Z4936 u127 127),(R Z7643 u28 28),Z971⟩,⟨Z1946,(R (R Z5584 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2744,Z6048,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4111 u56 56) u120 120),(R (R Z7088 u35 35) u99 99),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5055 u56 56) u120 120) u127 127),(R (R Z7780 u35 35) u99 99),(R u7 Z1149 7)⟩,⟨Z2186,Z5665,Z2186,Z2186⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6300 u80 80),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4476,Z7365,(R (R Z545 u91 91) u107 107)⟩,⟨(R u126 Z1536 126),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2362 62),(R Z5753 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,(R (R (R Z6542 u28 28) u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4638 u56 56) u120 120),Z7508,(R u7 Z723 7)⟩,⟨Z1746,Z5301,Z1746,Z1746⟩,⟨(R Z2582 u58 58),(R (R Z5825 u56 56) u120 120),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3572,(R (R (R Z6786 u35 35) u80 80) u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,Z6957,(R u65 Z70 65)⟩,⟨Z1047,(R Z4987 u117 117),(R Z7695 u28 28),Z1047⟩,⟨(R u71 Z2019 71),(R Z5603 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2842,Z6114,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z7153 u35 35) u99 99),(R u7 Z338 7)⟩,⟨Z1203,(R (R Z5111 u84 84) u117 117),(R (R Z7819 u35 35) u99 99),Z1203⟩,⟨Z2253,(R (R Z5690 u56 56) u120 120),Z2253,Z2253⟩,⟨Z3123,Z6360,Z3123,Z3123⟩⟩,⟨⟨Z599,(R Z4523 u102 102),(R Z7409 u80 80),Z599⟩,⟨Z1577,Z5241,Z1577,Z1577⟩,⟨Z2418,(R Z5770 u117 117),Z2418,Z2418⟩,⟨Z3390,(R (R Z6602 u35 35) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R Z783 u12 12),Z4667,Z7535,(R Z783 u12 12)⟩,⟨Z1833,(R Z5517 u117 117),Z1833,Z1833⟩,⟨Z2612,(R Z5846 u127 127),Z2612,Z2612⟩,⟨Z3619,Z6814,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3873,Z6988,(R u76 Z182 76)⟩,⟨(R Z1097 u30 30),(R (R Z5008 u102 102) u117 117),Z7725,(R Z1097 u30 30)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z6180,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4244 u56 56) u120 120),Z7243,(R u1 Z392 1)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z5142 u84 84) u102 102),Z7843,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u76 Z2287 76),(R (R Z5713 u102 102) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3201 126),(R Z6411 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z644,Z4562,(R Z7442 u80 80),Z644⟩,⟨Z1641,(R Z5262 u102 102),Z1641,Z1641⟩,⟨(R Z2475 u64 64),(R Z5790 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3458,Z6664,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7579,(R u65 Z854 65)⟩,⟨Z1863,(R (R Z5538 u102 102) u117 117),Z1863,Z1863⟩,⟨(R Z2665 u99 99),(R (R Z5866 u56 56) u120 120),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3703,(R Z6844 u28 28),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z6879,(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4917 u84 84) u117 117),Z7623,(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5568 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6004 u35 35) u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4076,Z7037,(R Z295 u102 102)⟩,⟨Z1127,Z5036,(R (R (R Z7752 u28 28) u35 35) u99 99),Z1127⟩,⟨Z2151,(R (R Z5649 u117 117) u127 127),Z2151,Z2151⟩,⟨Z3018,Z6252,Z3018,Z3018⟩⟩,⟨⟨(R Z462 u12 12),Z4416,Z7307,(R Z462 u12 12)⟩,⟨Z1481,(R Z5167 u84 84),Z1481,Z1481⟩,⟨Z2336,(R (R Z5737 u102 102) u127 127),Z2336,Z2336⟩,⟨Z3320,Z6500,Z3320,Z3320⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4598 u107 107),Z7490,(R (R Z702 u80 80) u110 110)⟩,⟨Z1712,(R Z5288 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R (R Z5812 u107 107) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z6745,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R Z6934 u80 80),(R u1 Z41 1)⟩,⟨Z977,Z4973,(R (R Z7668 u35 35) u99 99),Z977⟩,⟨Z1950,Z5588,Z1950,Z1950⟩,⟨(R u62 Z2780 62),Z6068,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4118 u127 127),Z7105,(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z5064 u84 84) u107 107),Z7788,(R u71 Z1165 71)⟩,⟨Z2195,(R (R Z5669 u56 56) u120 120),Z2195,Z2195⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6316 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4483,(R (R Z7379 u35 35) u99 99),(R u76 Z580 76)⟩,⟨(R Z1547 u90 90),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2368 62),(R (R Z5757 u107 107) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3357,(R Z6552 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4644,(R (R Z7515 u35 35) u99 99),(R u71 Z746 71)⟩,⟨Z1758,(R Z5308 u117 117),Z1758,Z1758⟩,⟨Z2587,(R Z5831 u127 127),Z2587,Z2587⟩,⟨Z3579,Z6794,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,Z6965,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z4992,Z7703,Z1060⟩,⟨Z2041,(R (R Z5607 u102 102) u127 127),Z2041,Z2041⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6128,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4188 u84 84) u127 127),Z7162,(R u7 Z342 7)⟩,⟨Z1210,(R Z5117 u84 84),(R (R Z7824 u35 35) u99 99),Z1210⟩,⟨Z2263,(R Z5697 u127 127),Z2263,Z2263⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6368,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z618,(R Z4531 u102 102),(R Z7419 u80 80),Z618⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5247 u102 102),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5775 u117 117),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3422,Z6624,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4682 u56 56) u120 120),Z7544,(R u1 Z817 1)⟩,⟨Z1837,(R Z5521 u102 102),Z1837,Z1837⟩,⟨Z2635,(R (R Z5850 u56 56) u120 120),Z2635,Z2635⟩,⟨Z3656,(R (R Z6822 u35 35) u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R (R (R Z6994 u28 28) u35 35) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),Z5014,Z7732,(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),Z5627,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),(R Z6196 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4252 u127 127),Z7261,(R u1 Z405 1)⟩,⟨(R u27 Z1360 27),(R (R Z5148 u84 84) u107 107),Z7849,(R u27 Z1360 27)⟩,⟨Z2296,(R (R Z5718 u102 102) u107 107),Z2296,Z2296⟩,⟨(R u126 Z3208 126),(R (R Z6422 u35 35) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z650,(R Z4575 u117 117),(R Z7456 u80 80),Z650⟩,⟨Z1654,(R (R Z5267 u102 102) u127 127),Z1654,Z1654⟩,⟨Z2486,(R Z5794 u107 107),Z2486,Z2486⟩,⟨Z3472,Z6682,Z3472,Z3472⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z4720 u117 117) u127 127),Z7586,(R u26 Z866 26)⟩,⟨(R Z1868 u99 99),(R Z5542 u107 107),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2670,(R (R Z5871 u117 117) u127 127),Z2670,Z2670⟩,⟨Z3712,Z6851,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37738 ok37738)
