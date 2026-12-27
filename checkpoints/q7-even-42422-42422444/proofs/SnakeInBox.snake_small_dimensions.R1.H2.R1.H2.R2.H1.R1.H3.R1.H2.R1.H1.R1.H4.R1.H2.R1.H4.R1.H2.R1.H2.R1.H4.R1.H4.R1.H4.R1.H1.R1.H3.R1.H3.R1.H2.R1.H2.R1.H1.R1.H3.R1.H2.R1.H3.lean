import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28524 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126453166161960) (lf 90117) (lf 90117)) (node (lf 56627600613411) (lf 8855392013067104190508) (lf 56627600613411) (lf 56627600613411)) (node (lf 121509793849485) (lf 6272568599774962565128) (lf 121509793849485) (lf 121509793849485)) (lf 62129856929839)) (node (node (lf 79174032212100) (lf 1117004867103031372) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 6051198665889813790732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 991329)) (node (node (lf 12013707411) (lf 1008892084880736284) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9150539935839179931724) (lf 1515577) (lf 1515577)) (node (lf 14161633435) (lf 891794094777696276) (lf 14161633435) (lf 14161633435)) (lf 3260715)) (node (node (lf 6862900449933387776138) (lf 12482723880) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412161093) (lf 136355146301546) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789605) (lf 7231871364596804927524) (lf 15369789605) (lf 15369789605)) (lf 3244383))) (node (node (node (lf 1335429) (lf 1116987274916986924) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 136350985551916) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 891787497707929608) (lf 6375989323) (lf 6375989323)) (lf 925807)) (node (node (lf 95118293082253) (lf 14228217940) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550840499) (lf 112162668904506) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 6272586616372495335436) (lf 135804653084887) (lf 135804653084887)) (lf 3227913)) (node (node (lf 14295408787) (lf 102265050841116) (lf 14295408787) (lf 14295408787)) (node (lf 16711622837) (lf 8412679184486756958292) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 6789140491931134230550) (lf 1826911) (lf 1826911)) (lf 3211577)) (node (node (lf 14966579355) (lf 1008922871206674472) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 1103490770289606676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 8781541981979301953572) (lf 16577781927) (lf 16577781927)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 12214919222) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 8265096207105371308084) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7584096333) (lf 8191102041038283653128) (lf 7584096333) (lf 7584096333)) (lf 2023635)) (node (node (lf 1187979) (lf 1080987064931844192) (lf 1187979) (lf 1187979)) (node (lf 99517816152213) (lf 136351925076026) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 6789140486433576091660) (lf 1777753) (lf 1777753)) (lf 3227925)) (node (node (lf 14429642899) (lf 8412724189696705167388) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 8855473099850629562452) (lf 1564735) (lf 1564735)) (node (lf 794713) (lf 855768595756744730) (lf 794713) (lf 794713)) (lf 3211591)) (node (node (lf 12013838499) (lf 1080989262411497512) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 1103490771766001706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16108011748) (lf 8191237165519779430438) (lf 16108011748) (lf 16108011748)) (lf 3187075))) (node (node (node (lf 1105927) (lf 128649974579211) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 1026920777310076982) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 7305793433487435923464) (lf 14430134467) (lf 14430134467)) (lf 16712130775)) (node (node (lf 1140957193) (lf 1117021358502264843) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 1053965465221333064) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384981) (lf 7969885229540465754124) (lf 14564384981) (lf 14564384981)) (lf 3211553)) (node (node (lf 14564139145) (lf 1053936877918584872) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 8855464099248444571744) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 828752495148040224) (lf 15772459235) (lf 15772459235)) (lf 3260753)) (node (node (lf 88255274378863047984037892) (lf 8633913990591875072044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813212455107) (lf 7305541231908302716936) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071986469458493610) (lf 7453376419664914595896) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1008892084880637963)))) (node (node (node (node (lf 155655) (lf 136348770959400) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 8855401020266358947884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097464516) (lf 7969669054559328321544) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192090855)) (node (node (lf 352267) (lf 963886877818667092) (lf 352267) (lf 352267)) (node (lf 16174669997) (lf 128655075131446) (lf 16174669997) (lf 16174669997)) (node (lf 1761367) (lf 7010429357724455305228) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 14161207443) (lf 6641602571436743295004) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 8412724216084984234060) (lf 66524279119913) (lf 66524279119913)) (node (lf 120960373571738) (lf 6789149498030877360148) (lf 120960373571738) (lf 120960373571738)) (lf 3440941)) (node (node (lf 15944730714125) (lf 123151745351720) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 1103472077786349576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 6789167521225479897124) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795))) (node (node (node (lf 1597575) (lf 1026919680415924276) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 100067638165556) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449862223) (lf 6789140484234552836104) (lf 7449862223) (lf 7449862223)) (lf 974947)) (node (node (lf 112711552966797) (lf 1026938371845161046) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 9150539925943575281722) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 7305604284502109274124) (lf 122609976631495) (lf 122609976631495)) (lf 3178765)) (node (node (lf 14295474325) (lf 10469572636) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 117661971955796) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321431) (lf 7453232285785140805654) (lf 15101321431) (lf 15101321431)) (lf 3473723)) (node (node (lf 158331889221648) (lf 1080980466318344232) (lf 158331889221648) (lf 158331889221648)) (node (lf 56630687899719) (lf 134701180551200) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 7453250308979743342630) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 12483387450) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 8412724202890844700724) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644405983100600336) (lf 7231889363602151653384) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 1728691)) (node (node (lf 1695889) (lf 15033171979) (lf 1695889) (lf 1695889)) (node (lf 1098977826827436180) (lf 963886874261880904) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348809) (lf 6789149493632830849036) (lf 53332287348809) (lf 53332287348809)) (lf 3277079)) (node (node (lf 100615985488019) (lf 8486529180390187106332) (lf 100615985488019) (lf 100615985488019)) (node (lf 174826577117230) (lf 9150666041026793046100) (lf 174826577117230) (lf 174826577117230)) (node (lf 123710025212121) (lf 6125057707475405668378) (lf 123710025212121) (lf 123710025212121)) (lf 3342663)) (node (node (lf 15235080355) (lf 16107044904) (lf 15235080355) (lf 15235080355)) (node (lf 5973286983) (lf 1103500669115629636) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 7969903258232626429990) (lf 1925227) (lf 1925227)) (lf 3178881))) (node (node (node (lf 581639) (lf 1138760) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 8781532959386884407304) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 139273) (lf 1117024658043895920) (lf 139273) (lf 139273)) (node (lf 105015642841239) (lf 1053967664244621384) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 6272586620770541846548) (lf 136904298930389) (lf 136904298930389)) (lf 3195173)) (node (node (lf 972878684649324680) (lf 1026919677798285352) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161584323) (lf 128657893703776) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 828753594659684384) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 125906229436579) (lf 1026915279751938092) (lf 125906229436579) (lf 125906229436579)) (node (lf 15772262603) (lf 666607513789169672) (lf 15772262603) (lf 15772262603)) (node (lf 15906726117) (lf 7969903268128231079992) (lf 15906726117) (lf 15906726117)) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 94567060275244) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 123156845821996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 6272586614173472079880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131407411994799)) (node (node (lf 1400971) (lf 1035944471588290644) (lf 1400971) (lf 1400971)) (node (lf 16174653585) (lf 954865381221662778) (lf 16174653585) (lf 16174653585)) (node (lf 47834326425623) (lf 7969660049559096819724) (lf 47834326425623) (lf 47834326425623)) (lf 3260675)) (node (node (lf 1220629) (lf 8412526031313100505116) (lf 1220629) (lf 1220629)) (node (lf 1405189058262892584) (lf 9150611993433217990732) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1810637) (lf 7231952420594004721684) (lf 1810637) (lf 1810637)) (lf 3375413)) (node (node (lf 1279039888305586188) (lf 589864) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377182403) (lf 1103490769484300296) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 7453313358275015016484) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424613))) (node (node (node (lf 1335443) (lf 12080021515) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 954862082686779444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 8191093033839028895752) (lf 14966972615) (lf 14966972615)) (lf 811059)) (node (node (lf 7527046286980976582794) (lf 1117010364661170262) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6863008549520194945170) (lf 117660227125306) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068439) (lf 765688905285763084) (lf 135804653068439) (lf 135804653068439)) (lf 3326221)) (node (node (lf 7822230220957683957892) (lf 8265096193911231774748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 8855446078252865290324) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967038111) (lf 7305739397988488773654) (lf 14967038111) (lf 14967038111)) (lf 3309887)) (node (node (lf 158336117121040) (lf 1026938369496236072) (lf 158336117121040) (lf 158336117121040)) (node (lf 98531217821735768159698950) (lf 1103486373316771876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 7305739406784581795878) (lf 135805189808295) (lf 135805189808295)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 116553870278667) (lf 13221568645) (lf 13221568645)) (node (lf 164929764360204) (lf 126455917625396) (lf 164929764360204) (lf 164929764360204)) (node (lf 1728595) (lf 7231952413996934955016) (lf 1728595) (lf 1728595)) (lf 2007253)) (node (node (lf 1302663) (lf 1080989264223535204) (lf 1302663) (lf 1302663)) (node (lf 34638441930775) (lf 1080980466318344264) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 7969759128750899150860) (lf 66526963769429) (lf 66526963769429)) (lf 3195163)) (node (node (lf 12416376981) (lf 9150638988642703196188) (lf 12416376981) (lf 12416376981)) (node (lf 12819292335) (lf 9150593984532266614870) (lf 12819292335) (lf 12819292335)) (node (lf 15101313240) (lf 6789149501329412243482) (lf 15101313240) (lf 15101313240)) (lf 3375437)) (node (node (lf 1351717) (lf 8264952087519248678956) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 5534653800828964536328) (lf 4899512329) (lf 4899512329)) (node (lf 1630361895557480490) (lf 7969885246033140170794) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136348502523915))) (node (node (node (lf 1630343) (lf 1008918473160097803) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 9150539923744552026166) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 8781541966586139164680) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16712130777)) (node (node (lf 1187977) (lf 16644104312) (lf 1187977) (lf 1187977)) (node (lf 135802505322647) (lf 1080992560946430024) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454570708) (lf 7305604288900155785236) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227943)) (node (node (lf 10404224881745549475850) (lf 963870381587218472) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15235342531) (lf 9150639028225121796196) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 882806686598234144) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 125906229436549) (lf 7896125292435443646508) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634004080183119200394) (lf 7231790284410349322248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177933) (lf 7305793463174249873470) (lf 16175177933) (lf 16175177933)) (lf 112159246352424)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936877918584843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 9150638997438796218412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 647239) (lf 747672307484590088) (lf 647239) (lf 647239)) (lf 1080995317913600174)) (node (node (lf 80999653353768227677749252) (lf 1117009264881107028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 1116994970222919738) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 6789077436038792790028) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3350935)) (node (node (lf 10182981046450943836164) (lf 100066027552796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 9150666036628746534988) (lf 1515703) (lf 1515703)) (node (lf 15101304989) (lf 7453376399873705295892) (lf 15101304989) (lf 15101304989)) (lf 3506485)) (node (node (lf 990878240020267148) (lf 1080976068271767592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1103490769752735756) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847527) (lf 7305766427282834440228) (lf 16577847527) (lf 16577847527)) (lf 3359079))) (node (node (node (lf 1089541) (lf 1008906381149601846) (lf 1089541) (lf 1089541)) (node (lf 102816082649251) (lf 12080185396) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302231113) (lf 7231871349203642138632) (lf 5302231113) (lf 5302231113)) (lf 2007267)) (node (node (lf 385035) (lf 1026943869671735392) (lf 385035) (lf 385035)) (node (lf 11363446580124630417428) (lf 125356808634426) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061571222) (lf 891789696731185164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 10256777044238822162438) (lf 8412679153700431380508) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104466155454618) (lf 8855464092651374805076) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690018337) (lf 738675003700281370) (lf 53332690018337) (lf 53332690018337)) (lf 3195205)) (node (node (lf 2886000675) (lf 1080987063388209192) (lf 2886000675) (lf 2886000675)) (node (lf 963883583311200390) (lf 1103512761596231716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712081639) (lf 8781478932684030279718) (lf 16712081639) (lf 16712081639)) (lf 3408249))) (node (node (node (lf 11074183301) (lf 125353386082376) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 837769591081353270) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 8191183105831576469512) (lf 14430150867) (lf 14430150867)) (lf 8121147447)) (node (node (lf 1695903) (lf 15301640203) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 1026938369496236104) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449987498056) (lf 7305793435686459179020) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3440925)) (node (node (lf 14564139159) (lf 837764092583575592) (lf 14564139159) (lf 14564139159)) (node (lf 1564857) (lf 126458199326806) (lf 1564857) (lf 1564857)) (node (lf 7181492323) (lf 7305739400187512029210) (lf 7181492323) (lf 7181492323)) (lf 3539277)) (node (node (lf 55528357437477) (lf 819749695013699628) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175202411205714526218) (lf 6124949611188743929864) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407411765419) (lf 7453367412465659838520) (lf 131407411765419) (lf 131407411765419)) (lf 954848891969896476))) (node (node (node (lf 9740205138888510980100) (lf 1080976069815566412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1958063) (lf 117659958689846) (lf 1958063) (lf 1958063)) (node (lf 121510599237829) (lf 8781650052977196253192) (lf 121510599237829) (lf 121510599237829)) (lf 2007261)) (node (node (lf 1812127763) (lf 810733698323644444) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 16107044936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832787611) (lf 765693303332274196) (lf 14832787611) (lf 14832787611)) (lf 3457321)) (node (node (lf 102814874558611) (lf 12214255656) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 131956831289446) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 891820483057057824) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211609)) (node (node (lf 1026919682161262724) (lf 112161729380396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 42336231399437) (lf 8191020976244990836744) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 7969903274725300846660) (lf 15906480301) (lf 15906480301)) (lf 123154362794024))))) (node (node (node (node (node (lf 155653) (lf 128652189450280) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 9150539918246993887276) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871693) (lf 7231799291609604079624) (lf 130305886871693) (lf 130305886871693)) (lf 62129856897071)) (node (node (lf 1138699) (lf 13691314252) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 8855464076158700388406) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 6124985642184786214924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 925793)) (node (node (lf 14161191059) (lf 1026906483658653724) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 116561923440716) (lf 31339772813353) (lf 31339772813353)) (node (lf 122060556353738) (lf 972858889278324756) (lf 122060556353738) (lf 122060556353738)) (lf 3309867)) (node (node (lf 1286173) (lf 112155286896680) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 136355548954736) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 7453232293481722200100) (lf 15906676933) (lf 15906676933)) (lf 3277151))) (node (node (node (lf 1597573) (lf 11543830572) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 8264961099116549947444) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449731147) (lf 972852292208558088) (lf 7449731147) (lf 7449731147)) (lf 16175194349)) (node (node (lf 112710479126669) (lf 1008923973335646294) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170915) (lf 7896161328929044070458) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 6789095450437302304780) (lf 122610110881943) (lf 122610110881943)) (lf 3260681)) (node (node (lf 117108525670547) (lf 954848888547246108) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 8634040113371674230868) (lf 16711622837) (lf 16711622837)) (node (lf 1576312652513853518) (lf 6272640665065582018582) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3227961)) (node (node (lf 12819095703) (lf 1026937269984591912) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1103503964429336596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 8191327236412815376420) (lf 15503777959) (lf 15503777959)) (lf 3539307))) (node (node (node (lf 1409392645) (lf 1116994971229945914) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 8412670159695316156468) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096329) (lf 8781397851398063046664) (lf 7584096329) (lf 7584096329)) (lf 2023603)) (node (node (lf 1187975) (lf 1117015861950873696) (lf 1187975) (lf 1187975)) (node (lf 101716973625493) (lf 954875276826345544) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 7231862344203410636812) (lf 53332287348821) (lf 53332287348821)) (lf 3162391)) (node (node (lf 12282224791) (lf 8855446047466539712540) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148527) (lf 126458065109076) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288929) (lf 882790193923620890) (lf 6510288929) (lf 6510288929)) (lf 3227975)) (node (node (lf 15235063971) (lf 1117018059967332392) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 1103500667370799146) (lf 4899528773) (lf 4899528773)) (node (lf 16644882660) (lf 7453376409769309945894) (lf 16644882660) (lf 16644882660)) (lf 3219847))) (node (node (node (lf 73735) (lf 131950455947336) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 12214403126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 7453367386077380771848) (lf 14430134419) (lf 14430134419)) (lf 16712130743)) (node (node (lf 2214731789) (lf 1117021359777448042) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 1080987063388209224) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 7305586274501646270484) (lf 136904298930391) (lf 136904298930391)) (lf 3244321)) (node (node (lf 101165137297544) (lf 1116987273641295912) (lf 101165137297544) (lf 101165137297544)) (node (lf 5033746499) (lf 125359358771296) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 882795691481792544) (lf 15369789635) (lf 15369789635)) (lf 3293521)) (node (node (lf 88255274414891845003001860) (lf 102266124582956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 7453115184498247565320) (lf 13893214411) (lf 13893214411)) (node (lf 1062978719843958954) (lf 7969885253729721565240) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1116978478555529244)))) (node (node (node (node (lf 548871) (lf 1105960) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 117659287601196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 8781325793804024987656) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507192090831)) (node (node (lf 614411) (lf 1008922873824018516) (lf 614411) (lf 614411)) (node (lf 1974447) (lf 131953610063926) (lf 1974447) (lf 1974447)) (node (lf 52232775721031) (lf 7231790286609372577804) (lf 52232775721031) (lf 52232775721031)) (lf 3219847)) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423445291048) (lf 9150593979034708475980) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 122059885199514) (lf 7305658332095684329492) (lf 122059885199514) (lf 122059885199514)) (lf 3457325)) (node (node (lf 18143888187405) (lf 125351037042728) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 1103475376321282056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 7010528450110397169700) (lf 1892455) (lf 1892455)) (lf 3342691))) (node (node (node (lf 1204363) (lf 1116991672695062580) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8855274923874838855732) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 7231862342004387381256) (lf 13893198023) (lf 13893198023)) (lf 974931)) (node (node (lf 6346382602072256233604) (lf 1035945571099918422) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 7969687071156861091852) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 12147925125) (lf 8265060165114212745244) (lf 12147925125) (lf 12147925125)) (node (lf 1414164371814629418) (lf 8412724220483030745172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321423) (lf 8781397859094644441110) (lf 15101321423) (lf 15101321423)) (lf 3522875)) (node (node (lf 1297089471455658000) (lf 1117009263874179112) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98530627489893313900199942) (lf 134703462531104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 8781415882289246978086) (lf 135805726941383) (lf 135805726941383)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 112159246352456) (lf 9463472261) (lf 9463472261)) (node (lf 164929764409380) (lf 123157382692916) (lf 164929764409380) (lf 164929764409380)) (node (lf 12396716463577138528272) (lf 7305676339897124077576) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 1108019663920054450)) (node (node (lf 1302667) (lf 15033524320) (lf 1302667) (lf 1302667)) (node (lf 1098979476296204436) (lf 1008922871206674504) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769431) (lf 7231871351402665394188) (lf 66526963769431) (lf 66526963769431)) (lf 3293463)) (node (node (lf 118209782145171) (lf 125354795368476) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325111) (lf 131955623329876) (lf 12819325111) (lf 12819325111)) (node (lf 123709958095064) (lf 6272631660065350516762) (lf 123709958095064) (lf 123709958095064)) (lf 3162443)) (node (node (lf 12013887651) (lf 16643981352) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 1103500669249847366) (lf 4899528713) (lf 4899528713)) (node (lf 61030076604459) (lf 8191264187117543702566) (lf 61030076604459) (lf 61030076604459)) (lf 112159246352395))) (node (node (node (lf 1122439) (lf 954875280248963148) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369477) (lf 7453376393276635529224) (lf 48933972369477) (lf 48933972369477)) (lf 1117028512710705334)) (node (node (lf 270353) (lf 16107233392) (lf 270353) (lf 270353)) (node (lf 100617327796375) (lf 1117018059967332424) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 6789095454835348815892) (lf 15101272277) (lf 15101272277)) (lf 3260709)) (node (node (lf 118759605059720) (lf 1116991671687872552) (lf 118759605059720) (lf 118759605059720)) (node (lf 15235326147) (lf 9150666047623862812768) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 882796790993436704) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 99517413499013) (lf 1116987273641525292) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206509461699) (lf 6124985639985762959368) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726093) (lf 8781560007372927746104) (lf 15906726093) (lf 15906726093)) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 918828887084204043) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 9150611975841031946284) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097415308) (lf 7231817306008113594376) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1080995317913796814)) (node (node (lf 1663115) (lf 1053958868151468043) (lf 1663115) (lf 1663115)) (node (lf 1974417) (lf 963872580610621498) (lf 1974417) (lf 1974417)) (node (lf 52232641372183) (lf 8191020978444014092300) (lf 52232641372183) (lf 52232641372183)) (lf 3285391)) (node (node (lf 46732801122323) (lf 9150395794262824747036) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416639157) (lf 125358016593996) (lf 12416639157) (lf 12416639157)) (node (lf 1810589) (lf 7305739396888977145876) (lf 1810589) (lf 1810589)) (lf 3391797)) (node (node (lf 86321998758028) (lf 954875276826345512) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 1103463281961631756) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911075) (lf 7969822192339821985828) (lf 16040911075) (lf 16040911075)) (lf 3457381))) (node (node (node (lf 1597587) (lf 12080734260) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1008905279020531764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 8781388844198808289288) (lf 16040714439) (lf 16040714439)) (lf 679987)) (node (node (lf 7527046286980775231620) (lf 14362402902) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 828739301008474124) (lf 135804116066455) (lf 135804116066455)) (lf 3162383)) (node (node (lf 1237015) (lf 9150539909450900865052) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 9150593983432754987092) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926440472734) (lf 8191183113528157863958) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3350935)) (node (node (lf 1335331) (lf 1080981565829988392) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 1103489671851704356) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 7453313359374526644262) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506547))) (node (node (node (lf 10000375941) (lf 117656804573256) (lf 10000375941) (lf 10000375941)) (node (lf 11611234469) (lf 128654940913716) (lf 11611234469) (lf 11611234469)) (node (lf 5839167571) (lf 7305739390291907379208) (lf 5839167571) (lf 5839167571)) (lf 2007221)) (node (node (lf 1433735) (lf 1117018060974129252) (lf 1433735) (lf 1433735)) (node (lf 31339772698647) (lf 1117009263874179144) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 7231952416195958210572) (lf 66526426865737) (lf 66526426865737)) (lf 3244315)) (node (node (lf 14563860629) (lf 128653330300956) (lf 14563860629) (lf 14563860629)) (node (lf 12819292319) (lf 123159664394326) (lf 12819292319) (lf 12819292319)) (node (lf 15101296856) (lf 7231871359099246788634) (lf 15101296856) (lf 15101296856)) (lf 3440973)) (node (node (lf 29139809902627) (lf 8412526040109193527340) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166948361) (lf 5682227753418909384712) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900137643) (lf 8781541985277836836906) (lf 130307900137643) (lf 130307900137643)) (lf 85771235426332))) (node (node (node (lf 1122313) (lf 1026932874287022156) (lf 1122313) (lf 1122313)) (node (lf 1433771) (lf 116560447045686) (lf 1433771) (lf 1433771)) (node (lf 12544182333624451366932) (lf 7969903241739952013320) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16711884985)) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 1117021358502264904) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967087307) (lf 7969687075554907602964) (lf 14967087307) (lf 14967087307)) (lf 3260711)) (node (node (lf 1270030489893355530) (lf 1008906378532012072) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 14161633475) (lf 128658162139236) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542276) (lf 891813885987192864) (lf 195719848542276) (lf 195719848542276)) (lf 3359063)) (node (node (lf 810742502000967812) (lf 8412634126500250615852) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 7305577260705321746440) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 7969885257028256448574) (lf 16175177901) (lf 16175177901)) (lf 112155286634507)))) (node (node (node (node (lf 1106053) (lf 1080958477629521964) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 128654404042796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 778319) (lf 765686706262507528) (lf 778319) (lf 778319)) (lf 1080995317645164718)) (node (node (lf 81000833945388945089052676) (lf 1117009265149542484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 12482838586) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 7231799293808627335180) (lf 122610110882003) (lf 122610110882003)) (lf 3514795)) (node (node (lf 10182981059645083369476) (lf 837755297430192156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 131955086458956) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 7969885233938512265236) (lf 14832804045) (lf 14832804045)) (lf 3522869)) (node (node (lf 120956816359564) (lf 1117004865827602472) (lf 120956816359564) (lf 120956816359564)) (node (lf 1026937276964839618) (lf 1103500665357533196) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911047) (lf 7305793448880598712356) (lf 16040911047) (lf 16040911047)) (lf 3408231))) (node (node (node (lf 872488965) (lf 1035927978913873974) (lf 872488965) (lf 872488965)) (node (lf 129205167022243) (lf 7822338320538517733428) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510207049) (lf 7305658325498614562824) (lf 6510207049) (lf 6510207049)) (lf 2007251)) (node (node (lf 385031) (lf 1035951068658057312) (lf 385031) (lf 385031)) (node (lf 1387137825643986964) (lf 9150639005135377612858) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076770979996205891734) (lf 972854491231813644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455)) (node (node (lf 1252047979033059334) (lf 8855401011470265925660) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 104466155389082) (lf 9150611997831264501844) (lf 104466155389082) (lf 104466155389082)) (node (lf 794719) (lf 747682203089240090) (lf 794719) (lf 794719)) (lf 3227973)) (node (node (lf 6644097059) (lf 1117015860944044072) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 1103483074916057126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712081637) (lf 7305793449980110340134) (lf 16712081637) (lf 16712081637)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 125351037042699) (lf 13221666949) (lf 13221666949)) (node (lf 11611185293) (lf 8412553067204515938358) (lf 11611185293) (lf 11611185293)) (node (lf 1745107) (lf 8781478916191355863048) (lf 1745107) (lf 1745107)) (lf 7986798679)) (node (node (lf 1695919) (lf 1053968765702455398) (lf 1695919) (lf 1695919)) (node (lf 93696104730989123407855654) (lf 1053959967663112264) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449987481672) (lf 7453367388276404027404) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3490077)) (node (node (lf 12416360585) (lf 94562832187432) (lf 12416360585) (lf 12416360585)) (node (lf 1556664) (lf 9150639020528540401750) (lf 1556664) (lf 1556664)) (node (lf 7181459491) (lf 7969885237237047148570) (lf 7181459491) (lf 7181459491)) (lf 3178833)) (node (node (lf 29139809902597) (lf 8412535047308448284716) (lf 29139809902597) (lf 29139809902597)) (node (lf 99740291179273090748661770) (lf 6272523563778688778248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 7969876246530466807864) (lf 129207851638955) (lf 129207851638955)) (lf 963856091224653852))) (node (node (node (lf 79791760605864921497911300) (lf 1080976068271767563) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 8412724203990356328502) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 5534689831825006821388) (lf 119311307415701) (lf 119311307415701)) (lf 1941725)) (node (node (lf 3422740499) (lf 819740897712603164) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 16643981384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832722075) (lf 828743699054985236) (lf 14832722075) (lf 14832722075)) (lf 3162411)) (node (node (lf 12550643867) (lf 102259413696552) (lf 12550643867) (lf 12550643867)) (node (lf 42336097181763) (lf 136354877866086) (lf 42336097181763) (lf 42336097181763)) (node (lf 195719848296484) (lf 972886377069330464) (lf 195719848296484) (lf 195719848296484)) (lf 3227993)) (node (node (lf 8412526040113556504708) (lf 7896161321232462676012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167947789) (lf 675614713043927048) (lf 5167947789) (lf 5167947789)) (node (lf 8855504637150434525356) (lf 8191264204709729747014) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 123154631229480))))) (node (node (node (node (node (lf 286725) (lf 131950455947304) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 116559775957036) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793800333) (lf 7305586267904576503816) (lf 121509793800333) (lf 121509793800333)) (lf 13503521126143398363182)) (node (node (lf 106507) (lf 13690830859) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 6272559594774731063308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 211114286514272)) (node (node (lf 10403111059) (lf 1116978477548240924) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 8412679180088710447180) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060556353690) (lf 6789140490831622602772) (lf 122060556353690) (lf 122060556353690)) (lf 3375405)) (node (node (lf 18143888236565) (lf 116553870278696) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 1103463281693196296) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 8191102056431446442020) (lf 15906676901) (lf 15906676901)) (lf 3318163))) (node (node (node (lf 1204359) (lf 11543085067) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 8412535051706494795828) (lf 31338833158153) (lf 31338833158153)) (node (lf 6375989319) (lf 6125057697579801018376) (lf 6375989319) (lf 6375989319)) (lf 1974511)) (node (node (lf 112710479093893) (lf 1008923970718318603) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 8265096210403906191418) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 7010456379322219577356) (lf 135804250415303) (lf 135804250415303)) (lf 3293449)) (node (node (lf 10537312389) (lf 1008892084880998428) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 8855401042256591503444) (lf 2039993) (lf 2039993)) (node (lf 192420978090062) (lf 6789149499130388987926) (lf 192420978090062) (lf 192420978090062)) (lf 3277113)) (node (node (lf 14966579351) (lf 1035944469373550632) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 1103472078725873686) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143526599) (lf 6789167522324991524902) (lf 131407143526599) (lf 131407143526599)) (lf 3162479))) (node (node (node (lf 2483134469) (lf 1116994971498381370) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 116560312827956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510157841) (lf 6789167505832317108232) (lf 6510157841) (lf 6510157841)) (lf 1859795)) (node (node (lf 1302673) (lf 1117015862219309152) (lf 1302673) (lf 1302673)) (node (lf 1098979476296319140) (lf 1117004865827602504) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106603593) (lf 7969732107153134878732) (lf 48934106603593) (lf 48934106603593)) (lf 3211543)) (node (node (lf 14429708439) (lf 9150593952646429409308) (lf 14429708439) (lf 14429708439)) (node (lf 1432179320012849198) (lf 9150639019429028773972) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6510288929) (lf 891797393312579610) (lf 6510288929) (lf 6510288929)) (lf 3260743)) (node (node (lf 11476983971) (lf 15301640232) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 1103490772705525816) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644964582) (lf 7969885243834116915238) (lf 16644964582) (lf 16644964582)) (lf 3416479))) (node (node (node (lf 188423) (lf 136347495497739) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 7822338321638029361206) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 7969876220142187741192) (lf 1728707) (lf 1728707)) (lf 16577781975)) (node (node (lf 139277) (lf 15704342539) (lf 139277) (lf 139277)) (node (lf 135802102669479) (lf 1117015860944044104) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 6051225691885624573972) (lf 15101272279) (lf 15101272279)) (lf 3277089)) (node (node (lf 118757323341960) (lf 11543085096) (lf 118757323341960) (lf 118757323341960)) (node (lf 13356277955) (lf 9150621011627589025888) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 891802890870751264) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 99517413499043) (lf 954857684640268332) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980291) (lf 5534689829625983565832) (lf 13758980291) (lf 13758980291)) (node (lf 1071985919098699946) (lf 8191246182614638837816) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1116978478823964700)))) (node (node (node (node (lf 155659) (lf 327691) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 8412724198492798189612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062962225558880396) (lf 693629111553441800) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507192090799)) (node (node (lf 1155211) (lf 1008922874092453972) (lf 1155211) (lf 1155211)) (node (lf 1417361) (lf 136351656640566) (lf 1417361) (lf 1417361)) (node (lf 52232775720983) (lf 7305577262904345001996) (lf 52232775720983) (lf 52232775720983)) (lf 3227907)) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262908980) (lf 123158993305676) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1843421) (lf 6789167512429386874900) (lf 1843421) (lf 1843421)) (lf 3506477)) (node (node (lf 1279039888305635348) (lf 128649974579240) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681115943860034904068) (lf 1103483072902791176) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 7231952429390097743908) (lf 61029808136231) (lf 61029808136231)) (lf 3375461))) (node (node (node (lf 1335435) (lf 1116991672963498036) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 102266661453876) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 7305649318299359805448) (lf 14966972619) (lf 14966972619)) (lf 974899)) (node (node (lf 7526974222789667537028) (lf 1080981567373705302) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 8855401027962940342330) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 738667307118886924) (lf 135804653068487) (lf 135804653068487)) (lf 3244301)) (node (node (lf 14295408773) (lf 112160655638556) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371814629402) (lf 8486511196778003169364) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321375) (lf 6789167513528898502678) (lf 15101321375) (lf 15101321375)) (lf 3162431)) (node (node (lf 158336117121052) (lf 14227767336) (lf 158336117121052) (lf 158336117121052)) (node (lf 98531217785703672605851654) (lf 1103473179177041956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 7010591501604692099110) (lf 135805726941351) (lf 135805726941351)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 112155286896651) (lf 10000343173) (lf 10000343173)) (node (lf 164929764409356) (lf 9150611980239078457396) (lf 164929764409356) (lf 164929764409356)) (node (lf 12396716473472877428752) (lf 7969759126551875895304) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 2040053)) (node (node (lf 1433739) (lf 1035953267681312868) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1026937269984591944) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 7231889365801174908940) (lf 66526426882121) (lf 66526426882121)) (lf 3326231)) (node (node (lf 7896026205551422750854) (lf 8855473069064303984668) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325103) (lf 136353669906516) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095064) (lf 6789140494130157486106) (lf 123709958095064) (lf 123709958095064)) (lf 3195211)) (node (node (lf 15235113123) (lf 6862999537914772619308) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1103512763877933126) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098538) (lf 8191327237512327004198) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116557292929035))) (node (node (node (lf 1237127) (lf 954875276826345483) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 8634031089679745056822) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 7969885227341442498568) (lf 48933972254741) (lf 48933972254741)) (lf 2039929)) (node (node (lf 9731940489) (lf 16107044875) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 15301640264) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 7010456383720266088468) (lf 16711885013) (lf 16711885013)) (lf 3309861)) (node (node (lf 118759605043336) (lf 12080021544) (lf 118759605043336) (lf 118759605043336)) (node (lf 13624729795) (lf 131956428636256) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 891803990382395424) (lf 15772442819) (lf 15772442819)) (lf 3473749)) (node (node (lf 125906229502117) (lf 11543314476) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772278987) (lf 6789068426640514777096) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 8191327247407931654200) (lf 15906726061) (lf 15906726061)) (lf 94560953106443)))) (node (node (node (node (lf 548883) (lf 954857688062918700) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 125355869110316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 7305604282303086018568) (lf 1695823) (lf 1695823)) (lf 1080995317913796782)) (node (node (lf 1155085) (lf 1080980467862077524) (lf 1155085) (lf 1155085)) (node (lf 131953073684624) (lf 1008908577555415098) (lf 131953073684624) (lf 131953073684624)) (node (lf 65426780905495) (lf 8781316788803793485836) (lf 65426780905495) (lf 65426780905495)) (lf 3318163)) (node (node (lf 46732801187861) (lf 98966515908636) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 9150639015030982262860) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 7305766418486741418004) (lf 15101305045) (lf 15101305045)) (lf 3424565)) (node (node (lf 120956816408724) (lf 1008918473160097832) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111747289221) (lf 1103472078054785036) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 8191183121224739258404) (lf 15504007367) (lf 15504007367)) (lf 3506533))) (node (node (node (lf 1597603) (lf 100064618414134) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 1026919677798449204) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 6272640657369000624136) (lf 16040845519) (lf 16040845519)) (lf 1666396739890462770)) (node (node (lf 385041) (lf 1026943869403299936) (lf 385041) (lf 385041)) (node (lf 1387139475112869924) (lf 8855464078357723643962) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076798002144061571270) (lf 855760899175350284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 1252030384766599174) (lf 116558702215196) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015911211163) (lf 123159530176596) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 7305793441184017317910) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 2617548835) (lf 14362001448) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1103490771363348516) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175128805) (lf 7969822193439333613606) (lf 16175128805) (lf 16175128805)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 123154362794056) (lf 11074117765) (lf 11074117765)) (node (lf 11611234445) (lf 131953475846196) (lf 11611234445) (lf 11611234445)) (node (lf 5839151171) (lf 7453313342881852227592) (lf 5839151171) (lf 5839151171)) (lf 8121147495)) (node (node (lf 1695879) (lf 1117018061242564708) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 14227767368) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 7305739392490930634764) (lf 66526963769417) (lf 66526963769417)) (lf 3277083)) (node (node (lf 12416376969) (lf 131951865233436) (lf 12416376969) (lf 12416376969)) (node (lf 105015911309487) (lf 8855464093750886432854) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 7453232287984164061210) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 29140078370853) (lf 9150395803058917769260) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286921) (lf 630578716770140168) (lf 5973286921) (lf 5973286921)) (node (lf 131407411962059) (lf 7305766438277950718008) (lf 131407411962059) (lf 131407411962059)) (lf 810733704162213916))) (node (node (node (lf 40134926016521) (lf 1035940073541779532) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433767) (lf 8265105215404137693238) (lf 1433767) (lf 1433767)) (node (lf 1531270608053633044) (lf 8191327221019652587528) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1121531563521802424)) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 15704342600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967087259) (lf 738671705165398036) (lf 14967087259) (lf 14967087259)) (lf 3309863)) (node (node (lf 1270046982567772170) (lf 1026920777309929512) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 15235375299) (lf 131956697071716) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542244) (lf 972878680487821344) (lf 195719848542244) (lf 195719848542244)) (lf 3408215)) (node (node (lf 1026919682631049378) (lf 8633995055385167888428) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5167996997) (lf 7453151213295266594824) (lf 5167996997) (lf 5167996997)) (node (lf 15906676941) (lf 7969885260326791331908) (lf 15906676941) (lf 15906676941)) (lf 116557292929064)))) (node (node (node (node (lf 1138821) (lf 1080958476085461003) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 9150666019036560490540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 909391) (lf 828737101985218568) (lf 909391) (lf 909391)) (lf 1076488969238724782)) (node (node (lf 81000834017446539126980612) (lf 14228185172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 7822338323837052616762) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 6051225687487578062860) (lf 119311441748167) (lf 119311441748167)) (lf 3178761)) (node (node (lf 10537312403) (lf 7527109337371195686940) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 136353133035596) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 891795194289324054) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 10671579287) (lf 13690830888) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 1103473178103300116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911015) (lf 7969876235535350530084) (lf 16040911015) (lf 16040911015)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 1080963975187660854) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 9150503893848021368884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510190665) (lf 7453232278088559411208) (lf 6510190665) (lf 6510190665)) (lf 2007219)) (node (node (lf 647215) (lf 1053965465221333003) (lf 647215) (lf 647215)) (node (lf 1387139475112755220) (lf 9150666026733141884986) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798002144061472918) (lf 6125057699778824273932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326223)) (node (node (lf 10256777044238822162438) (lf 9150548916650155622428) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 102816283967642) (lf 125358553464916) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510338081) (lf 765696601867157530) (lf 6510338081) (lf 6510338081)) (lf 3342661)) (node (node (lf 11208532131) (lf 15033172008) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 1103490771497566246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549855972) (lf 7453367402570055188518) (lf 136355549855972) (lf 136355549855972)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 125353654517832) (lf 13221798021) (lf 13221798021)) (node (lf 15906218149) (lf 9150422830154240180278) (lf 15906218149) (lf 15906218149)) (node (lf 14295916739) (lf 7231979435594699227144) (lf 14295916739) (lf 14295916739)) (lf 7986667575)) (node (node (lf 7600842271574581133446) (lf 1080990363466727526) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 1117010363385823304) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 7969876222341210996748) (lf 123709622509781) (lf 123709622509781)) (lf 3522845)) (node (node (lf 14563844233) (lf 954857684640038952) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 131955757547606) (lf 1597507) (lf 1597507)) (node (lf 106993846205060452603936802) (lf 747687700647411744) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3211601)) (node (node (lf 55528894308389) (lf 100067101294636) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175328513094859710474) (lf 6789032397843495747592) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1071986469458690250) (lf 8191237175415384080440) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 963856091493089308))) (node (node (node (lf 9740205152082650513412) (lf 1117004866834595916) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819226795) (lf 8486511180285328752694) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 5682263784414951669772) (lf 121510330671253) (lf 121510330671253)) (lf 16376496348)) (node (node (lf 10134659219) (lf 85766739132444) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 8265096220299510841420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005339) (lf 855765297221861396) (lf 14967005339) (lf 14967005339)) (lf 3195179)) (node (node (lf 12550660251) (lf 963872580610506792) (lf 12550660251) (lf 12550660251)) (node (lf 46734143692867) (lf 9150666053121420951658) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906676963) (lf 6272640672762163413028) (lf 15906676963) (lf 15906676963)) (lf 3277145)) (node (node (lf 1026919682631049348) (lf 8265096202707324796972) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1495237412451287052) (lf 6051207670890045292552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 8191327255104513048646) (lf 1957999) (lf 1957999)) (lf 125353654517800))))) (node (node (node (node (node (lf 548869) (lf 136348502523944) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 8412679162496524402732) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886822541) (lf 7453160220494521352200) (lf 130305886822541) (lf 130305886822541)) (lf 13503516619794991923246)) (node (node (lf 221195) (lf 963886877550231636) (lf 221195) (lf 221195)) (node (lf 1433773) (lf 126456051843126) (lf 1433773) (lf 1433773)) (node (lf 9003002018649834291348) (lf 6789068428839538032652) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075)) (node (node (lf 12013723795) (lf 10469310492) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 8855401037858544992332) (lf 66524279136297) (lf 66524279136297)) (node (lf 122060556288154) (lf 7305649324896429572116) (lf 122060556288154) (lf 122060556288154)) (lf 3391789)) (node (node (lf 18143888236557) (lf 117653516124200) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 1103464381204840456) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 8781397866791225835556) (lf 15369543845) (lf 15369543845)) (lf 3342687))) (node (node (node (lf 1335431) (lf 11543863340) (lf 1335431) (lf 1335431)) (node (lf 1333096278779019300) (lf 9150404814656219037748) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 7449731143) (lf 6272631650169745866760) (lf 7449731143) (lf 7449731143)) (lf 1974509)) (node (node (lf 112711552835717) (lf 1008923973604081750) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 8855392020763685584954) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 7231817308207136849932) (lf 119311441649815) (lf 119311441649815)) (lf 3326217)) (node (node (lf 12147990677) (lf 1116978477548503068) (lf 12147990677) (lf 12147990677)) (node (lf 1531963) (lf 9150548947436481200212) (lf 1531963) (lf 1531963)) (node (lf 1576312652513853518) (lf 7231871356900223533078) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3359035)) (node (node (lf 14966841503) (lf 1053958868151468072) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1103490770423824406) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 7010528451209908797478) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 12482723851) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (node (lf 7583899665) (lf 7010528434717234380808) (lf 7583899665) (lf 7583899665)) (lf 1859763)) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (node (lf 1098979476296319124) (lf 13690830920) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882133) (lf 6272640659568023879692) (lf 66526426882133) (lf 66526426882133)) (lf 3227927)) (node (node (lf 14429905047) (lf 123155772080156) (lf 14429905047) (lf 14429905047)) (node (lf 174826577150006) (lf 128657088397396) (lf 174826577150006) (lf 174826577150006)) (node (lf 794657) (lf 972862187813208090) (lf 794657) (lf 794657)) (lf 3293511)) (node (node (lf 12013854883) (lf 15435874344) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 1103490773510832196) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644964580) (lf 8191246172719034187814) (lf 16644964580) (lf 16644964580)) (lf 3383707))) (node (node (node (lf 319495) (lf 1105992) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 8412634131997808754742) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 8191237149027105013768) (lf 1728659) (lf 1728659)) (lf 16577781943)) (node (node (lf 2214731785) (lf 15704612970) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 15033172040) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 6125012668180596998164) (lf 16711885015) (lf 16711885015)) (lf 3326241)) (node (node (lf 118759605059732) (lf 1008905279020367912) (lf 118759605059732) (lf 118759605059732)) (node (lf 13624713411) (lf 126458870415456) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 765703198936973344) (lf 15772475619) (lf 15772475619)) (lf 3375445)) (node (node (lf 125905692565667) (lf 963864884029227052) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 5682263782215928414216) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177963) (lf 8781541992974418231352) (lf 16175177963) (lf 16175177963)) (lf 10470088732)))) (node (node (node (node (lf 286731) (lf 1138728) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 8855446056262632734764) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062970472097464460) (lf 6125012661583527231496) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 131407411994831)) (node (node (lf 1269899) (lf 1026937272333533268) (lf 1269899) (lf 1269899)) (node (lf 1974445) (lf 918836583665827898) (lf 1974445) (lf 1974445)) (node (lf 48934106488855) (lf 7453151215494289850380) (lf 48934106488855) (lf 48934106488855)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058262908968) (lf 8634103159368411021388) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1810645) (lf 7969759133148945661972) (lf 1810645) (lf 1810645)) (lf 3522861)) (node (node (lf 1279038238836817932) (lf 136347495497768) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311491) (lf 1103489669972656136) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 7305739405685070168100) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391845))) (node (node (node (lf 1597579) (lf 12080701492) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 918833285130944564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 7453223270889304653832) (lf 16040714443) (lf 16040714443)) (lf 811091)) (node (node (lf 7527046280383705464964) (lf 1117010364392734806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 9150548933142830039098) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 747674506507845644) (lf 122609976533143) (lf 122609976533143)) (lf 3260685)) (node (node (lf 14295670933) (lf 7896161312436369653788) (lf 14295670933) (lf 14295670933)) (node (lf 1414162721943142426) (lf 8634085149367948017748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967038159) (lf 7231952421693516349462) (lf 14967038159) (lf 14967038159)) (lf 3277119)) (node (node (lf 1297089471455658000) (lf 1008923970718318632) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98531217821735768226848774) (lf 1103483074781839396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 7231952430489609371686) (lf 131407143297191) (lf 131407143297191)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 116557292929096) (lf 11074084997) (lf 11074084997)) (node (lf 1351104630041640972) (lf 125356405981236) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396716473472877395984) (lf 8781415865796572561416) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 2007269)) (node (node (lf 1695883) (lf 1080989263955099748) (lf 1695883) (lf 1695883)) (node (lf 34638441930791) (lf 1053958868151468104) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287332425) (lf 7453250294686092181516) (lf 53332287332425) (lf 53332287332425)) (lf 3162395)) (node (node (lf 10134659209) (lf 126454307012636) (lf 10134659209) (lf 10134659209)) (node (lf 12819325087) (lf 8412724221582542372950) (lf 12819325087) (lf 12819325087)) (node (lf 15101313244) (lf 6272640667264605274138) (lf 15101313244) (lf 15101313244)) (lf 3342667)) (node (node (lf 8338730055520019054755) (lf 7527082324569524437036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 5460866824533992112136) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545428901930) (lf 7231952432688632627242) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123154362793995))) (node (node (node (lf 1368199) (lf 963882476215304203) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 8855392018564662329398) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 8191246156226359771144) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1693419988264353848)) (node (node (lf 1187981) (lf 16107266160) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 15435874376) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 7231817312605183361044) (lf 16711950553) (lf 16711950553)) (lf 3162407)) (node (node (lf 1269787) (lf 954863182198259752) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 136354475212896) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 972868784883023904) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 125905692565637) (lf 7822338316140471222316) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772246211) (lf 7010429355525432049672) (lf 15772246211) (lf 15772246211)) (node (lf 16175177957) (lf 8781623057767711047736) (lf 16175177957) (lf 16175177957)) (lf 9060286504)))) (node (node (node (node (lf 548899) (lf 1008900880973791243) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 126455380754476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647243) (lf 738665108095631368) (lf 647243) (lf 647243)) (lf 8855513644349823500462)) (node (node (lf 42334217805837) (lf 1080980468130512980) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1080966172667084858) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 6051207673089068548108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326211)) (node (node (lf 10182836931262867980292) (lf 9150404801462079504412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136901614297269) (lf 128656551526476) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 7305793440084505690132) (lf 15101305037) (lf 15101305037)) (lf 3473717)) (node (node (lf 120956816408716) (lf 1026932871938015272) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840311429) (lf 1103489670241091596) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 8781478931584518651940) (lf 15504007335) (lf 15504007335)) (lf 3539301))) (node (node (node (lf 7158066364012550996100) (lf 963870384875814966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 1116991671688036404) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071978770998051014) (lf 6789149491433807593480) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2023669)) (node (node (lf 647185) (lf 1026943867054456843) (lf 647185) (lf 647185)) (node (lf 1387139475112869908) (lf 9150611983537613340730) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8191327264458147414166) (lf 882782497342226444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 1252047976952643590) (lf 8265105201110486532124) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 104466155454634) (lf 8486529211176512684116) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510338137) (lf 7969885235038023893014) (lf 6510338137) (lf 6510338137)) (lf 3178821)) (node (node (lf 2885984291) (lf 1026943867054456872) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 1103500666968145956) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711999717) (lf 8191183122324250886182) (lf 16711999717) (lf 16711999717)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 123151745351691) (lf 13221601413) (lf 13221601413)) (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (node (lf 5839151123) (lf 7969822176946659196936) (lf 5839151123) (lf 5839151123)) (lf 8121147479)) (node (node (lf 1433759) (lf 15301640199) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1008923970718318664) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565960) (lf 7453313345080875483148) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326235)) (node (node (lf 14563860617) (lf 136349911810076) (lf 14563860617) (lf 14563860617)) (node (lf 860289795624386718) (lf 125358687682646) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 7231952423892539605018) (lf 7181475939) (lf 7181475939)) (lf 3490125)) (node (node (lf 24741763391493) (lf 98967589650476) (lf 24741763391493) (lf 24741763391493)) (node (lf 1663051) (lf 6051162634893771505672) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 7305793459875714990136) (lf 131407411962027) (lf 131407411962027)) (lf 819740903416971292))) (node (node (node (lf 9740061023700435124228) (lf 1053954470104891403) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1564847) (lf 8855401025763917086774) (lf 1564847) (lf 1564847)) (node (lf 1531272257522401300) (lf 8781623031379431981064) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007277)) (node (node (lf 1812111379) (lf 774704900767809564) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1117024657037197384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832787659) (lf 747678904554356756) (lf 14832787659) (lf 14832787659)) (lf 3408169)) (node (node (lf 10671595675) (lf 1116992771199516712) (lf 10671595675) (lf 10671595675)) (node (lf 8338874188302428700867) (lf 136354743648356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 891817184522125344) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178841)) (node (node (lf 1026915284114751620) (lf 9150503889449974857772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167996941) (lf 7969660047360073564168) (lf 5167996941) (lf 5167996941)) (node (lf 15906676909) (lf 8191246189211708604484) (lf 15906676909) (lf 15906676909)) (lf 117656804573224)))) (node (node (node (node (lf 1204357) (lf 1116987274648551468) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 131952938975276) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302214727) (lf 882780298318970888) (lf 5302214727) (lf 5302214727)) (lf 1974385)) (node (node (lf 112709673787525) (lf 14227767307) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 8855355991966666555450) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 6125012663782550487052) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 12147925139) (lf 8855274910680699322396) (lf 12147925139) (lf 12147925139)) (node (lf 1515701) (lf 8265105231896812109908) (lf 1515701) (lf 1515701)) (node (lf 14832738461) (lf 6272631657866327261206) (lf 14832738461) (lf 14832738461)) (lf 3178809)) (node (node (lf 12819095707) (lf 963886874261880872) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 1103486372243030036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 7969885242734605287460) (lf 16577781959) (lf 16577781959)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 1116992772206690358) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 112162266251316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583932489) (lf 7969741112153366380552) (lf 7583932489) (lf 7583932489)) (lf 2023651)) (node (node (lf 9961593105863934033926) (lf 1053965467436007520) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 101716973740197) (lf 131953878499386) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 6272631652368769122316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195157)) (node (node (lf 12282159251) (lf 117658213859356) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 8634112170965712289876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338081) (lf 828746997589868570) (lf 6510338081) (lf 6510338081)) (lf 3162439)) (node (node (lf 11476967587) (lf 1053967664244621352) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 1103489672254357546) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136355549855972) (lf 7969876236634862157862) (lf 136355549855972) (lf 136355549855972)) (lf 3539321))) (node (node (node (lf 7231862348606289805445) (lf 126452897726536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218125) (lf 1008906378532159542) (lf 15906218125) (lf 15906218125)) (node (lf 1761491) (lf 7305766411889671651336) (lf 1761491) (lf 1761491)) (lf 16712130791)) (node (node (lf 1187857) (lf 1080992560946429963) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 14362001480) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043093) (lf 8781532961585907662860) (lf 136903762043093) (lf 136903762043093)) (lf 3178785)) (node (node (lf 14564139157) (lf 1008900880973791272) (lf 14564139157) (lf 14564139157)) (node (lf 4765294659) (lf 136353804124246) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 765702099425329184) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 55528894341157) (lf 8412553061706957799468) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328513094792527882) (lf 7231754255613330292744) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071986469458690218) (lf 8781532985775163473976) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1008892087498440732))) (node (node (node (lf 9740205152083120300038) (lf 1117004865827602443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040452267) (lf 9150593966940080570422) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 666609712812425228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 991345)) (node (node (lf 10403094675) (lf 963856087935942684) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8634031101774372962380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14966939803) (lf 882786895388737556) (lf 14966939803) (lf 14966939803)) (lf 3244331)) (node (node (lf 12550627475) (lf 1116994970222805032) (lf 12550627475) (lf 12550627475)) (node (lf 46734412128323) (lf 131957099724906) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789637) (lf 6789149506826970382372) (lf 15369789637) (lf 15369789637)) (lf 3342681)) (node (node (lf 1368103) (lf 8412670155297269645356) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 6124994647185017716744) (lf 112713566560397) (lf 112713566560397)) (lf 62129856929895) (lf 126452897726504))))))
set_option maxRecDepth 524288 in
private def p28524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b7e0378ede9c8702447214e4581223912059c08d016502be04680ae8593194c164421580de08521f8c09307e10876037821c843301bc10c421780de085a10dc06f043509160488244847b024411e423f812208fa120c0910481380e0488e028487024412144818ca212021ddc07107750536036814c815b023405640ab811a02aa058c08d016116263278588890f194424344838ca2120a23fc65108fd12163288484858f194c16342cb8ca60b2a162c653058919d632686748303023c0c043bd80e20ef21dfc071077d0ee603883b89c53194c7144e2386da388a798cef100ed05c604380f7030a05c278ac54307aa3c522b6c56d006d3cbe2f5867c9e5b1c5c385c7ad0e153cae2fc8408878301c41e047318f0a1cc237ac2d30de91d3e399874e8d9f1f04367413581ea04d2794c543036138560278e149e4f189414a46c981e21b22792c1bd03ed08ce37e82329c0b02447024f2380d6013c04046b9886216ca05fc6b9017d3b161fb80e51d893c86013802101013aae755809c8f371cfc34e469980c6022c34c8f068b1f163c3d8879a9dc73b8c0d8407f80c601fa756cead017d3a161338e849e3f1d043a6c7c30e993c76048827301b91ace03180bf0d661f0434e807b000a3a1a757c0631e391d0e05f8eaf026d1ade05f86b30d6e1f043da869d0e863c7603c800707553c6e27285529e3301bc13a80dc9e2f0f442244f1580fe3c4e76681b09e2314d42274f0f8eb61122786c2d70de93c2e01d809c9e0f105c03183631e0d3c260318f0787960eb2148c29101b91af635e80be9e0b1b7c0d84f0380c604da779c53d1de53c06350875e8d1f018c3474e879d0e082a77dcefb017d1ec63e287b10c693bfe29e81b09dfb018c110803f00ed3ade134832906893a4629e844e8deb018c75b87850dea082400980051d213ade03186a50d963ada756cead041d3bee35c872f8f4e1cba1a4c7a70e5e0d2274bc0bf1d2e06c277cc6c70da53a7e00c80bf1d3e1a22381c7850e051cee3da873a8e931ccc3a44ef79cde3b52755ceab017d3bd60df81f28d6b1ad405f4e0f817e383c2244ef3817e113c707ce0f0d653bc676681a89d4b06f47524eef80b206f40f94eed80c6038404c80791dd71a84356422f865208ba774c68115cd39ee0378e7a9dcf022411747138f8a1c4a772c06301ce06a409a8ee38d8e1b8a709c06b009a384a770c7650e661ac2764c08d01de096c76446958d2a1d9276fc27504291be63d686f89dbb3b445c041af9d3206ba0a8c15106b51a6e34d876e9cf709d473d46bb8d7602fa3b4c7c50ed13b6e14d82b69db30a6c1964ed78cfe2dfa76ac29b05693b4e0cf83569da31a045b446ef81da1bba767c31f03e51bf605f8e9f0df91bee3e086fa8de31ed43784ecd8dc61a863da86a0827b019405f8eaf02791c9e3e387269d9703641ab47138e260ad2355c7c30d553b2602a80aa9d8f1f0c37e4ead9d5a1bc275dc0671d753b160c380bf01363aae35987c10d511bbe046804b01551a663a48695817e1a6435e46878dde1bd434386950d3a1d1c7554ec38d6e02fa347c0bf0d661adc343868f0d3a1d0c755ceab00f53b063da87429d7f1bd43c287469d7b1a1c35980be9d7706e41054eb980ca1a4a75bc077000604d275ac0f90d253ace03281349d633abc05f46938d2602fa363c7b50d8d3abe3638ead8f6a1ada349c6930d713aae00383ac8d871f043614ea980ca00fc0738ea780ee3a0e05f8e830d393a96140806f05be085236ac7a70da93a8e39f86de8d9301ac02580808d271a4c36481349d1b3a343774ea18f821bba368c7c30da11a2e355868b0dc206a239fc7c10e7d3a7e3e186b49d3b1b7c0d54e9b83523a6605f8e979d061b7a74ac27706ad3a4e36487a70de53a4609a80771d1f1b0c746c7c10d393a2e37086bf8f861afa0fec09103f93a2634a86f49d0f1bd405f86950d7507f613e824083eb07d401081fc9d0b06e41044e838f821aca740c0c51cff031c1ab4e7d80de0a0473dc1bd042939e60378281037a085a73bc0231ceb00d40f94e7381e20a5272ece5d0e4d1ef60e381c90c951a6e34d87bc9ce3051c17d4e6f8f7239b63e287129cd3194c7344e6b8cb60ea424b4e69853e0b1a733c6630c9a0c6c33a4e659c4a00da731c1271cc319341508323058d397e328845909c2147409484809cbb1f1c3884e5b8ca20a8409782c69cb31b643b5c7bb0ed5395e28c8e5589de154a729c7670ee71f1c3b94e5186720cec156823e8e2b1eec38a4e4f864a0d6a726c29305160372725c6230cf9392628f80a3032d391e31c8e069c8b09f411e4e4384f608fa720c51b0bea0e4c2044e3f8bd614441f484089c7b131471dc45308dd38e600f8033073907060e081bf067938de19c833d1c6b02440df827d047d38ce25784a9021d1cb63e0872c9c6301c41dd8665077138be3d386c89c5b0eec715c5950b3e192a714c2a10589389e06780d5006d38960e081c30c95388e038842b0771388621a80dc9c3f145c2074e1d8c7e191425c4e1b882e113270cc5170825385e2fc867c9c2b01ac709c0f10101384603580809c1f1f043ad4e0d823e079401b44bd84f2186a25bc4bd0c8212da705c1f103d200da704c63b1c0f147c33e4e0584fe0902701c1c504791e3e3e2878e9c0317e46ffc5170cf92c2e21f84431615) (ReplayFast.packedGroup 6 0xec478f83dea0d716341d7506981f21d0a833c3f10a224052832c08b08423af26a9cd5507f2354a831c5370a4d41860778255015d417e0cf8335030141761e88ddaa0b710cc1df505984e6094c82bc1bf0479415633f8af8a0a301b48284fd788be3f5a439c5570af1212e82a884b070a21ca82ac38707022162829c3f707ea322a7d5cfab0755414603884b6a09f00ec1fb809aa09b0f2c1d7504b8b5e0872005c4230b9609ac07283f701361aa439a83db00163efa79cc0491e714126048827d01b9411e07a80f918f9302e344869e980f302c2e58c068e8701943a1504580ba00da821c5692083199c325503f8192031c30c503d81b6032481dcf21042d40e60ce8105029940de24f903588620efa803c42b200d3ac6758813aa0670cd4722503184ea0a52817c663062e19d2816c0ef015d40ae1a582a7066d40a628f80a90335409e21a84bca04b0c8c16350238a2a154a810c793203f15542ba501d88a6130c238501b824e0b1a80cc12f063e0b1a80bc5150cf9405622f8504a02703fc0c0501188b611fa807c4e91ff540362f3867ca01710d430d5009864a19d2803c36d07751d463c487a0874b1d441fe439b8736008c1d2500580ae0ffc1b3839ca0071c6c15a50018c8e16227ffc5290a953ff63aa83fc9ff7143c22d84809ff30a8419e4ff78ed21e3c2b9862f08dd3fd622d84849fe70c7c1654ff1872612127f7c1470cd212fa7f6c66905f13fae22c84829fd311642404fe78f321c127f2c3930b113f8e72e8eda9fc319a40a382f89fbf15842ee4fdd8a220fa42814fdb8a263f5a3a8c7990ea13f66334814709c212e27ebc17b0a093f562b28563006d3f4e22d850285230a241484fd189d6152a394c70b0e513f3e36d818f822a063a7e6c70f049d3f2e0af81949f930a6c1974fc7837e08fa7e2c08b01123f0e2ab85d09da709f419a8ed29f83019c3a38ec11d123b0c007820a9f7f022c2118ebc9f7b007c0f94fbb8a2214227dcc36507713ede02b80ac85870b0c02c81f89f6b0eb43cd807a9f671b0c3544fb18ace1772398c73106893ebe28c819a9f5b01041e383ad1f571e6c03c4fa9809602b27d3c52f08be140a7d2c19d020a06027d1c2771ed20a527d0c10b054206027cfc0f11f3b01447084f9b85ae3aca7ccc45f0a1a14a42814f9783ea07dc15182c69f2b0d942578f509eb317a47ac4dfb83020434281456d8ade15b22d5c41b083237ea2d2c5a50b56192a7c9c51d0cf90dc61b8836f0c9508ce0448269065208ca7c8c51708113e3e3e3839c9d1b06d477e8e8d04113e3614f82c49f0b10c41e04deb883a10646f58f851bc13e2e20d8ebc9f1301b40d180dc9f0f00ec1e883fb00f23bae775809a9f0b166c1dd4f838bd6178a7c0c6c31d393dfe0268e108dd71c943754f2784f23c9a7bec26b1d853dee1a780dc9ef301141248f778d1602627bac295015e3dce2f88e069c43069c7104f718c3618647b7c5670bc53db62a184489ed70d7c1d5460b8c1603727b4c5f10cf93d9e2f682629ecb03f40a64f638b160eea7b0c1ab01361aac3704f5f8f8e0e827aec2d31e653cd621a8f349eb70bc4174864a9c430a147104f598ac2178a7abc6c10d593d562f385e29ea73c042244ecd9d9a06aa7a8c43107713ab67568e8486570a6c1954f4f87f6026a7a6c51b09013d2e01d80769e9300d40fc4f47826e3a4c10846919c5e1a427a2c365093e0ee27a1c36507393d0601a839e9e7f0f5403f4f3d8c9a19f279dc49302713ce62368118838307040f94f37830604c279ac2850c353be609b8ef902e53c5e166832706ad3c56244858b07813c2e28d867c9e131a8403d4ef188663bb61b283ba9d7f0d7c1d64ead8de61c941854eab8b0e0e82748cef100f13a1e3618f329c5b161c706c36507411f262a181aa8f8f0dac1b4864a84c301541308407015d1f1603b8e8f1e651f0e203867c85fb3a143798e2f1e650bd617a864305f91f0675f83ac8f77018c78a47b5810a3aaa3d9c0671d0d1ebe0338eac8f5b01c47164699883e1a62343c0690d0d1eae0958e0c845f022411747a981d23c5a3d3c41b1d211e960428eec810301c4040479f88323c223c8c0851e1501ee031807a80ef018c03b407d80c601f203cc06300f108260338208813b021404e4231811208c20b9c08702e505d60438174875b01a41d64099810a02621edc08b07b50eae03483aa876301a41d843af80d20eba106c0670419084603382108417019c105420f80ce083a09bc065026d04e603281388277019409d43d981160f621eec08b07b9026e042809a87bf022c1ef47898f761e42383c7c50e0d1a363da868c8ef71ed43bd47238f6a1c8a360c7b50d811d2e3e087a48e6b1f043a5472b8e6a1caa38dc7350e351c3e39a870e8dbb1cd436e476f8f121dba3abc7890ead1b6e3c486da8f3b1eb43ce47558f5a1d523c9c7ad0f251a5e3e386968f331f1c3cf47338f8e1e622aec7330ab91e2e39987aa8f0f1ccc3c3477f8e661dfa3b2c7330ec91cf6399873c8f0b1e143d446ed8f0a1bb23c1c7a70f051df63d3877c8e4b1e9c39246e58f4e1b92344c7c30d111ce63e187388dd31f0c37446858f921a1231ac7b30c691a5e3d786348abb1e2c2ae40198d2e0062348c69100311a3634680188d131a2400c4f3181ce018c7984e8580ce3a12799c0f91d65)) (q (ReplayFast.packedGroup 6 0x147da4323864a0c8c27688670fde16ec2db8c7902220c8c27387f708e6222c221889488e70c8c26088dd088611ca3fbc32309ce0f4463a47ef98f2044419187ff10aa130432684e70fde16e43fb8863112a233c456843d070a114c43c84710eda1e4c658881b0bf22046288867c8fdf0c8c2738c7902221ffc42a84c10fde216446688a91bfa223a3f7cc790646139c08887ff09822054427886310a6217c147845308e21fbc408876d03b2408240acc790646139c08887ff10aa00a400d83a100e201ac01388ab1122221c44a83a9051e1fd40fb881503b2366c1e88c2c915710f419184c1070a11dc3b687670f261dcc45585550ae522ae4558875064613042298e6b210e38fc46d48558646130442a888b116a230427383850b7211ce45188bb08a639ac72984728fff00a400d832318f20e8408884c100d61a0c42a888b116a139c1c288a308a611cc3b687670f261dcc2b9907107961ffc62848dd918223744568dfd88a639ac729901c9b47035406885329a670f2c1e88dd698f301b403581628fff035406980d100e201bc0358029003614cc6378c4118ce0e842db85bb0b0e186c6188c79043e1ffa652c511211131d606a80d100e201ac1e18bf18a6631ba41ec071107a0f2c1e88d16907b01c40358bf307862fc23ffc58d0ffd1fde2dc87f6906b00a400d8583074120162248683089519862fb867c8647198419147f78fde110c40243238fee01c4037806b0036009c63a8dcd1bfa0f2c3f78223044237b46d18323063a20d40fc47f78fee0c0441cc06d00d605aa3fbc07100de01b47338ca5064a42f46db86751bca34cc32f848f0fed20d62db85bb106a20e4221883d040e23727d6c35f1f59431e038806f00d60f241ea8c3aa18b1f542b948358b6e20d285fccfb203d198633080d501a201c403690bf0a65430e038806d08b212ea41cc839040e22ea330c0d501a2198429950c18e720e2241bc6630ce91fde4558837040e1fda85fc45f097542f606a80d119da14ca85dc3a9180942e628e851f073942de289867ca16b41fc76d4835906a081c42f50b38bee07b4800d001058942c6038806b18a608846c74eaf8d461d141e58eaea15f19a41b8420b8d0e082a856c245054e0ce2855c513033542a61af83c50755429e137820a9e133c243af50a588660eea851c5a320d932d613d81c504ae32d472150a18f7a085284fc0c301820d9c02d8036a13b099c108509b8a220f8c7d34ef981f2061477c50998e361efc337509780da01ac0b2509380de085c01680dca11f1164846c6690c95421e1c290038aae15ca7b7c62b0c5a4232762c5190a9d36ae18a8e689b530e0c2b94da783ba0ae438b87190f261dbc2ba862f08e1362e1c28ff69acf19ec0cb819500a602ba6afc3e90821353e3ab87949a97015c0594d1f812602447b747fb8d061fea687cda51b66172c6dc4cfd8aae15d467dd0030f2d33ae04680910bee07b41314cc789da19d2658c1d90af51a1675e868489c7138c6764c4789de19d2348c69102691fae28b87ea9837020c06680cb19f918d631a8bdb8ede11ba477c5ef0cf9209e67d8ceb030e321a041c32511ea020c4134849a10e1c62413c8ef104d1fae2f890928faf15d43eac7930e2d1f4e14c82b68107020c42441d78a2a13747f4415b99ea061c6404083864a23d44508d8b0fd6020c3e9908f1961020e0168247003a3b3c041808f0122352c066802d042a0d6468f4083819a00b410a82470182024c04680830122075c0ea8d0f02b61f546918da9198e019479383591b56369c6b3842304e23b123eac08d012208846008bdb06b2311c60d82d7030e1f5a0adc15b063e32c43ea4d0f81820074048808f1a9e08847088c108fd71fac33d832511ea091c0608093012208b46878f270bc1343e2868d0e9a3f347c6af87d6a123179c84850959cda3b52849c093011a103a67cc1d911cf155c2ba47eb864a23d46c5908f19f21fac658822d11cd33e68488247019a030465ac5e7052932c60488cb51962061c0c48cf8996332d40468091190a06146584d5f811a024465f81871abd4246049808f0cfa18ec284508f9a7a423a6c5d0810d02232a68fcd8b1a3e0b5c6be4d3d8126023c2878d3ca11f00ac00e831f026142362389085856e41fe38d87709a7b116c2844cd18b26192a450c8a10056032c0a68cd109ce23d2668c0cb0056053445088f5194b0c9467648a191de41f4477884920fe334465287eb068219ec049809102a222844138cb5045a239c31285e09143032c015814d0126023c4504ce983b2407a65ac08d0122023c6508d3d031633a2477c28f0cfe23ba450c8a1196a117c251850a9143024c7cc850f119613444504ca5a0fe1fac06580cd06ae329283ec0cd01820a52652c1511949350618f835a9a1f1a0445f4cfd86ae0d6a668c0cb005642140a64cb5811a02441948cd10312343a652c08d194a41f467e818919693296046808f194a3502845cf1300f14226329867ca10f1dbc23850858126023c841c45f0a114206046808f0a32065a83fc08d011e144c0cb4ced8cc219d2652cced0316329283ec185030e322265dc189197541ee33084e70ce941e613d81c5042d41de7478eb2a0eb09d4836507380ae02ba4c9c9a313260e0c4c250718c5218bc24b506f83960734325506d837a085a78fc41f06c6) (ReplayFast.packedGroup 6 0x11543ff8425170a01b403583cb17ca124c5f9806b17ea304c1f98061088e1a540758be88d2b1a542264447888e31aa5fac08501162f3c1ff8bf498d7304c0308c230d792fce29e8be88fff2e1422a807118d61ffc29e8d008fff01c40358bf318ea106c0368ce300de342c014801b1a0231e41cf87ff0b0e1f3c68382211d5131e6038806b17e631d4074806f1a161484030851118f232341ff8d190a06419422d869d088a3bf46834c7980e201ac5f98c75083603a403080851d2d31d603780711a1609b41ac8d1498d72e140af82c28943039c2504bed8ee21c6c15e4b85858601c40358b8508f62fb41e58d12970b2e1441a8c5f915619f2611c7870a4d2fbe33f88ea970b0b0c474c029003611e4288839c8d371a6c23744a181f21282161c4550a4201c40138b8511d215446118bef09360f546bd83d10a7a0b0c6fa4c238a4215441e483cb184523a603888e907960f5468d48e980e201ac4748bf2970b01c45c283cb07aa378a5e3c3d1178d308e290905100da01ac6118c09114714f424988a297df1484828807100da01ac6108c6d0a86301424688a288ab2fbc1e58454981706e43d94beb83be223e15e84578faa15ea22ac45508ae223c5f783d500e20f445f58df497f3099c75d4bf784423a325f7c88f08ae1154038806b17de31b41e78beb18c12fbe03583c9078631945f5c5530052006c23e8be78a2e0e725c2c07100d6314c1e48c56919f17cc33e48ab8052006c328864f0741223e467845500d6223c0af8c58911f115422b88cf115601ac2a483c302be13ac5c688dd18a1212e425886b0706223a455c8cf11561152467c45708aa233c0388b8502be13ac699802900360e842b880e700e201bc01283cb1b6211146c790b1007e06d477e869f0d461ba437281e303560acc79b4b8580e2057c461c3cb1ae522d61e58d78915701c4035815f18a5115e46788c685870b0c5f38456893701c403790c71b89115e1ea8d9e88ab233c038806f00d600a400d849b1a162fcc41e845708aa0e7c2c38b8488ab233c24d807100d62fcc68983d51a3619cc22b88c30f9e0f44074883d00de342c0308beb11560e4c451845511692fae038806b17e620f40378d0b088a2e165f38d0688af126c038806b17e60f5468d80e9107a01bc68588cf1a0213ac2228b851a0d115632b866f0f721edc3c7877320e2125c2bb845508ae00fc0da8c0b1df91ffe038806b17e60f5468d87ff10792f9e11087f889370f2c24d4b859e263bf246dc6e503611ffe014801b09d60e72250c1870ffd126e467806b17f2236c62f87cf091201bc5f5806d17ca2e145f680d301a20184014801b182620f420c83c911562fdc1d0849b09422fa42bf864b01d6222c758906917de0b345f3833306ad317e036806b09ca0592609c06b00de2fac136835917dd23a61e48bf691b701ac5fc806d170a059446d854909d620f446ec8350cf9236e0358da317f1233e29a82be919b1d147608e2f1d86003409b48c18c8a18fc25d48bb8b8e17142af8588915b034c06186270b8e17dc14a486384da3c32161c5870585206e28d8fe8888b00a400d8eaa857f0c8c038806f00da01ac01480250036009c222881b057e2f146298db11a6237941ea8d331bc6218c689847b09e20e8424484a1093615c42bf85870c9642c46c7803f1dfa06d434e869f0d861ba4781813b03c603e416682d70566356415883331ba9218e15f881580da01ac08881628fff021401d809b0d5a1aa435086c71d7a01dc1018eb28f23062c3ff42bf857e0c8c221843d10c6425c278865108b6143c24288150f2219f240ac029003620541cf487990f235140c48cb890f3062c0c28ca890c7218c1ea881b00e2057c43c48878d863aca43cc5471af52056327867d0bea17bc43c47918be2205215fc48910c60f4440d843d088a01c4037806d0052006c013888711560afc1d0883d1a6a36ec07a8f030d8a38bc35586a31dfa366c3c881f6915701b403584e102c90afe15f8029003622ac1ce42bf8c9e12241e883d500e201bc036801b004e37d46fb883d1a6a36ec250849b01ea3c0c3628e2f0d561a8c77e8d9b0b02192c15f81f30f23091c12d879119b122ae2fa864f102122a628d8ff0912b0fa42ee488790c60f441ea881b08761114191888691170b5c1368eb0910f122403880290036057c6fa8d7b11160e84443839e911701b40388d3700de371401385710b0e367c110803f1dfa06d434e869f0d861ba4781813b03c2003407c82d7048e3aa46ad8df304ce40cc6e84887a1860e4c33285c290c7206c038806b10c6150c6104863903601ac0388c6f10c610ec22280d501a231b40af8bf3110e1224299488780d601c40368c0501ea01bc61d874304da0d6462f486380d601c4045808718d613fc60a481b88860c8c40a83c307960f2421d843d064601ac40d8c6518a2319c431845b0a1e057c24247f781aa00a43fb486380d60f0c03683cb18060f2463284f102be122460f883d01ea04dc362874d1df2304c27f8c6310bf0d8c1ec48598262058a40dc029003621641d0864f073a206c408485990362156328850f0cf9214e4298be9179e061c5f3485390a62f540c48c0c90a7062c0c28bd2909f077c2bd481b8052006c2f88583073d205634088e88fff026c7ab81188fef17c42f383f08fdf34cc6294473802e))) (q (q (ReplayFast.packedGroup 6 0x1fb42f687f28e131c24042808903be093c38287991f8a21342f5886090ff1e242ba47ed902617ac3f6486d854e0bda40cc1dd0ae91c2638488190bda17ac40948198e121fb43f9c5f910ee3f142ab87a10f1215d40ee87f28fdb20647e285570f421e242ba81dd0fd91c26042808903be093c38487050e2a1e243cc85750af63f143188385057619fc341811110da17ac4708893201e22f2436c86d10e2403c43f4b8784ea086a08dc46d02352e16018801f03f11ade35b800100223eaa488c2dd0431242e239820c9213192417d48f99d1e01e247bcf6502d923a6217827f0bb2185a105c473041523760da821f041122b60dc909c9157016409848a3870e21ca398c7311976351a32dc65b0cae2dea448caef0bfe2bd243ac33d04a638da435c387070a260a425ce93027520d60768fa8902b094c2c387ff837e07da3fcc45b0a091fd60d090128f6b039420e87b48fe315ac01b47df86c20fd41ec47db816a061c7bc47d9867a0d5a3e8c59b21491f3e0e28e428f9b09b416787ae8f97039c03b469b8b3a086a30ac6150d3624240ee890a8d3707540ec89108c2b23dc48181df11f1184e28c88ce892f184c06d861488f318fc31c86450f7a0df613a82168587015c05541bb810e03e474f40998b1a429a030c09900c206ec1e5806d00d60f2460441bb80da01ac030809903760f2c5fd41bb81320f2c0dd806101320b0c088806d00d600a400d837d17a2062c3e5869b073a125c23c819a8f970b0c030806d00d60df45e8818b0376044424b849b8a3e066a1bec06b00c201b45c3837d0132126c34d41bb80c2026434d81bb11561f2a34dc3cb0ffd035628d848481a7035406986230c31081602182048ce719cc2e340618d360184474869b06fa018445587d08937126c3e847cb89d62372349c67f11e1111e25f84f0857f07cc2c440618f961a6c1be8099058601ac4518673115a01843ec88bb048e096c22380430316038c7bb4061813201ac3e582c306fa1a6c31287df084e1f6c33988a301ea006c3f88b8f01d60afc3e68061011202143e78c4917be145c830406184de01ac030869305ae0d6462e47f1878602623efc3c318d11f6e037806b078630e23ecc0d301860a523e5c3cb01311cc60c5818519551a6e1618111212d1a261f9839c893700a400d84050f95111603681688353124c09b41359ff60e7204cc135058601c403781a91ae635b404c844504be126c12d8d650442030c00d80ad00e22eac33e87f10a3210f43fc449b888a097c0388bab0cfa101434d444580e22eac06980c300363dd4055437b8cfa189c14a409980e201b468e80f500de35b401e80610052006c65c808501c2126c22286ad0132026c12383f30e62359477e81b50d3e1a2435f837b023235e43bac46907391cc600d80271d9d111624d8071197203840368d1d01ea01bc6b6803d0d421b0477e81191aca11a4222869b87a235e224dc07100da347407a806f1ada0344012818310f2060419383591aee09b416b8f9b0e621b2a0d4c37d06b206a215fc535057d06a634d813507a2126c16183d50fb603d43ba81a8893701c403780290036126c5de87d91b751f6e038806d0052006c5d38d351a6e1f6633990b90f9906a6073803d00e23b940d48f3105ae1b8c1108df10d82366408c846908891a6e3ba82c3022201b40358165098204d41e8849709d6139427787d90fb61f8c22986570d3619ba3e8c6730f991dd61618183026a0f441ea818b00e21dd466a8cd91732338433988e90f9b22b433e47cb88f20e723e1c511081d1dd609a87750186006c05680ab0bf2144403883ff178e19f23bac0c3003602b405585f90a22317c2044691880a1f0a24bc2bf0fbd0df640a82c285b309bc1338dd2826b01c403582c3026a308416c853500d601c40368c0501ea04dc36386e31722030c00d80eb0356060c0c58be1015a380405542d980d601c40368c05058604d461080f5026e1b1c37180eb057e06ac0c1818b05b22f8215fc53d057d0b6603580710186006c055824706fa0b64625437d81d601ac038806d180a03d409b86c70dc61b14763806f18760344012808904ce06e43a18ee708760c9c0d58181030a305216cc0c30036095405542d58316038c04d42018a3a3fa209ac06b00e22e1409a8c6d079e31842a981bb8052006c28a8be6826b13045c284eb09de1434161806b00e22e1461082011722030c00d854f0cfa148441a8c61026a060c0c58be1015a17e4055413585860124035807101d601b46028b850a6a03d40378c3b00c206ac37186c10d8e046409a845306fa0b5416c84970eea1ec40dd8bef0fa21a32100c06b00e2308403580711722080421cc5f11bfd08160c58f60840301ac03880eb00da301407a806f18760184014801b073a3184024884b0b6a08143e5887510d61fc4100837d040e1a42102c06108720e043e688910fea081410386928f23010c071879097cb19142424b8580d601c46108b850a7a231a5c2c07100d6122406a80d117e1228e038806b0d2b307c1e18c20888f0f0c5ef42c38d2a111c038806b0586314c41ec3c318a10b0e161844702be20f23ffc06d00d60f0c601469587a20f2c22382c300e2375c0af8d1688ab148c3c386cc888f0b0c014801b088e0e7423d87ff08aa01b403584eb09c20f2c5f288a317d1111e5c282c302be) (ReplayFast.packedGroup 6 0xafe28988508323064415f85bb1702193c3408de316d10afe147818d0322294c1eb8115162e2dcc81585408323060c0c6828f074a04540c8864f057e0fc406480b10b6a16ec815867d170e143427d833b06b21b6c58e8a2115f62a344e58b6f099e0e040ea830317d91b6e3408a81137a28445868b67060a081c04b8cc8856f0a643eb82ba8323204c1eb828f031a0e9408a87f30a1a13ec19e8297054e286404b884d16c62a1454482b70e321b6c2a3819095130c0c4e24a1996262e740ef87170f2621cc43dc385158d1fce40983d7051e06341d287f310f6025c42689cf9e7a2dda43dcf3d1639204e147818d074a04544fc88130a1a13ec19e8297054e21ea4afc1dd12bd21ee50a8a1113ba0e1c43b82b70e321dbc6f9487786062592409c28f031a0e941eb87f3051e1d6679e8a208dbb04541fe87530eb21dac36e8475031e11440b785048fe7045434087a30fe6025c4268b630a1a204a426c1df070e37fa409c11520562a144268ca902de3f3c38c47f3962640ac2ab81df0fae2e723d1c115142a27e48158557070e27748628ca8874b0e943d185bb14ad1e8e32786811bc6292a15fc03500460afa38ac1d912d51a1604b83fc8ae71a0452543a5851e0f5c527855713ae28fc04b838707fa1d4c3c4857286eb1fcc0bd8196831b06341ba8dc512690dd60c6828f10ee0dd43428b4704560f5c1d24685831a29121d2cb03140a204c59e418d851e21dc1ba822b07ae06346e289531b8a252c7e187a10f1224b430a88a2868f1a044a3418d851e21dc1ba887b0fe61f3c1158dd107ae060c0988347074a04540c6871509f61a144128b170a830e1c50d8541012e3ff438b47159e7a19f450c89cf1629150650d87a31511063608a822b0c3e0f5c0c6850d09f620943428fc30f421c543c4876b173a0e1c451847703ba077c2a0895e973b27e453487a383be0a6415d46859626394c50a80970a7f14ec649418d845619f4670863b17422e745d18b931f8614140348425010a1e8c0b783350dba06345cf853f01c609b43424ce19e7a19f45098b11139f025c5c943a594a60f5c1d243478fe61f3c1158dd107ae273c08a83470d02286c58b8ce116d12096153834b06710d1e08a822b0d02394c7e187a10f461c543c486dd0e1e32a441283470a1a284458681df11450d1e193867d0c762e845ce8ba317261414034842502de0cd40c68b9f01c60d1c1368efa9ca728545b18b1319c3143404b89d3972619f24e7ca53074b273c51f8a4f012e0e1c1d28fc2939f274c67089ce9027077c04b88131f8521de018803310ed0dd643d8e53006a0afe1ba8367057d394e1f88e27039a06fc721c39d0b11380e3ca87970e361dbc15d863308e938063b784769bff228c6fecd4f07f937de59a8681169937ce2a084769be339b46544de38a1a19f26eac1dd203d374e1c38e3a99c30e1c6704dd186da10ac1f84dc58a26368e0bd8caa9b3f131c49b4d998cbe16ca52dcedb056e0a6452d4d7b8cca16ca6bccd790d0619fc5994d7996621a045a44d77969619fc5a64d659696357e3418b349ab735645b6867f16dd356634186811705351e5b48d458d062dfa604cc09149534de01181f89a63118401b4d1d8a2e153a68dc76f0f292b8e26884d315c534663dc8e6d0ed20adc31984709a2f10bc30c4d158aae2062685c71505792b2626584d51591341e01b82af19c7118c3254ce18aae17462e8857298af417462b48f791ee05aa3a8cfc91cba3b522e8c7510ba1336608a901c99ab0e1471e4cbb877216ca655c5050c7619f2654c3050fa531e61cb8c7583de1622475ced717011a4e34988ea8a9713bc2a54c6b8cfe295262fca5518bb19fc52b4c21872e104a60fc0651d61305618c82f497db2fb423b4c13838a09ec1224c098d06295256ec4cf09a2130c56e4bf584fe18625f9c65914511eee07487ba8237012408d420581c608125f8c0e91d5d1bd611186f497df106c831469981d21a625f4c5111abd2f9e328908e977b109c8354bab81ca3d3a5d3c0e51f0d08be134822e8f4f03ac3d347a580761e92430c51310c11fb628787ec9223071c488481580ba20523efc4170fbd2e4613a869a85ab010c16a4b8f864a331a472c0f120612386141904a91bf144c7eb408181e2020219bc2a1066d22f62f48fde88f3165c23c48b7824e36aa449c32520f5221613d8e028fe71fcc057887b8042008c43bc23f01b60fc2432c58d041521860bd850690b719ec428c17b109b1414324833c8fe7031c064823f006a0fc2274c4e90c4e23b2386c43504fe0372384c273047d173e2188f4489d320c427485cf11c913a62f485ed106213a43ac870f104913a641887090bd2021404583fd087e13a43f9885089d31c242e784410e1a19ec27485528fe70e1c3f94825810a022441288d9102f077c12747f3887e216a274c70909d210fc33f88648e1b1c240458085011222f42f685e9102e22dc0ef824f0e1a1d5c1fe838310ad1fb60bd87f88b9f173c3f68fc50fe520760de82148fe720942fb88d88fdb173c3d08789104a17dc46c8557103220322e7c08b010a022431085cf0f461c3c12647098e1217d4442470991b2021404487090fda1fcc2f885eb11be20747e281df10273f343d147f38fda0214044887b1026179c0ef8877049e3f9c7e247ed8be617e443d47098e12)) (q (ReplayFast.packedGroup 6 0x2d2c50f8a8b03be0a642ab865d08a63cda439c7d510e53f9e32682bf0a2619f42fd8893164d3cde34b878d11cd0296052849a9acf3cdc5b64b2782f62c7c3248339069e1934289867d164e3f7c6b388609f9f14745c786411f9d2e865d089d69fbf147c7e64fd78d6a3f463a687de9f9f04a427684809f9b17c479e4b518aae173258fc51302f63f6c2848b51163d3f260ef884f049e1c3c3cb4fc582f63eec7ed83e316a214ca7e1c403032d3ed60ef8cfc9f53077c5b94a2f870a28ba7c3c37107813de668d857a961f0e1c5874f7785423d5a6fcc111098211c215fcda3057d33761c08df907ee33727bac5bb1ac93d963418b1b087a2be2798c0c90a650afe15f8f311126144c79e817b16a2359e29980c91acd3d5e18f901a9e9f1afc3a048778532075443b4f45888210f45684f378bfe2d9a798cd5b1e27144c4774f0d885a0fc271ec3811c790afe0bd8513057e141a77dc5b516cd1d563aa876c9df30c64772c34b06b53b3e010803507393aee327855f20813ad61158095049d3ac61c785889843147c2fa80a5184137f659a84d515a90b6e14c865905b52d460658dfc964f063458fc42d0a652b7658f8add15922c9a11cc027039e08e406e4b1f963e3abc5a84b1f963e2ccc2668aca9d5f131c2698ad69d57023c0168a3696a32b942628b50964f2c9c2648ad29d3f196432a8a869d2709cc747c0ef05290cee047809106753a3615682af006d39ae06d80c90529397632b865914e9394e08c8e8b035523be32788ee9ca3019475a486d86960c644364e0183aa0ad26ffc433077137f606b81a71ca1368e327887f8bea381a1bace2503e50afe28982bf06ea17d443f4cfb8c5a33ea36dc053015506360c6850f1fa2063428786db1bfa3cf42f78da28db73b740c686db1bfa16ec6d1c4ed1b45257e0ef895e9bfb1fb40c64df38cce15ac3254da981de02aa38ac6450c821c5251bc33d067209f411f4975860a0c244ba47ed8ca217c47854715842616ca36dc18d0ca20f5c28787ed0cfa17cc2f785f11b5237cc5268913147a27542ab80970db60e0c51b46db8e2a1b6a6f9c18d0fda37cc3ac86510a1e19f42f785f11bfd37ce0c68da90a1e194433e85f30bde17c41eb8a21163a2ddc0ef80970aae1b6c1c18afa9b5306343f68df3122a37cc0c6850f0ca219f42f783d7149e155c2f885f3147e275c04b8a39070637f46d44df3831a37cc28786510cfa17c42f787ed1bfe0d1a6f9c18d0a1e194433e85f10bde37cc6ffc4eb1b4537ce28786510cfa17c42f785f307ae2ba42ab8681161a284404b81df0db637161c18ae69b47143c22d847f1ff60d9c6a7c05b073d342e332864a99c31f5c15e4ca98a1e116c02e805909092f6e59589fd19d226824d1c1d513452c3e5879002973f114c5cec385210e2c3e5ed879495d32ddc4a9c68116c521de18182b49093133c1c2846e8ea72bb421e8b128dbb28fc21e8a388ba315cc52b454b870e3fda0c8c5bb149d06360c88b47031a17cc2f88849032224d42a5818d03220f5c2e885570dba077c3a980970db61fce1c18ad48ea717c458146dd8be628122e8c5ef1679152e5228191831a17c42f983d71092152c4a985f10cf6294c2e886dd03222c5a36ec5f10bde19ec58780970dba0e0457445d18be6286a2a5c18d0be617c442487530ba221dc5cf81df070e2e74654854b0fe532a633d854f0eb12e7e0c685f30be221242f78b9f12952e8e84284768a9719ec2a54b9f831a19ec3a985d110ee0f5c04b86dd070217bc5764877831a17cc2f88849125a1d4c2e8818d022a17c42f785f31626077c43b4b9d822a380c43948778aae0f5c2ba878d0f2e1e6438d8fc315122e7242dce010f2917460c685f30be221243a985f310b62e7c48781150be217bc2f983d70ba228843d189dd17461e5c38d88770fa52e8e4518ba183ba25923d1c2a720560d2c331831b0f9e0bda2e8c3870aae1e8c11585d0973f17c42f989f890b717bc2f98a148ea70f5c0c685f30be221243a9885a8f13008476f4753973e2e8448a8387012e0ff43a98789114607644b64ba18be228fa5cfc5ef149d216e0c685f313ad212633d837510b50ade2298848831b0adc0c685110a9e3cf46fb4b7385320ad250cc7d505790ade0c68511056e273e327867c90ff14440bd85050c8a192471b858907fe065a428c8490fa52136280864a856f063428882b71b46153c79e8759868e255a15bc18d0a220adc3ac8f3d17011d66340854f16d10ade147818d109a1444428887f139e1d640ef85111e7a04542ab82b71519273e08a83d70eb2077c33e902b069618dc11587cf1f8621b43d083011a1521fe28889ce90a31444340885110fe28640ef8557022a1f5c65482bd061225e243fc5570d0228640ef887f07ae1e847e18a89845640aa50cc5110a9e2842428c54f16c52136288884d0a223cf452b484d8d02153c52546db87fa353c2bc4191870e025c36e418d831a0afc0c8893503222d1c0c886db0c9e16ec6f18df69027015405946db83220f5c1478a451606281459e809703be2b541c18dfd10e506460c682bf0322254c0c682bf03221b6c2dd89570c9e1a0433e850d128d1b6e147818d057e064448a86db125a255c79e850d0fe7251c21e89288db70afc815890f125a252c48c81df05320c142a0ccfb11450e9614c83050569) (ReplayFast.packedGroup 6 0x44de01d80788a9b075c28a84eb02da15340b284810632069489ac109029944c600f9130a26706840c04ca18112021c650513180660e7a897cee31d6544b628a8feea257061c022809a8e7b1cf435847c981d61f22894c1c504f60852893c42b06da0f02892c1f51e4a448e14f831300b20b1a00bcfc1075a004400b87b2a24311e483a85889edb0f247b6511f86ce3c3287cc5e921f144762148606a2370fa47dd5119822a1f4a88bc14702d5237e31488dea22b105c225510b9fce00dc08f82c6a1a70c5414f90d32215434632990d0a22717ac79e511188c612ea887c3131f19443602e909aa2170c547f651098f7a0862883c5a31dd943660f990a71c893e1e01e80f7030a039c0b990d900f1244648883c11f0e00d41728218a20b0b4c1118e84a207123484250a9884a42a2880c419091e42a287fc41f06c60eaa87ec0f702e50736120823d039a177287dc35f078a11b41c44bf58bb22fd287cc5610bbd1fe628787f8a1ef43cc76d50f58fa643ce83f901ca1e30c6417d406180c2219a60ac06f00da3052748c0e71d2123c64788681118d43be323863f05f543b62498f029f9f16bc7e750eb9b5607e2865c315058d2fc620c8bf08b5714842d550158bce432a6c4c5131b1131e62fc8c789fcb17d47f24be98bd62fa2808c50d202937ae2879010988f198c18e8c469117019c44544a180ca1282466c4171bd5103603288cc8817103433d840a8f8316343e080989f570f4402080789e072fc41e58e2f1e0600540018faaa0d3021c8344e63851a398a874c78f0af5439e08a8edaa1cb016c1ce50e384c60a1c12250e18bbe22142d94411811a024c20850df82960bea86ec13f05f5436e07680aea1b31b4434f50d78aca423a144c2630512091286ac1f321a706f473850d1853e410a867c22d049540562949014a19b0ea45af41db83b63b52865c6090bbd338e3328ce2a193023c048833ca11f17bc847509b8126426a863c1a7067143167ed908d88be4232861c27304f2177a85ec273047939d602e8e75073942e628c89ce9757011c5d550b1837e090a853c2a1058d3ef60188fbca13b193c85b509b86ce00da84bc31f1f89423e01080351c85421607a81368b5710842d55071887a2c72835c27d0489418e2e582309fdb051c7388fed20bb0a0410b5051850a1872825c43107753ff67fe8a20a083124c8344ff18ac217bc45e85e3037e3fc2461c8c3183940c6786850882ef05dc28249bb931e26ac26789baa043199c7ed864a8f3300f403c45cd8f32173280dc1d51da9403e17d81090c953ff65c0822d15813fde3348ce29fe3178c306823c9fdf13ac2a94fe785460a9401b4fdb85523f6a7efc1a502d53f6e15580369f9f0a0c10b462b8c5611ba7e6c66908c60aac3254f7b9ef637f67bb8dfc9ce319a47384fc5824e0b2a7e1cfef09e13dee57d8b4d099e2dba7bbc4d309a22b9a549c4d315251ade03486b69ee70404081864a9e6f17b433e4eab8a3a066a119c1b904652d964dd820716c9398e14380dc96470d347bd4adb8a3219f24fdc2730529279e4fd84d3098e279a4fdc9fb099a2792567cacf09a6131c56d4acf959e13345914e5d8982154a22bc457056934d633f8a8a9807300c1e58d349c93195c5ae4d978cb22a2a6c4c17b0a1133ee6c48d970b9636423fbc36507791d4e11c851919f61d4c324863d0fed35663dc866e99f708e428c87530c9218f433e8cfb0bf51fde3fb867c9a8b077c5104541870e15023fbc51902f614243fb90811fb614b42958e4c99f705ec7e1850892bb07744ae4b1f8a32154a51bc41f1f591d4e3a9817b0472146451b833d032e008483048a386420d6a439c74d0eb91ede27790088ea705ec19c834d069e3aac11c817b146e392401380dd07c614ac4304541870a2b1215fc383196108e611c82bf16c61a0411c8753057e2dda11cc7531dba228c2a08b1f04720a9c14b875319f6356c5088a810fda077c1828b0d1b8a21cc15a454199f61edc58f8239054e18f414b87531bee356c5088a811ee6077c1828541161933ee11c82a10ea6174258fc68111471edc72f82390c922c7a11cc8a30471237e67d85748fe3199432585698ad21fc211cc75304723b723d0c31906b508e63d087b711be08e46ac47a18aae1edc6a288df02f608e44128b1f1cba11443d08a809ab33abc59a48a38472228a6a2c8df1eae292a5d0c03503ed237e34088df04733aac0bd8e37146e0cf43e7823891bf1edc451c45b163d1ede3a982bf16ee1d4c5b787530f6e288211cc17b067a073401a8339069e144c46f845f0a5e142411c8e4907e11ede3db8f770ea62e8414b863d054e174476e8d5903be2a347b98b1d11461e5c38d82b50606272a5d0cf770ea617440ef87531ab21edc15f817b1c6e28dc010803517422c741d183870a8e358a5d0c17b067a28dc0e687cf06720d3c71b8eab1c923dcc11c863b21362c7a5a8c5f108251ede3a98df68f430a6418286970f6e19ba3a9c7a1057e2d8c3d082bf0d062dd47ef87528f433f3c44987a08f4741fc23a47a18f42398c7f347a18a3e3f346b28d470f4605ec7e28e4908a2190432286491d560ce471b833d146e0d3c11587cf04720f8c4308431086a16cc6b38b510f421dac19286751bf206523d1cfcf0f452c9e0ef8ba08f47224c3d18e63164e1a0c6048d4516ba)))) (q (q (q (ReplayFast.packedGroup 6 0x31ec1768c889e23105c20c841b083a323c6468c93192a0db42578dfe90c703c45e780df018e218c6418f1123ae085a788c0df01e22f3c4318c83018e3c4464691d9042d3c460788bcf0112018c06f80c9018a0f2c7818493229a1224649869d0d4e1a8475e8765237e09ac6448c951e6a187c7888532a3b300d406483baa3af2e4c20b84190836323c6468c93095a449a431c26704421bd443191d5a34a321a2d3c281172600c408585a70c963fdc332821c8b4f00c414085a7042d3bce20d8ef2a317069c2ec918aa39701c48e551d38dea47461ac8c86a397472c8e7c4ff191d472e19a8431034e412406f827d00ca022c20b86bd0e9e472c64885cf093e322c82983b906c20f6c01a91cd8b9209128e5c0df00ca105c794c08b017e1b947944983879e260a8e4c04f1902468c10f8c8701e231fc0b080230fa232541378c7b01d6383c20e8c8f1c46401c244866520d231f427f845f0971383e20b808b01d63e747918e111916414c64080230fa232548e38c8300ce09bc10f8c8702c232442a183cf1c1d471e2d1903d0775471600e80c11c21470e2c591c18c4a186a8d9c06b01e203721a2c0870172000463e83451d220c9c0c18180a15b037c061807f229a01e41118c810072320c0de909a9d3701cc1808163028e037c06488cf1f72323478383cb0e921a9c03f914d00f2088c64080391906161c8d948cf81be322c7d5869d109b1cd43ef479b8f3601fa179c2ed19120a0c17582f3237a04fc0a1806d059a2e4c049842f01ba037c63f88e9190a07142ec88cf215a169c42648e9811209a405f8e9b0e5e060c75b834518fa0c9c0c048cf850607142ec88e9215a233c11f51bf811209a476151bd828e106420b8c8d2377388c64751b9844a088464382e3190541163e3904491b73c7c7cf8c8b06c6105c46d83ad1fa21d0246dc3d71f3e102c82980f10b16236c64881611e4638444c18c871902008410f837d1905236e07584170a863db446d87609e3f0f0c7cf8c8a9dcf055c6484b9189263c7a37ec1c518fe091c6428327036610640758b91192a09ac37e4b9184262e4237ec06901121bf477351b79e42032401a85a3077546d678c8c8323461f028d9c1bd21d5233e27d88ce8f131e2470851b1859a14048238eb2981702246054865879621928d7d129190946b683c8c84a3571b7c07581571e5232428d4c3cb179e055c1e48c90a34f05540ac8bcf079a32428d2c3591911468e70a8c8102aa087c6434fe39fc63b62668c59919a10286050819a98cb0f0c1e58c64a34337dc651c5d1022a1d62413cca3104d1276252849d0c9512b625484ad0f792e565d983fb1729467e510919d8d0228428cdc4b30c95466633484b882ef144c0bb508f87f60fd46474f0981d23c2488a43a3806a072484783a2a32f10cc7e785af006a0f028cac48f0275464e20c85430792113a8c8c0530261463e1fa91150b961d743a683daa31b016c098511587ea44528b6c0e907aa113c78080789a733b842254d1fa0f241d413148a780ae45b2446c10b0301222644484c709a2229a444c88909962232679c453098e11c2208c5f508211cc63988cf28823146c1c9841083f3007401681f899cb17b468f47058bf2381a2e6d0cf045a1734382415b82b6339267accad1a72062467a4f2da036339e79690ce995f0624657487990f2339a8c5c5330a1a1422603cc071801310e61a85cb188546260c381aaa30f11ec1d04ff98122023c7fc518588be142a8c1d007081d0ac601a803305612f9628d839317ca3f928c0c03308ca3eec899d1330a0545fe04880931eb131d62fb839918e945f6131917b81de02b2330c64f0cc145ae71490a700b245aa8bcc6791e353d2631285c69493193c32685c694471a045114a0d8c7a432460d49d192ce29240ec89d0936f01747a483a092bf257c50681d5136d1c7631882b48e271c4c38e517781ce01e28bac79b21fd45ce35582d4a2e31cfc39b516f81d23eaa599c945022a2cca8b6c64f0ca23832480c115120143ee02490fa85ff199c17f432f853608b4197516b846e08ec0fb4f938ca23e4a67ec1dd06060a6467e51658b664594173864aa2d30a0473e8215038e0b128b3c49f1c45459614090a09e8300847a0516380a602ca8b0c51b072611fa430c3e910c1457e21a842d1f61431e0d090c6a2bb018c03280691809368620c841d1b41436e33d81969ca7116433481470975277e07a8e52939b012c86d495993be27340ee89589fb311647ec41d783ae145426e915b80b611fa8acc14702d14546426833ca02b10d48a54d3f8ace4052651d1511946062469f51578c4a23a28aac51d0909454e3048fb0a2a3062c6514c9f8316061464f420f84da083a6a1c2810429219621388649a0703ac35e4cf784fe091265bc51b090d329e6538189030a32da653cca70316350a673cce7191932ce6598c8299e7324467981871a0533c6677818719fd339e680818719e132ce673818719ed1f066458c83191a109c0da835f078a1f02651ccb3030a328a4b1c9c312d6077c4b1514f83aa07645264375809e0dd28a6c03f00f1452e1428618a293086c10b82e50f79451e017839ea28b19fc4aa514381f204da8a0c19f066a37ea737c4cd0cae0c243378e6f1c0144fe2ce8216a27b41bc722513b8cda171a339c5870ce544e61b1841f0759) (ReplayFast.packedGroup 6 0x1acc8b38c908d67034464186730836324c0d38c89034a31ec16b8c7f0342411c4458543225d19ce63f86731912068c0cf81a718f6411c649853d0d66324424681370d9a1d943bf87a70cfe1362359c88b18fe1acc5e786731912068c63d81a7192614f40cf904701a2320c0b08c8705a644ba339c88b0ce6206c63f80d11906019c13680bf0dca23e463d81a51dfe324a47cc0d11906019c445881b04da3b0c37882d70422004c75c481b9116052464680d11906036404580870172323c63e836d033a067c63d8c891e8e12241dc46b39116034464186b3010e00040068c7d033a067c63d8c8911f23e6a359cc7f1116052464680d1190603643598c950b363bb4645881b04da099c6448c85034e455c6498fab211e14f47a94bf18eca112240dc0d9029232343598c950b363bb4645888b01a2320c0338ec30d423eaa359c88b0ce6052464680d11906019c06c826f1d861acc35082211f5601e46408c8b0072000c1b28587077238341cf848910361d0c2538c7a911703ac63f46738b16052464680d1190603641dd83bf200e0dbc2448c8f0116051463d888b1912067c0d3850a85fb01e400383ac82930344641814918f6068c644826d033a31f40438c7f01d60694649806717e22f3c1e58ef30c3e10647618ec105fa19cc2c68ea9192919ce10583ad0442088c1af8c81190e19cc6454ea9829231ec63f80eb033a31f404380d11906019c0d18c8904da06946498bf1179e0f2c779861f01b2035c2c5861a97e3052463d815705f91e0e1e18f6a85fb052463d8c7f034a324c29e8c910aa20f24245814515ad052620c80d1190631fc07581490926324c0d381a1191231f4823826d05ae47fa0a4c783191231fc20c80eb1e062f3c0a48c9101a2320c70a81611902321c10f82d305f91e0e63f841901d63c0c5e78149192203147918c8104120584643414998fe03ac2a18ee3029112b637181b0829303446419195029212b230bcc95191e0db43e84605a0de0912256c2d7191105260d1819f034e31ec82381a91925034630b80d1179e050c30240d181a2185c63f80e700c6069464981a3191212b403b86a1029244a4642841b237d05260a1861681a3185c06b80d101962e4c01f80411902322c0de8217042a199c17581492089185e30b86050f06325463d80c501ae3aa46468bf10b1640ea754c0d7236e20762d182168f073aa406280211c22185e63f8c7b0f06325475481bd0c2d1e0e5e7841d0f0600fc8758c808f0712b440e80e70f0601dc00690768f07018c25680e7103a1f147538c7d04e2067c644469b807e3202302c0c501ae3c8410a44ad818a035c3028c7b034a324c63f84ad1ece086c0ab8c910d3614e464a84291f3a168c645878319193d9e302814318f518167b3860509593d9e06b82150042031470884ac8c0b18142c5859d0b4632546468bf1818a3e7464582cd18fe109c1af80eb078647f41d68c890e8a067c0d38e2f208e3cec6494605818a035c81d44ad81ae2f3c302906d043632048dc822518f6321c16f84ac8c0b2f3c03180c501ae162c2ce85a30b423254646842717e231ec0d1819d191231f463f8271010e039c7d686b50d76322c76387850c0a187c7b38215225206cc642822f048e0a527b3c0d101962e4c10991b905d605248228c8097e3168c5e78f6717e2324c0d384ac9ecf035c10a81bd19022f3c1128c8706b212b62568c7e97e3323424982cd027638bc5f84ea981ae44fa34dc0d702861a6a3c1c48b2152149e29387830e89121628a8484903b0b348948c8504d6022406b8215037a3204010821b018a38445e78ea9084e47d2256cbcf01ce322406b8063095a0b3440e91290436320464285a30b3a323464a8427237e1a84488c3cb229912b65e780e71912036406b8b9321d632041128c870c2e325413891fd191a168c10b90791222321424484ad0112324c2148c1e8c2f036406280d70c4a1674793861720f23d9a8fec271084e47f42498c93034231f482391ff810e3ae28fec40d183e02248fdc011190a0ec42c59078a1d72f3c07380d7037a2074851906d191a162c2ce8c95084e3eb4645805d0b0e43aa8fcc253052947de1668214a3eb168c64651f198f647c42498c930b1647d434c8c8ea3eb084c0e281c70502069c27f87d8a3e738445e751f1838a32140de8c81091200d4016802704d632548f68e211926124c64685af23df10cc1e051ed84d632542ce8862a3d7068c0a651e3885a324a1a4cf9f19160bb464482cd23c6168c1a483c31919478e13a91e28693162c2d1859d191a325420c835f04e20eb41a48744a3d303a477f51e7882e0d841ed4ea39d4606c28f2c20919120bf464182810b16478e078903a85fb31fc03591e30b16163464a88db191e03c42178093050a03740cf8c7d05fa455c64251e3836a08348f186f2a3630824644821f19060a0407887891c22008410b858b05a311e41778b9305ce192c7cf8c8b06be106463f88db0786323c1d687451c5e46c2104cc7f00d20b4420c80eb0412320c7cf80f104ea3844645802106be0f0c10b858b0b3a0eb464a87450e9209c471791df1a05478e63f80eb0dca151c0d8420985a206d410f826d0412478637986f11c5e3b0c8efc00d1d6547761948174a3b71e143024f4780ca0b5c0078ec3027a1bc40098210801f00340078f46a3b3)) (q (ReplayFast.packedGroup 6 0x1444282423380ce17242ec823319090b3e5c982cf192610942108c8d191e47bc74c919a859f07ec20c8c8c83f712bc8f741b98282222c0828c7d021e320c03380870212041c05a8b93017e106c6498419082e323464784af0b4a449a0a0c88b028105562e484b11909050664a81fb0282041463e8087016a043c641806708521aec3c2803302aa324c0dc858d077a32320dcc0b5223a17240dc4155821e320c033810518fa021c05a84290d763a240198f85191a16340aa8c87059e1f3446e8223190238545e74155821e320c2c68067020a31f404380b51d861a847608155234e0bf45e74429820e041421484270846324c6468c8f1c66449a0fdcc95021e320c03381050b1606e420e85c90b16325463e8087016a1aec3c286068373041463e8341021e320c08380b5006212c464281b9065207ec29182cf045e321c1238155179e1074605822119020c7c7de452381e61c0436a817489630ce412241fb915a1bcc3978eb6821f04fc29140bb8b5216c432540b987be0c9c8e640b5816a02ec64a40b581720994018821504d632141388c89021e323405c80bd016a09940798031059a0bb463d82170b1607ec1688bce83f73eb47598c8b1c5e205435189111901043e25880b91726043c64785a703f632522d3c033006223842d785d5055617f20fdc265017200c410a810f191e10ac258826b190a176c0198b9305563fdc1dc410f896202e4132803107ae1b4c155869b19120bb40fd810f192a09ac6428e450bda3ec410b410f806616bc8f784630b4e043a34dc2ab096202e40198b9304e209a464a8c850b5e175c2fecff723dd07ee19386d3059a02e407982ed18f607ec5e78eb30d8a1b442fe8433192a09ac0ba8c85066a31f22fec02b041907ee36980b905da31ec16680f305be3acc71786a3214e0bbc15583d7006207ec7e78c9483f712c405c801f006217f413588bd190a08dc3e381fb0d351b4e05c82650a4700c410a44b1817209940188215017202ec64a826b190a304c138834b19110a461e58f1f179d02ee05c8265006244fa05cc265004a00ac01880d1190609bc1338c95190a02e405d823f0522186205dcc8304ce32141368c8901760cd4019802b004a007c74680b904de32540188b930bae148c64986d308c6341c258810e8da7119c8c545239906099c642826f192a176464785c904da322405d833518fa0c9c63f80bd01e600cc29e81750dae1d3c3c383df0a460d8c2448dff191902ee64180d10056099405c826d1912009406e8267190a00c41468e448173320c1338c8504da32241378c95016a0994079803101a22e4c21a8c9301720d5c12282cd055631fc1ac85d70a7a403c178912f18f502e61378c95085e323c2198c8d06c600941338c8504da322405e80bb017203cc019801f00560c9c746833518fa05d436986d70e9e0f7c3ef85c9191621d464081b50d1a00fc7cf8bce9d3310bc2ea906683933a645c981c70392127464881c5006a00841dd8c95190a03242158c8f0bca172c8f983d515e93a6601a83bc9cff0b4c16b91d48e2b0aa438a8df291f31a84032888b237e321434e800d1d7a09b4641859d20f1212e032888b00021f1c34e86a10e7e1b0c09d8eb30912003400a881b192a465c64684190f3e46fc2c591ac8f8f222c5c98fab19161f1c03c83cb07aa323464884790b4612741de400180ca222c0008007000600fc7598c810d9a1b1c83a87490b161e7c64685af192a206e20e82711d851f060338c8501123a0a3bfc22519011d1e21980d104f246cc00e80808dff320c64681b501321bcc71786f1084e09bc033888b0dfe32440b08157190e31ec76182d323bd1bfe7cf87c08d67109c034826b011219ce4458c7f1d3247a221dc275052a1064216807b191e3c1c3a387850876321413585bf8b96181a21dc275048e10b46478f070e823b1c21d82532252071412b915f21c60d2c64482710d3110ee83c8217190a06cc118c26b20c501ee44580d10b1610345e783cb0876320c13a907520f22e1c8498217052a32046428435085a06cc123803f192a323c68f826b0b9617dc11885bf0dfe0c6c3508c87044a01ea21dc58b0b1a409c64a440d81a231fc8e288db191e10b478c91b3190609e42c68c94841f10341d541498292008c0404149a09605242d18c82841b034413291b2829310c41dc84af18f612a4244904b0b1631fc03580d11726083444585950b361eb464a826f20d23d1c0a48c7d1912472404783331c22408473f4149a096162c21883b9091212bc63d81491912222c6059069190a472c63e420d883a1f4464a414985ae212c10740d181a2320c445867318fe052464981a5034e068463d8c8918fa411c13682d7010e3ae421d912e829331fc29e841b111603446418067029231ec0d1819d191231f413680871d2d052620d888b029232340688c8301b208340cf8c8904da0b5c47c858b077e401c2448c8f0116307a106c6b3179e19cc062820d190e05846488f9d079e322a106c0d119061acc5e78e15190206d463e8c7f0a7a106c0a48c8d01b20b4c7ae821f0d961b347448787041a162c1df84890a451ace339888b029232340688c8301b20f541e88c9119163bb47dc85cf0b16166c24484a71926325463d841b04de3d1c8348c89033e31f230bc4170c2d19ce3398417191e106c6498149191a) (ReplayFast.packedGroup 6 0x3447cf80f1238a07ec1198081192a324c251842d095e32448da8e15190107ee10e8c7f191e236c64684a704123242040c5211f3e322c0fd821d04f6129c040836d192215448e383cf050726248e48c8284f7106c7cf8c8b03f608742448c8d07860d7c29383aa846710bc13c91b2843b31fc00280d1029a46f40ab8c91043a32341e48f9f19160d7c1198c9309160eac39f91aa84670014068814d043a323463f88db191e0d246418f9f191603c4049888b237a103421681c9234646cc1328fc0843b055c6488e230413323c63f8f9f01e2322c20590531c1e260a0fdcc7f0a863b9a0dcc18118f905060ab816118f6321c0a08ec10371072620c83c31d7d06e620c8f9f01e238543c48c8b19020b341e1835f236247941d6414182c2321c0ab8c7b18fe236c647809300d203440a091b301e238543c4903d1902162c10482d1191105560aa8433039220720aac0bf01a2424a0a0c88b050209ec1418c89190a3254044881a827b039c1668063000a034405d8c8711d2107464a810f0f76106420b841b192232346478c930b5e127c893410f844a32042ce9074821b02ec64340bf970e41d4640803f00c6037c06380bb190e089403b86a1042e41e48eb8c85237e218c8ec40bb859a0b8c16f82e505ba31ec4258c88817300fc8bb8c7e816b15842c4402586ca1f4200bc2830b3a424a008c06b0889003e13a800f191a085c2c5859d192a10744458fac801f09d440e4005800a323420c888b002e31ec0088c83001e0b4c64391a5002e31ec0088c8305ae003e0078c93017631f4012808b239d009600b80b918f5004613a80bb18fa0434019801f004a00ac0188b93042a085c2cb9020801f00c40078c83017e0a048fb800f190602fc140801718f600146468493017631f4086810b016a03cc0188b931e761b343a4888b027a02240458011190a323c1d883350b16304c10e85db05de192a05fcc89000a3234079801718f602fc79d86cd0e921b1c0078c830926019405a888b027a46fc8fd40bf801e02fc641400f802e31ec00782d702823222007c005191a043c64a858d002e31ec24980b501e6222c007813c8283005c63d82d323a1043e00b8c7b000a323424980b501e609e44458743017631f401880890116321464785d902fe0912084c425208102ee0848c95021e320c00b8c7b010e001464680b501e600ac0688279111605048d98bcf0dea106464380bb1d7105060848c95002e31ec0438005191a019405a8415085e10d435e8c8f19261d241b1849305220eaa084c88b002e31ec0878c831cfe042209ccf07191d042600281091919043e018837d1116167405f8005191a3254084c427002e31ec04380b981e602d475c4005802e31ec00280b91cfe320a05dc2d7234902e62d180330776005c63d80b501e610542158c8f0116222c3a1803309120ef2002c005002e31ec20a888b01e602d42158c8f01163ae2002c0330776162c1dc80b5111602ec649849f192205245e7810f07aa1b2c71780b91d121a8c6418079000a084205dc88b00660eec2c583b908c6122400b8c7b016a03cc5c9841b027a021c0078c7d1906042c05d40b9806202e413a8108821f005c63d80f3091204e205cc01718f6019405a80f30066043c13a82731906321404480b911163b0a087c01718f602d40798033004a00ac0688b9301ba037c75c808718fa042c08687ac8213107464a85af042d02fe13a803123ed02e636386f102723c544564017802e02e413c8c948173005c0828c7d010e042408380b5172609d405c810f017e38ac64640bf9906019c21380be821f005c13a8c8300ce041463e8087016a02e421480bf91161ad205cc10518fa005c13b8c8904e6321419480f30da205d200bc1b9192a107405c8017191a00cc7b1810f1906019c0828c7d010e02d4015802501a202e406e80df017e1b540aa8141191203cc3d782cd03f5005e0dc8c9502aa00ac01280d10172037406f810f190602d42c684272352005a0fdc1fb06ad055601580d101720504644810f190646cc0aa41b9820e042405c8b9319a2470205cc1411912043c64180b9234605565e7822323a102e60878c83111602e4642841502823224033810518fa021c05a80f301a202fc35d86d51d1205d478b8e84817310540878c8300ce041463e8087016a02fc76186bd0daa3b043a780b9192a0554215842d191a324c2c681b906be322c7cf8673179d06e620a81b882ab041463e8087016a10540878c8300ce02fc36a86bd0e9e02e4079803102aa09140fdc32702e906e68d483ac82ab323c20a8087016a019c35e874f0b9222f420a8033003e0f7c1ee836107e60e7c64540b9882a03cc0188433085e3234647817506c602e20a0c10f1906019c0828c7d010e041c05a80f300620d040a0888b03721b540fd8415086610bc35e8c8d191e1d3c0ba8363065205541ef41fb828204240838b9319a206e436a81411116041463e8341021e320c084810701e600cc01882cf03f6323c11984b123ba32120fdc0330282148c0fd8c8d1116041463e8087016a043c6418067020e042416786bd0e9e0d8c30e85c907bd148e0a0888b020a31f404380b5021e320c0338033020e042416786bd0e9e06e436a834101e600c45c98523191e05d41948c850962175c2e4864b07be0d8c64684b323dd148e63e823307e2))) (q (q (ReplayFast.packedGroup 6 0x11a440a8587190a38341338c8d08321ada03dc01700e2037c0408bcf1e7e32442538c8d079601fa038c071191a0014068814d237a0b3400b80df01022f3c1e5807b19120bb41708c83190e088c03f869d1d42242c00b80c9018e043203dc01700e2323400280d1029a46f416680c9018e01ec6418083021b16348e18c948107005c06f8081179e09b45fb8c8100c63eb46458815027a321203dc01718fe01c46468081179e0f2c00280d1029a46f416680df00c60b8c05f8c870b163eb474d8c8b191e42b4179869d0d4232543968345103501c600b80c901022f3c7dc88cf2375006e14f8317058d005e0408bcf002e006c64182750b46055200dc01700e20344086801b083a105c64a8c8f04f2024c06e401b821a04e46428267011202045e7801b0446321c445801700e201ec03180d11d861bc445682cd0282325413c80dd01060d6419d414180f604e46428267111602045e7806301123b0c37888ad059a1af43c3810d0036088c643801700e200140688141191e024c06e827719120b5c63d814d02b212242578c9117de324a0a0c07b02723214133888b01022f3c03180890d7a1e2c2df410d82720434642413981022f3c00d82211902222c00b807100c6034478e8027102a10c421584330c3e322c6498c8f192a31fc1e8808b04de3bca00dc88b002e01c403d80d102723c7400d8415085610cc6408c8f192a06d4045826f0f6504e6445801700e201ec0408bcf00c60344642808904ce2fe43788e89028204e406e84150d7504e66428093100204e46474141990a02244458081179e018c13c8277192a206c64441398b2a166c2f28c950b96200a086c2670112005c0408bcf00c6105421886731925006e00b807101022f3c0688f1d004e2054215861f1916323c02083d11e11005e0868c8d00f6034400d8c8f002e32140488f19190602045e78f070e921a9c1e5888b0d3209b46448359190e088c03f4017991a01ec0408bcf0036323c00b8c8304ce1a6200bcc8d00f602045e7801b191e04340688017192a09ac34c401b8036043406880931e32320c646807b0272325413c80dd00da31ec0a08bf51909050620c8081179e0f2c445806304ce082c1118c8706b2322416b813da37e1bc44564139883202045e783cb111601ec031826f037208841118c81190e0d646448027190a1f048df8ec105f9009e13991f88037043406880931e32320c646807b01022f3c3128c9504de06e411082231902321c1478e4d06b2009c00d806d191207dc0f98c7b05ae16d4189883a821b323409e816100f602045e7810d190631fc0a08c95086a04e464987450dca47a20a0c081179e09bc0dc82211902094c64286b30d3205020dcc081179e222c432413981022f3c2178138821b0584147867b1a3e167464a81b902c202045e7843b19261acc642912904a63204112810c8373167464a8161051e10540408bcf111610ec64986b303723214644912905da43b463d41b984e201ec20a8081179e222c1e5880d0d1d058603d841501b602045e78f27052a325430f888b079606e434384730132320c0d98c81007e058434e86a70e7e1d94783844f191e10b429f41b981022f3c1e5888b0c3e105403181b9190606cc6408225190e0d6464480bb225232148a686a1237d06e60408bcf079610541378c7f0d32323c2168c930f4e476c3b141b3a0ea39ec2da9124827b323406d8b9303660dec20a8081179e018c00280d1048e274c12b825d190a320404481b7044208946418c8706b231fc0cd8c8901ce04f413486bb170e3b7c38186fd045e06e20d9c07b191a02045e7888b079606cc2178c8f0f363c1a0d9c415191a02045e7807b11160f2c34384731726325404c8c830366323c2168c930d66321465a867c83671054646807b01022f3c1e5888b08e61a1c64a809919062e4c1eb84370876189c33e4161879601f203dc07b1906162c0d9862505163254137858d191a034420e8081179e018c0b090070862323c649808b0ce506ce03d8c830b1606cc7938295192a036c139858d190a32347768c8b0b820eec8038f5906ba323c2118081179e222c1e88891231d06ce03d8c83050e091c2c58081179e17042b881b3191a16341e58c950376320412984bd092e10bc7ac41bb844206d401f807d03c21bb435241b38b1601ec64180d1200e058421881b3086632520d9cc93191e105c0458081179e018c137867282c301c406e802f077501ee2c59079190a03440fd8c9504d609d48498161191a02045e7841508f2222c1e586b3192601ec2168f55191e0d8c2e58081179e41d4640803f04ea085c0d98b8700c62e4c4c691b9044a31ec64381bb229213f463e41fb8c4a3c9c68f85ed092d058613a808102aa2f3a0a4c7bd042d05068f18c8e81034714445808118f601940788161192a10740a48e151c22321c640802302ce050464691c719060b4c13791e111b905060408c7b074e05048d886fe82c331fc06887470466323446d8c8e82933e7c64580f118fe471470881610412008c6488543079e07ec6468149238e154414141fb99220f3c244841d111631fc0408c7b074e236c1af820f03f612da104cf9f1916020463d816119220824247848d191a0524649420999220f3c63f8543083a222c0408c7b15ae15440a48c8d11b60d7c10781fb991e10b41064081843a) (ReplayFast.packedGroup 6 0x403a144c5f3051116b62f78e428b53197c65d45a7882a23322d2c1291d5516861598b268b33179c86142db860a0b6a2bbc2a91be5115622a90848aeb388c207453f80b23992298c0e32311149e1ff90051cbe20d2007c25b001d108621083f50a7a1f7c43987a88a47015c1b383ff073d14863208908821b04341e48c64821b04341e783d518c104360868df48a37346c71d44bd8be63e4a258c705047111e632e83a90aaa081c2c844738e16094222bc213039d113e7118f2a888b157c7f2443b8cbe4022214c5170aa5109e08a8476884b15d43ea8334881b2dec5c185ff17010ec618a910b025639a20bbc53102ed09fe2f185dd04fe186a1d7c51b08fd0dee02d9186869314a42a843459f7a22aa19dc55f1a150cd614d82ba82930be417d828102910cbe2c185c086530c8418bc2c50c8619d2189c5eb1c0d0bce1a582a71fc102d62f480b4827b051c73b813d1fb64352177d0d3221d0bae02383890e7a026a172c1df0f1e39b438e857485c701c4322911a85c30c7483d42d7834a14ca142c56d1ea901be21a8513034e065c0378285011e3932142c2d70cee144c0cb828509fe1f0a142c2d70c9e193432886770a26065c1cd8285086a13fc0bd8f7120b222ea16bc285034e144c0cb82d702f60d5a16bc06f034e144c0cb808f086a0b5c03f867d1c9a40542f48c470b8d0b7633f89ca85af144c725852901a7224c6ad40c38cda356a037c285034e144c0cb84350186034c299817b06ae01bc725869280df01bc31e83191ce1034e06986251e69034e14281a70a26065c037806d0b32034c31e817b21e20d5a069c0c305ae1a4a061c0c30a263cf406985ed1e4d0b5e3118ada85a3106478142598536115a00bc56100e217d405a8be9037e015412c801684f70fdc631425d84ba09ec4cb42cf807601140238c2a85230dc41dc4283870e28c213dc99304ba0e044c5427380b63d7a12ec86b1325094e08a8bec847f14442094233863e0b1205bc4d70eee1dec39f86e3075602dc0d5422f8f923a2c79c421d832e014c0ca419980b201540cc421b820634c210ac053015908461b883bc841f0774670420d8d022c32105c22b20562aca104c309137907ee23384651c1507862968176838f17ac44a414183ba050415e41c58ade01c20ddc031003e07da0dcc60d0c1505867f382c881ab0e5406a4155a246443a0a0c7d50aed04f602c804f02d104e614f83151ce1043e320864905f1043663283d118d903462b385610b7902fe14d81df065e08b440b8189057502f622c9160817713847f440b9822a42d423b40a18bee1622041c6c1023102062638dd280ff069c299407b8bda08dc2f1407187d23e0a00bc0ab018e38fc11f40138bfe15642e6400f81de01540578e071d9100160758f8a8007125c30d842f0bc5000600082cd00f6320c0388c7b0006005c73d8c8123da46ba000c07b1906000c0388c7b002e030c0608081179e00145c980bf000232240098c8523da09ac6408c951cf606f42d6800e80270004644807b1906004c0388c7b01022f3c00b80df000a071403f8c7d0f8a00e401f8c811d4a094c86c4001802e01ec641801300e231ec0408bcf000602f406f82710002325403b869d11f2221a03fd05f2066144c050407b8006001413682671912321403d8c7d2156417a03dc07118f601ec64382d30006099c6428017002602045e780df0f8a010401f8c8b102a320203dc00304da4692009c00301022f3c0098c8304da088c8ea4013800602f40408bcf002632241388c95017202ec0878c868027000c05e8081179e020c16f80130efe321a001c0030832323420e86168027005c06381bd042e199c06180c101022f3c0028b93001f0b9c0074003802e030c0608081179e00145c9801300f6320c001808305be0b9c1778c87044a32040de800f80fe003c645408380e231ec00b80df018e02045e782150436168c64691f11e05000e009807b190603440388c7b002e037c0408bcf00c63a9c001803f1d723204166808281a3005c00280890116021c6428c8f18fa071482f903309f6028203dc01300e231ec00b80df0102474c5e7401380e231ec00b80df019202045e78063191201ec64182d7002501ee03d8c89017302045e78e7b190200fc00b80bf01be018c76f9129038e32142d091bf0d421f1a041c1bd002e031c10a407b80f6320c0388081179e02ec0b1407f837a411203dc2cd00e231ec00b80df019202045e7806300272fdc640807b1d7a3b0c75c869d0de2000c0098fab00f2084464583cb0b163bb4646407b802e01c463d80df01022f3c044800d190a3acc40a8e2f19161a8c7d5407180e2051c038801701022f3c03d8c83017e199403f407b802e31fc0388083191a12bc649841b094e32442a18081179e0f542a8807b01be018c4c48a5f10ae080c75e408380f61cfc00b80710912037c0408bcf079610645de90ff075e3254647858b22ae321413386b680ff01ec39f801700e212240638081179e2e4c05f858b214212ac6468f11209901ee00b8c7f00e201ec64884a3192614f436f80df036101ee038801701022f3c03d8c83017e199434e80df018603040028b9307aa02e47d58c81191639ec0de82eb208901ee3bb869d002e31fc038848901be02045e7807b0442088c6408c8702b232441ea854322ee3eac26b80391916)) (q (ReplayFast.packedGroup 6 0x4bc86542f586a20bd254bc67f13911eee26a87ba951f433c385876c8a5b1434296854e8247048c8aa4a5f8c9e15847e64a3586320d4c0a182f494632b2459a49319b3e24c2515c4e101791b5e2b186d682ef117c0bb41cd839a17824e9c45b0a1e274634380ff0a11265e4a58a15012e2c4a4c9c6810f99262e0628f3086ab194422d864a85ef0bdc17d83551f11260e1b28dfe923f2b642638acc9223456c240490b85564372484c67f16e923e62958ec48657433c394832a8d33114c08a869908e10c5614f8dab062a23c63d582c48fe311843f8481b90362b0a474c35b1d2a069c76248e189822c7a46ec3ef0bb9210628b884091b7415457d46118c1e184406e483f907e3ec2469d06f0485233e14c90be80c312f4328851d00c123360ea81d91469231e5ee8c45049230a2460cc991a420924696475384ce1d4a459c29b1f6922be45783f707ea334a457cdd907f6335a13dc27b07ea0fec5f148ad90d60bea158c2b10521228632286490e391c3628e8fee805300a438647af80521eba3c3c0290f0d1e160148784876300a41d8478380521e0a37ec0290df914fe014853e824300a4090413d805204f2142c02905090586014816083f700a40fd421b8052086a2b4c0290ad11fc601487f0837300a40dc489d8052411244cc029221922560149020911b00a47ea488b8052398a443c0292215220e014909a90fb00a4862487380522c8a436c0291fcd21ae0148fda90cf00a4746486580523c72431c029209121860148e2090bf00a472647ab80521eaa425c0291c15037601480dc806f00a401b48438a32184c806861a908317e484440b181de02c241fce230b65141e6fd85068a97152c6ac48398bf23cf2417c653053e0a42415c56721c1208e28f911281af035c40fc0c505291ef63de88e6903b40bc6fc801a8f7b1ef43cb481b9e8a2b2a405c64f0325027e04f87c2900f02cc6a5805501691f9e7ee88610c8a14441f480712282141a2a0cad30a822baa2b6c0290ad9064e2888f2e82f305e40c944b38bea386216fc2df22510f062598667078109ee13d8bde8fc70d7c1c446938bea1a4a2f5c5eb0d27145c844453b88323eb2191cd610a7a3652036c22504463612035cc1d0a7a3162030d00d047100a60308029118e14ec191406191e200a60308301103a1f9c403869300c20c0441c84c1103620743f3889900d601b40b1811109ca22bc22984710eda1c2c3c9886700520a3c40f880b107e0c0c4158653024e10e43f1887d21ca0afc04b88d304a207442f7900090170184180881d051e207c41c84c110362264035806d02c6044427288af08a611c43b8871b182a0d2c421880b1056075419a480b80c20c0440e828f103e20e4260881b113201ac036816302221394457845308e21db43858653024e3e3421c87e303a220ec43e47e780d601b4030830102c6044441c84e5103a206c349828f11662274411880b19e60c24183876d105e21043858653024e3e3421c87e703a2220c41dc09704a120762778838903713ac41c48038a1e3fd23e8c41907551e362fb8f92847708ec19e46058f1a1e5c393870f0e3602fa241cfa510da40e2008c31f025e3fcc0088d411cd24064270868f02d338540b14011a0321924097831f1cd2396c24180110c0a22847cf81688c0b04bc7f990190c92120c02e82a50c862e3c3e880370722200a13ec27d0c09200e4018ff2902b036c1ab480380ba07dc400c28f0b8d1fd63fa8a8f08822a5a3fac43d08862a7a3e8c2a320311f364af89d082b71f340ad46ef906a1bbc28b8f2a8f9b33d40c5818519391f1e2ee90e28f8b0d4c1ad47c1828e059a3dec70f219d1eee5b58ae31661109e04b80008717109c08a8698813b027422641c987f6011c1e1835f039245c41c547b3810e39423d7c08f0f0d1d4e29e87528ce7195c339409d9dc202723cdc089010a022c6674109810e04223c1c12109050ec6049878307611e2e33f8a9e8f1319fc58d47878c961e162338465006d1e0e1b990d08eff03e48974777915646342c4431d863a198c663456f880a3eda11ac5ed0ade08d42ef470d81221c323b1c0871d791d4e20b80eb20ca3c3a199c19f066622323a7cef70cdd1d263288f0a8daf1b5c70e47478b4225b43a1c1d903ba275a0c9c11d03251cf62628b5e8347068c1ad44f589fa1fd427a84808587103c16184088e5f189487c472d83ba096238ec2910b651c0e8b086451fc91c0622c84e108fd1bfe22c84e108fe17647ec836520951bf622c80bb09c21764090836508fd1bd600e91468de724d426989288de300cc01181308ddb1b5415e46d7a0962302140c3650bb1043e08782810a411b565168921022a2aaa369c05d1c591b2e71c918c8d7b03847a546bb8b2a3bb235bc64702911ace553891f022a28aa352c0f50f2109a613682691b491a6e23b907f06691a6683f82ba8c0b190c31e86490c091a3e08391ea8d0f44cc28446738cb229e2258c4e11c460ee421885be82430484096803686270c4c258464181d6464a311c3e523011876071912a8c3715c43a94617883e217a305c3f523cd181e20c87828bff17e4652425584aa3a4a2fec0f10f1117ce2f88f908bb7038489b45d989c2394a2ebc42f17e9175624590a88b9b061487e45bf8a1e3f4a2dec5e722a516c60428ca083af11640eb45af8556) (ReplayFast.packedGroup 6 0x45947118f8d066638a440a850a804f009c45145a995f21a0c573402783fe0c04626865f0b6e194c13b868f0582047c095802710d215a42d4903f052a07943c345a986021a3c08f812b10d215a433a80c9051a3c940fb80350b5119d6180868f023e04ac4348569058209dc32f8653052a079433a80dd06a639f438e467586021a3c095811f0cbe194c06785690f0d009e0ff83010d1e04ac08f8c4d0b6e009c06080c9051a15a479281f7006a40fc2d4459398720f0c61d402783fe0c04626865f0d1e0b0413b829503ca07ac01385930ca626cc8a5402784ee0a540f581e503fe0c04347811f189a197c33a81530582044476483170b6e009c17d83530b2e0c5c32f867509822e7c78c87fb112e09344684b9f8ca626ce06787868ff71a0c5cf402784ee0a540f581e5004e39f412383010cbe19d426086531ebe316c1488d990ad2024c3da8c4304461fec4d947b5a2ba2f7c3e58b3904f60f0c02382d90f6a31c262dc653019e389c2b4837119651a3e163868f02c531360ff8301182b228c571cae3205e3052571c5c103d207c40f68277052a03044438033018a2b8a59fc5c103e207a40f685870602228c13b8295018203140648887167e00cc571c67115c605340b182c1194101de03b8c498446310e1e883cb1b752f861e88cca97bf2f7c1e18be082132f640728108987b313463b85cb18e52cfe1df810c82132ffc6078c3b0212310259ccc4318792c3e6248249185521d607381b08f97312463485cb18c501de18887250d4603a403b47c786221c9435187cb0d7a1f1a42dc05b00ba0b2a41ec32902ba0b2a40ec04119851fbe5e88bd91eba2f4a3e3c3cb19711cf62fd8da908151cce41e87ee8daf2b1c5878aec899f1ccc3b3424d870a216c84341ff83fe0c5c3e388db062e093439e8b4c849b0c7c6a08317099e1b5c349855f169a255c5af8c95022204ac37b824c899f35dc39e84ce8f8f07fc18b88db03fe130418b85c5099e157c4ab84c1062e350418f8c95022204ac3498b4d0dee09345af46f7a2f60c7c85985f703da05847678e2919ee098a126c45308e21db4385824d1c52074458e883b14410936238876d0e162c745108ffd012e0932267cd77099e2e745bb44cf88a62d7a0b0c31f216617dc0f68161051a19841ce83670ade3b3c71487c6862f0c7c62384ef193a0c5a0ffc1ff1ab5132621e8b1883ff0c7c0ff83290876125c70a84c91ace37bc62d8ae707a60f346ef87f71bcd13260ff86830652385421d8af9063e132462b85870b81132626784c9164907fe18f8653098221d48878dab053e198c0e8815305f607fc83a85970b6e192c2288caf0d062be44d982270dee1e3c3b488e7103a2ce243ac875128e21d44aa8443125121d643a8b3e995f2b9c5cfcb5316c62e7c59a487591460c7c2db865f0ca632bc7308ff9054238a4139811f025615a43258ec910ea3b4c8a8846509f21eac79e840b0bf532d63418af8995f324c8a58815063e302c32f8caf023e04ac74a80cb0ad232cc71183b906de142a659c6530b66459473d8649058932be649914b102a0c7c605865f0ca60b1c324864722ca388c2854b3f863e2cfc7308ff9054238a40958ca18ca619c42e081e90b021e1a59fc4970b820c7c40f8b3f216617dc0f68161051a04ac10a857f073a3b3c1b387c6907b34cc41e4c9381b63b2a40ac1a7102a01fa59fcc95114527061e88d70936726a44e08b9f136529b66498a528daf103436b49a794da269c1038b3e9927324c4758c9f8982224c7338329193b385464cc31f182a3502649cc9311d5325685382cb18163b244134c93863e324421d83290b82161c70a8c5715e932462778d46991f0e147bc8cd495c70c7c8878dab053e07a40a98ac320ba0bea570c68315c12b463418b68903f0d6c74a8277103d1eee57187bb15a11046446886b17cd048e2088393024532268218569112905860b08ceb03da42cc162812b191132362788db498ab18bc23a42c981220234131416183da17e416481610c8e3ac20b0c1ed19d60b240b0864718f12fe67d08bf8875f138422c83ae988b17dc84e4aa3952213345514ad398aa316c2e58c44923f2b4c48f4c8b899a2e7a644c38f10d9321e2fa88ba990b116c81887f888d711ac8014c8383ba2dca640c2b50c5a19ba36bc4971bdd0e8e2af86d6837b06f41d141b3851e06ca497c0eb125d0b4607382d08c471444311427d866209f2347c2e90d1d24c6184820e874700841d1426d84da3d1a497c4191ed9132e49884d1099624ba594c6650c8e2ca443643778c8e190c32483771a2e16ca532c38514c931fe1c28383153931f63368d77098e2d723ddc66d0f75126e24d8adf098e2b52594c3b50b65126e26684d31651028e051849a98f714647d780ff032d31b613b8e8e98cb096c8164c1582d630548f54c598e3621da60ac16d01fa05aa518ca3109a23aba478c2a111e2429a609ccb3193e32bc69d41238c8a048c4464c0b8666067c5fcd013058d12fe0d1835b034e12fa5fbca8109a229ca5fac0c50192217a1a7c34f066d2fbe317857897db04545d149d393a63fea5f4c4eb08512f8e0b78095032d2f3e3368df6977b0a6434c4b9385361a62593c50d0d0d2c8e3408a8095d70a6c1c54ad98d0226f2569c4cd09a62c82564c34f10bd2b0e0af835a953f19b46bb412f853e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5841a58c0a8017002c013828f00b206d4160811105163f1c0d9862503a2006c18f8e3705b2054c1ad816105e207ec711882f0862078c2a88add15ea30f413382231bda376c6f484211ae907ee01382d902a60c7c0b0835b05e2002c08f801b051e0b040d986250ca621a418586450b6607ec2e1430b80b23894325853f0ac607da0f1c98d12b6261c4c2897b131e2a3c679400b804e0a3c02c81b5023e06cc31286270036078c844800b05b205468f5815085b3006c0138627059f422418f816b04fb1434278400b9d92388c20582c1004e0a3c1458fc7063e187c32982b3059a28d48158bf90016054c1ad82f1052214342188add18ae099c1268c3d04f6101457f4267987e36fc6b78dc908423732005c2cd1c461e6c17d8667077e05ac20a84f10a6a002c133824d138209f41e888af1a5e12846ab427d87a2334a133c0670132099c0848bfb181a03943d9426797aa2f4c5e880eb0f6509361118ead06161c9435186bd07a23332005c00b18322f645ff8c0f01c61dfa005cbe100160f446b5400b81c200ec43a86e30dce1b1c3b2824d1e66061c6918d2b001634a2126cd551aa6386a0f1c027051e01640da86270036043439084f0836b161c259410981c63a5a04cc26704de313a00dc31f004e194c159866d062e16e42dd801b221e0b1471482cb0652192432182a50546306c09584c11586054c8848037051e09f419982930c4a02ac0da809915ea078c0f28733134e1f6c5ef82cf0f8e0e1410f8b0f12c102660da81110cda02644f68991102a04240f1c6230735042608481e31182231c1108d8d1ac235346d08cc107f612820f1c223043e2ff416984f88213042418881c39afe33241248da4836b324c1df4099a2ba02641b381b5038633ec46180eb15a63bf41e5869d1bce378416c8fbe83871c740f18c070dd60934169821f12dd06d659c871d1a1d02660f287330e3a078c3e3824d043e06d44d2899f013242ea00dc0270b760c7c14781bb0386006c2e541c3804e0a3c0e18c9f0b7616e402c81f7096600d41de8af50b760a3c02c81f7006a00b40dd85b920ea189c18f810d03ca1ccc33881eb134e165c329908909ee14fa2cbc28f00b207dc01a802d022206ec76481d10ca6102c29f845108e21db43c98b17070209ec2bd8223137d070e0e184c10bfd070e18f8597004e16ec37b831f038619c40f581bb0b971ba41ad44f993b229843de8a5883870c7c01386710b7616e437b81eb1cf60744336865300b20b04561815303ee12cc3ff80350386189c3128ec90b9619f471b84f90c95172e1de86530566324c11f83f10c9611442e586d7159a2a443de89e48b97079439985cb0f961ed439e87bd18fd172e03b803b0082172a39ecc0704f60b4c53346f7851e009a30cc31f0ce9009e18f80270dee38540134593959e2d6c5a284c515e507966218592804f009c0f285ff863e165e8178160880b337458b4027804e23aa0f2c1e5063e38a4887881f03ca08cc1518647063e38a432984050b8e009c64844b397420e820f2c31f03ca216c2c3839b074200d42ff81f683cb009c76b802703ca2bcc57884ef15c1079601381e50b2e2df42788ec9096610fc58a459783ca0acc0138a6d0b6e2cfa0f2c1e50b8e170432f81bb0ca6165c7308ff9054238dc02c8ac320be07dc2b491511c4a1cf427c867c8b2f0c7c2e385c10cbe0dde40f81eb863e36ac14f912502a60bea0f2c1ed0b82171c0f2865f03d60c7c3298e611ff20a8408f88f10ad2119432541e583da171c2e085971cf607ac0f283770c324094152831f11461ba68f581688c33194c160811f0dd10dde32f87fb204a191c15285b3050e18641bb8e268ff70c7c08f8ac304ee0d5c3fd8cb3019615a22cbc4ef0cbe07ac0f28027063e36ac14f815305f6165c5bf829f004e197c3298683117e1e1a202c0a10bee101433e481d8cfe287a38fce3b141110168718057080a45ea349c59f052119d670a86f6804f009c18f86750ded07fe1858ead0e3e30047438c1082130424612409985a60c2c756871f189e312c7508098804f0c7c33a82c5059604ac7148f8d004e44ec0ff86470d2507fe18f8f8d0cda07fa33ac675103a20f62868552903b030c01346758cea009c33687ef89e21614390c50d2111172e6668cdb0b96337a33ad13b004d07fe2788160804f07fc18080270cea1bde70982ca804f07fc18086751f1a009c1808160804f07fc1808675059604ac01385c50b8e38a47c6855f09e21a4e34986f7103d1ba62cf83711c4e0a4233ac0270b8e16143298de31ab505860b581a311ed009e0ff830102c2009a2c6c89906ce07a41d041619c2a20f2013c0270cea170424b81ff06020b147c68e290c8e0b2c0958161103d07266168c3317ae3094615858d03910c4611282231aba32f46c08d49030e2e9a0f1c71d059e0d9c59c86eb036a087c18887210e3e1ba436181e3008a1fba375cc2f1866172c61342cf97be164c16787c7036a087c0f186eb06211f1e61683c318551c763ed83670e3a1f1c188803b007e1c7c64b8cbf197a3a8488247db98921f1c01d803f103919d60ff8301004e0b2c1948e291f1a2b0c3fd8674821304246078c3517b21f6c60c47fb9926452a33ac1ff0602009c165832915860c5c33a471d844a088c6c38d7d0b96360a33ac301058a190c32986470c92) (ReplayFast.packedGroup 6 0x196484c8876845344b4114849d06120c14165449d801612741838a22845344b43408a11225a3ba425f84b9094244b425986811646075443b87170df216d41ea8229040e2d9a25fd12d233a12cc2da84a1225a12e434084bf0cde1ee47368877164512fe32a865914f912e6896800b0ae512ce89680c2894344b456c449d8d02259a21dc43b060e111e1848a28887725b4182897887d70fac4aa8a8b0f7204546f84437822a2462202c7550d090fae33783e795160c1452a43b395ce10fc586409d81ca02721d8c67f0f7507ee30881fa82b305642234377a2fa0854063824486e716242f785c48467179c11943718cfe2d2c2a58788869b2d0c59e834d13590d3e33f8abe869b33a450241cf911a073c3c3433789c23faa194c567107d0c861c78c86862f049c7f990ab0617015463242ef8d02283a165c68112e506ee4a28933098624f2059c1bb0165036606c81808583433457d42a393a20fc478680d920261412101c2030a8108f611e8b708543110c21f892a850b329c6788000843700dc10d80fd097109fe01b83ef050907ee0fd80910ada237401b4273886a09fa133c69507a222d20f0c1e101b909367ef88f6847b2adc1168a12841b27340cd420384062cec1c083851621080e1c18385160107de585826683e316742ef41ed9112226c46284c3116107ae11e8002837f083458e409987da3e9a005c31f0cea002a007c3710975002e04c831f001e0a3c00581ed1f89003e04c831f037e194c0f582cb0b0a003c85541eb824e02620dfc0991eae06fc16082a303ee01540f5400b8016224c2e341eba15602620dfd0970133026400581b389ca20f204cc00b1126026209ccf250271068e56c89ca8133356c04c85f1194905a608f88268133002c4498098823f214c1118c128133356c0058893063e002c14780990cd2443c88b82ef0b6a07aa04cc31f06b6026406c800b03e20a2c18f8e9504e6429c0b483b70766047c42585c282d3002c04c852f013205a40cfc625086d05a618f800b03e2026406c8e95214e0a2c1398059054245a4217811f02d2067c3ec84fb11de170a0cfc293051e06fc71a41698cca15a42d9409983e20a4c145831f01ba068c04c81690595026618f835b01320a2c149828f03e20374005865310e6069c0cf918508be0db41858e3122790266145829303e20374008831f00160d6c0d3819f230a0c7c005828f051607c414980dd08be12fc32182c500b219945c3863f034602c424482b310e6069c0cf90590b62047c2c6831720a206cc00d81e50e6604ac11182d30d2a080c04c8bdf01c6106c60f41b393220794399812b05a609340d94317a0b2179c31285de8617374469f900685e32074510426d81d609b2110c22110a50b662ca849c854b21e442983c7194e0004152818719dd0b3e67187f1006d0b1e80390a511790a9667f83c71a0109f601983a0804f009c21e84431331009e4dc843f1329002e005831f004e3854165400b824e002a139d10f1c520d5a133caf7158a110457240278016049c013400b8022002a119c609105508860ad8221182507fe2f38609107d06d60da8c368257300c1e8812a83e33fe460d41e984ee0a52095c3c3180901de62487c68017186418f800b00ee07c41198ff31c520a94151812b0bce0a3c31290bd03f506fe18f85e7051e18940fd8091037e1ffc43281e9110d07c618f85e7004e0a3c1ad8059023e18940fd8091037e41643ff8887159207a61f588bc81671ffc0fd407780ee443c64c800b0166171c03b82330c920c7c71482a31fe604ac15280b511062c9c27841e3952e272a059c0771fe604ac11982a3054a192418f8e2900160ca45618c0b0166170405a8883117a3cd428540b380ee3fcc1948ac304ee0c7c11982a30c8e38a400580b31c46166c2ee85e50bda08f2059c0771fe60ca4561827704660a8c8878d43063e38a460583170c8604ac15286470c92002c2d9860f00fe0d5c40f80cb006e02cc28541b5879636c2084c21f188102ce2f685d707ce45f2001c0030bbd01de18f81e300ee07a40f88581016617140da810902c106d615086530cce1ebc412410980ee1fbc059c0770b6e305203bc1e30542002c2e486530566171c2e0866d0642162c2b3865f214e45ac325805904e60cdc1a7833d205644d427e834d1cfa1f9c0da915108ca02cc2f28dff052a457406f80771322042413d8ac68213042411181ff1bba14ec6f241ff8b5607fc7d68de1084235ca0ffcd711bb2334c6e783f70ea504260848dc11b8e28dc6e541098b5604247d68d6d0842370a084cdbb1a4e2e446de40778f361ccc0f2807704f62f7c34a820303fe042412e420398ce0f0c6374109a2ba16ac0ff8267040614f4084426794ca299a0ffcc0318c22e44631407783ca01dc126803b00820b4c64d41fb8bbe1784049856c83c70c7c005905903c607ec2e385c51eb207a41d8816083f70c7c451843b15c5078e82c831f0016078c2e385c51eb207a40f683b1103d078e82c831f0016194c4518671004e2b8c16085670b6e192c1bb81b58ace17b467287ab06e6178a0a8c05b0741009e18f868f06b5002e18f86750015006e7748afa80170c7c005910f05960b14152815102d6009c3139089003609f20d9c2d303fd002e18f800b1cd20b1c15285ca8017009c313801b00160b3c0a9831f06b6)) (q (ReplayFast.packedGroup 6 0x443c1d8896d0e8628fc4eb866d095612743cb870f049e317c115902b145a08b452984b99a7e170a24ec2bf14710ff61fe85a1093a2c0c25c87970e363b5477c8aa0897321ec2bd449d87fa168424e8bcf0d020e1c12c8ef91565127624e83fd0b42177c17287b909721e5c38d82b50c5a238433745df940a0e1c12c8ef913c512761fe849d160624b42a084d3158d12762d0849d0a961c5c3c984b98af612e41c389ac8a973b5415e8ef90da912e63078cb0893b28144878387022a223a1fec96d148a275c51f83870d0232c452587950eae1dbc0408a4707fa23841c3862b0a950ff65228a3f0d02292c1c389d709560ff41eb8f9887630264141910f142a293c4e281d5076219b418c8baf0bc62ba21d8c0990506443c1d88997142a443c52789c503aa127418c8cc0893b352c8b188028763252c5278b3d0bbe15021aac651202d0a0e005828315b202641aa82830762254c8ce86810cda292c5868a8110ee356c67e871716d21c2c69f85e704563e4c40b8097128d0ec6005828315b20a0c04c8953233a2f3c1d88b0d14d2127451f43b1870e1a046588a4b150231643cb428380160a0c04c912d135a25944e2899d12f225b41c383b105971f544274283a25a002c04c828305961d0c25c80990cda0e6c308860f1766178e56d86270b8d12e64ee89f9140a19642a584d313d90b2e5278a85142a23841654283801602642f184b90e860a0c3dc86110c1e17fc26084e50ce619ba308ca69147e2c0c56384d30595183e1c387f28bff02641cd84b90e8636746b186f30162330c255818b17d50a0e3c782e5050615ea25cc90f13ba27e44eb8a05022a0e1c498862f0971178e5278a85142a2cf416585df89a62bb2141c283145e28ea141c2bf050516ae3368681164617445b385a1119d12ae48a8097147d1046682916319810ec64b289c51f5225b21bbc4d31aed0d5633680990b850d2e55184c7152505260a581488693014c1bb4287a2fe02d452f828684231164270878283f7191435b41778cfe31f2050c5d70b61026604c84c102ee19b40508f13163e08442fb828d11763e743c681fa8423026426080a11e262c7c0bb821107610a1e1cc83910821028614380c30b960282143d12d0143002c04c84c102ee19b41438add028e0e8c33f87bb0bde0a4c0504287813205dc24d8229863214ba108c319025216944e6816c814316247ce8348813319b404c8f1301420bbc6ad40a18cda02647898d5b02ee028477c83190955028633685ab013305dc108855f04520a340508fb7013217dc13180910abe02843338c75072221ac1aa4099845217dc108855f01420a347db8263050e05dc2da809900163b3c1228ee5060216c2114c2110b6a19b46ad82110132193c0bb855f069608a425545b18cda16c2255c5b502ee002c29784aa8baf19b462f8309152d14be0a3852f09ca384c0b54211842244b43368d5b0422172e2f78854842319b41088373851e1712108c5cb0cda356c1b985cb0452175c05881770c9e19b42f790d70516162410b86470c7e43bc7f682111f4a13c41a38731029e043477445d78b9619b46ad82290b96002c36581770cda0a4c7ce84d08b97141422345b18cfe317c6bb854112a90dce04c81770cda40ac3848ecf0aca0dca255c66d0cfe317c40e88db152e2d7455f829b1cdd115e52283091359090e15484568397199c0fe87cf0486090470288d30396036c38a82ff095622821a5c667054e0d2c81588250f9e423424182fe8b573c4c2e2459da25a356a2cbc50f0dfd082634082088b2b0c244eb420d82ba08322c6c34b20d514be27287c089ef1a0477484cd16a512fe2da84be813302d404c839122fe05dc1cc886b08b63aec287866d11de1712250c2090ba107ee26081fb15b90d262608add0d960c648ac41fb8632445a04cc349016a45fc2f481770cda3b3c71c822909423e7c14785c509ee0a3404c84f102da05ac092814303f513de0bb866d001602d47cf822906921b2c268c16d09e2051c0b144a18942130e78984bf8692030a250c5e90c9e19f405a800b0d9608a476783490ac217a40bb866d1dca3e7c85e85e321f213cc27b80251f8605b2223c66d0b890f9e180835a869317a427c4229863205de005817706920f9a0bbc177069234d20bbc349152e19b4114834902ee1c346ad42ef8bee42e20bbc2ef188a08a204cc1770a26026444542ef8692111c25082ef07620b2a177c4a1069219fc17744a18692111c25082cb098219fc5a584c7098512861a4881c893b13441654447893a0d267898229869225e41a482290016111a1a4c229060e002c182896c845308a41a48a73097e0a3c1a482290a5e12fc2da90d7043212822b6c985099a267a250c0b1135a2c0c49a8a0509422d0a29dc00b14890d2629d84d30692298a29dc53b069224642a0c1151ede3464337453b801628a41a4c3490a5f002c2b984bf0a0b17bc27cc64f1bc50d261a486591eee19bc3dc8e6d22320d1a1a4c4bf045213e42608349093513e632c866f0f7239b488c890705960a3c48744bf8cfe2a2c1148a9f001619fc52a867f12aa196488c871b0f7e12fc33744c38a1a3ffc5ae44bf89a641521f3c67f07cd12e608a87a32231128610381d5012e32f224ec00b18d50fae33f866d1aee236c62f84d307d508a6114828f096511ce23987168597) (ReplayFast.packedGroup 6 0x272c6bb81dd11b614bc6478b5e817f07341a68209060202fc77c851906b61f141a0832d084b153c19ac52b10bd02fe2978ef9066a1a5433382331a8a3be489680bf0b261a5a05fc8e70f2e02fc2ca842509922aa2212c557084a178c2d04595927a16544994697957625445ad8b9316891a562b885c2866b351477c8ac1139628844ab912d1aee045419a87170f2632c41c288da817f1cac38d870f124e27ac57980bf153107361a685d10d2a0d3410483010f8a0a3c77c828b0526217c6a28a2115821ef476e85e703720fb40e64695869a356a342c11513551686501811512190d36623800b069a0a3c170831d0b4226f46b28ae714962d4c33ac1dd191d168633a8d650d06295457c81dd0b4118be31789c88c0b11642bb86fc869b198c3268b8f069a3be434286050d1f189c85b4605912618143478ae7191e2d4a347caa5166227f456587bd165e208c21f8afc8c0b224c6b28cb50b43323c3418b5c869b1a1477c8e670016198c5c7889309821a3c1a68695124a2b5c5198a9517262b2a1a6c5b91cce3be43318b8f11261304005834d15aa28e42d08ade869b0d341c28c8f127e2ac45758a46869b15c45558935148a0d345028605087a2d1c58185e7052614441f482c28d1f1a3c573869596a6323c59a468f801630246b286830b422d72342c00b0e8d19d634189c88b5f198c3268031042e16ba332c06d186119166ae8223182d12ae1cd8615050a12ac609462f8d0626f2196c51918be288456081df053618bc19a81111f5e065404a816f04a21ca4196462f8e2e1c44385872704a22f8c76c462d8556437a2f9c3851475178e0ef85e28b2b114c2628b9c8993323c55741f79b360f2c3e341c783ee2dac2648af680e33f740e380712236262c0d0802885830b045bd420980160c042f98209225a14bc2ca45a1991e2a6c5c989288b2b16545228a4712da28e43a18c8e8b2b0c242d08991135a323c4da456d8b2a2592109c2a9042639c2263c56d098e134c4c342338b7a388c119462b84b6169230cc6c91c2201442094611828e445c7bf81668c1f1b2420945f38cda15c440041438286058a022c0450bbb038c7b0427384e6177218bc125006d049e1d881e1062e15c41d881e1024e0c7c7e280a520523e5a0f0c43b03c10dc674a835a83c307841d8870d06e116ae1dc84311d890dc60f083710fda030a29fc5df0a7d07862d5866d03c20ff22d5c1e10c1d029609280a48a9714f43e641e187620dc40f08ec50a3e02a40cb85f909fe387a0f0c3b111c207842a581e118d5152e2d587b905ca20720f0c3b106e210a4260828f0a9616ac3dc878f1cda0b940f0861b0b42239c76a89e08b5719bc32c862d13b9152e1d88371085213045f9866f0f721e3c68e90810a3e078430d8a5311d2400c7e583790342152c2f941e18be23824723859921022fd40f043718b5619b46ad837109822c7c1d843718b5619b41b88d5a8bbf00d469b43718ae20fac2d586110cfe177c6cb820b06e1184663585ab851e11ae2b883eb83ea01821d8c00b0876002c1f583b108d61a045918cfd137911ae2b983b187622fa42d583eb0cda18446fb861908d60d1a308c5730b5716ac30883eb14e633f44d645ab8c220fac31585ab123118ae315846b853219642ab91190a821c5c388879308d61a5a2d5ccfd120d0fae1d885ab0bf21d242d5828f07d5186648c8bf70a8229ca2d5c5ab0c32030a2d5c6191da20ec42d585670c12071a30cc3b117d21862316c1df11bd0fae33f8d9707d5186630c860f8c1e15ca30cc6110c32243c502843713d918661d8851705ca1ee430c862b0cb23974337462b94e610dc531461985ca1ee448c86590de619ba308c3b10a2e2fcc72e8a450cde1ee46c58a388c1f2c8c8ce865905ca1ee46fe866e8bff1cd4787454b885a217a1d8c5710016152c1d887888bc71814473454b8ad602021d8c43b0102152c1d881d10d022c8c5b987170f2637142bd43b181020ec40fa820b0ad6177e33f866d152e2a2c67e88ea8ad70a3c0fa43b18102074433681f5051e0ec22a5c0810cda0a0c0fa4475860a0c2447d43498692438a15fc38708e9020603080810a96443c104c2090ae50206030854b221e175c0308099225a020418489c50132152c0308301225a0204184828f0a5e3be412e89071302168424d8aeb135902062a5910f0132293c2a5910f00c20c04297828f12da291c4eb8a3f148a28e40408d1b057d15364ba8969060e28922a5c061001610ea28ac80f061220ca255c21f04b912762878c84890f0c0c64142438ad6090a240c51903291176048887303f910de269854087fb0a3c6ad43b19aee0acc1c3857b0f2e1c6c5b9854b086e0af21cfc67f051e2dd21aac68115650186030828f06a9078684088f903c10d5604c913a841719441054283851e317a105c5ed202d018604c8283221e0ec41fe849d0b4201844fc82e50f721a043c48b0d04161e5c38d82b5057a18b4088839f0cdd082e4738b170bce0d52030c3b1093a0a0c88783fd0ca219b422e919d0d02356c105851d00c2403455988b316d1082e24e83b10506168422e919d0d022b644a3809709021e5c387871b102e3b541054481857e3ba222ec283221e0ec489683fc873f1454260848108ba121c1cf80510a991276141910f0cda1744141910f07620ff438680990506))) (q (q (ReplayFast.packedGroup 6 0x23c06780cd01960304049802f003a00b418090930122051c29780390a4234f47dd80d3051e07cc2d64091800601dc8bf808f104a023400e8091005a02fc14785bb03e603ec84087eb01322204422882d11c620243f28821012e08b40ea8cbe81f701dc001828f01f616ec04788251e2607b428a8845105a202445887e51136047c41040fb9a7a000a05fc003017e311c2eb88f4817f000c03b8093011a41f42fb82c90b0e102c07d40778006033c06680cb018200bc00e80bf10521ff40fc830911aa198c3db8893063a22e41d0885d1c220ee403b85b90d06234203bd09300ed000e0058002807318fc0fd40038006043c2fb84f90071043e01c8c47017e043a01cc03907fa000a01cc0030256193c01c85bb0e0a03ee7b28b0d15ce10fc5b6407d851e1702036c2850e620f1443c403980060a3c036807d0072056c0958003060216dc2fb80fb117638542db813b0de2134209dc1ef0abe193c43e40fb8d9616dc7cf84d080db01b401c407d80720c04001812b00da084c179806d0c46157c63c864f10d60b3a036c8930b8900e601c812b0b6e356a01cc15b00721bc40958563006600d400183010c9e3b94036837d146a0d6c0c0807d1c2a0d6c01180350f0a03ea03ec563004600d42fb917d0b1216341b3836904e6142a036c301000604ac2fb80390ac60e3c2c4814304b60f8420540398b8a0ef40ad8003060204ac3318ee5027e04ec01081ef00da1b2c01c406d8bee0df405a90e30d92009c03b8af900da0eca03bc1eb00ed01b62208ac6804f009c4c8403986023b9400f85f7004207bc1be8a35030200e433682cd00ae01442bf90e304c60a3443283ed04e601b4180807d02d2073c29e89250542250a036c06d00fb0c3c39286a3004e01f442988fc827721ac1ce813a827f01bc001413b827600dc09f890b20ba0be20a4c66910d6052401b415b863a356a0a1c35b06a6222a09dc5f70aca079c2c4412b865a0a3c001410f82b62dda037c5111071017e334862c8007000c180852f021e017c09d8099000604ac7898301225a0d142da8e77077a15b40e4845700de0f5c70a816d0286217c4778549033d01be0c98309148e28fc0378914832726d4483806f133904ee001810f044204ae2eb805e821f017c05f815a80df38f41c0840480bf07f432780030a6a0c0416681f100be060c28c8b1f06b61f1477284c106a23b142948f1309d639ac14a81cb01de42dc8558c7b032e21fc03785e90222049427f84fd111a07943338ebb0aee459417381f31f72272c0e781ad0dc61a84391830d021e28745a48af7157a089458c410f963a09ec21f822322de176c665405f80060c0429780030a1a017a07dcf5b02c5017e00181fd03e206f418085b5225a087c11e8e6b01ae3b9429a82cd0aa613040e5805f068a1bc40a980b507720a8c57d810f04ce04ac4e5829501be06c489786e301f61b1c391813b061a28846bb819312ad072e47291b302ae0bd202fc5b501623b940b18fa500be39dc1dc88db054a255a02fcee50abe199c327805f016a072c1ad824305d21e1a11ec5b506023b943658f9f02da13041bc89cb18be28846bb8ac112ae0754575421f800607f410bc5f50a2e273a0dec21f000607f411e828b225a06f451a850d084906f62f79121037a085a11ec1fd043e000c110c64f0871087e0f885c483fb000c180852f03fa199c05f830103e2293450989c303aa3b9455b85c704662dc411e835b06820caa0fec5c303e3311c00140bd89ba02f20f2c40d14ae2d7c5bd8b4d15822e04160865b08a60a6c2ac858e8327075434c411f83aa2e4a001c11f00061a040c941c993220c2451c419393120c245194003823e000c57d411f823e064c00184a083271a0408f415b938a0c24527411f80062dbc001815b023e17bc327881120e1056e0018d5a823f000c05f8ae88213187c6ad4003800616e42db832c8027159c44281f08007042400185bb03e9000e08481f50b0e16142c080d71cee0c0473386631dca2e3c449864d07ce39e41a890570006056c735829501de08fc1f890b71cee0ef47de8181115618bc08f8013189209ec496415b809e055c456401395f2004c51c41098c9a064c34783010cc6064c2dd8e67017e224c5c78ee505da0e6c1ad83530c4a217c058810902ba055c81e82fb0666056a084c0bf138a198c180894b03fa242c0c082210de20c441de81c9043e079408442ed8602064c326835b052614447d141fda0ba0bb4010803110b1064e1808e670982198c3268193171e3b943d085c103fa0d4414a80ef10fe42ac088862f181235940098b1b143e2afc57c82258702075434d421f843e088c0e441fd8c9a17a485b41cf8c8a087c1128c1883270c04331864d0b82224c5c780d71dca39ac299835b06a246cc0c981cf03f6058c2d786f10eee19ec2fa83f10a0d073e1808663171e399c77280d71cd60d6c32685c106a246cc14a80ef032618bc0fe82e902a604fc1768fa5039e088402f839712aa0a8449441938ac2064a0f5c21f03c9064e2f480b503263b3c0f54109919a27a2036c66500da04221a6c94b069a293a0adc4ab02b6252a009cad10d0628445598b6703aa004a1a6c11516790cb605f820996c61a0c5ba40bf80160d3405f820911e902fe104834d017e295a0e6ce030af502fe0e6834d04120c0405f828f225a) (ReplayFast.packedGroup 6 0x3b66db8ced0cda36d46b480711b5e14e40e58db11c4636cc0768421186d03b60388daf029e349424683cf15bd01c6003805b01e636c407680711b6a042c6db848b020d042e038810b01da36d456e80f31b620f2456f82a3106e0932038c14d07e6042c0768d6902a634940ae8c3701ce13c40798db1036a106416884931b6e04c40a8836906d60d9c6d98fbb00e2185c0d087350a661d6c21a844b1b72366444841319b62106407384f10b762be42c385b71afe453434e869f0d421cfc39a86ab026236cc80284ff199218746a8413186c604fc89c83db0c061724098414d82ba30dc08580ed1ad2039c0a98d2509e213040798db100b60de45dd90e507360d741b38db3083e06d41688495092216ec40d81e70ce235fc7c7914d052e1a7431a873f0e6a1e7c2ac83de81db03cc6d8848901da057461b815304e635a2076c48901e636c46da814d186e03b41f98d6908320f34497875f1d821a8411f83aa81db03cc6d883cd0216001c87283671b6603b487f8cc90e8a3edc3728d6903061f220a6c05b000e3842098c4971b71041e56f83cd020d03ce02d810b177638341b2839d07e604c46a8814d02e600c4079810101fa34940ba855f19c63dcc32f8add191905d61b29007077a0eec77882c71b66122406d841522861b14368874d02ea0f7419382451a1d040e07e8d25020604041b28bbb0afe1eb47158f73082a10c41de8db7091212948a18db50d9a14dc6114173801646320b5cbbb0cf904c6085805b1c1a0d941ce85f5177603fc0b58e07026105ae047836510da212c162414d8216016c7068365073a17d45dd8e068217042c0a6816b02db001c7bf414d821605346d88173029e16fc61b816d1c4505ce7ca8dea82db042c6da83d5029a36c42348489095e36dc29b84d70ef635a43718874829b042c6da83c91ad2150c573410b829a0fcc270810a829b11ec6d7812908d213840ae8c37008245bc34f87390fc60e246d88361043d04a61e8815d186d042e23d8daf08d204a46d8815d1c4630dc6d983d1008245bc1fa8361021504a623d8daf08d2001c1e1835f0252057410a8c37199201048b783fb0217430434f41079c2230da076c3cd22ea176a06fc1f90a7d031e0728d39013500ee1fd82ea800f09040638d69007636bc0038c3700823a44116803b1b5e001c61b916f0d3a1cd46b482230fbe36ca003c107007635a400380c501da332406f818703163544684810b1f420134098815d1bd5041e0788183007636bc6b480c701f330dc0208e9081bf00ec6d78d6901be03b4664868b175500ee11e8073007603e40b540fb9f0e354207ccd6900e603e201dc0731ad200ec0b680f98b9e36c4077828c8077001c01d80c5020e053414f82a9054e35a40a9909f1b6a03e40c189d3231903e63e486e303ca08b201dcd69047a03bc66480c701be00ec07d80f91b6903ee24f827b1b6103e62a1908a800f001c11640c9882e36ca003cd69000e30dc01d82671b6a0904063854322ee1a7c35186a70d561b943b285311aa203241fb82848193031c06f809b0892105c0f5400784ce36d412080c701be03b46648d690a86001c6d783fb0192088c6d984170bfe1f7a064c0ed1992001c6d782671b6a35a45d586af0dca1f22003c0071b6209040648bbb06ca03ec1dc400781da33246b482671b6a090406f800707ee36cc27f8d51030e09fc2e681731a1203e4150427f8a861b3c74e4007883235a40768cc904ce36d412080c7125e1d7c3ae8ec10e9a1aac16a8d0904fe001c1d582a3891e0a860a78d2484ff03b4664827f1ad1099e078824104ce36c40778d69051b332461b8419018e037c0f286e30ebe151c224853107ee3544142c4ff1b6509fe06f809b0c2e07aa13ec41907f6201213dc489094609ce1688d2484cf09040648bbb093e1a4c81a42419b6e090412dc53d1ad109066db80ef199208f420d81e50f0214920f2c0c703c908fe0039176844308846b4422d81de332210fce231b65031e0638db507aa08f20f5c2231b65031e11680c9018e166c078821e818f08b406f80c901822eec6dc841d048236dc11f8daf1dda0d947dc86bb05b2167c24484a71a4a01940788c3701de33246b480850a7a096c684847b00b63dcc59480c7231a36b40c1827103d5096e0c58f812109031e06280c70182219c4358356848308b42e78daf047f0f4411ec0f1186d08b607881b4844b055c6924223830e13fc6a8422185aa342210fcc37036a0f447768dae8427106407484490ebe3b0435082fc83fb339c76a41e1800607842a641fb8a3e19820bfc17f04fd07c643b81d508e507be2bc81ed8ede31520f5c0e7035d079e2c3839a83cb1a842ed41cf922e045453841cb89160f142ea87450efa13620e4c0891ef906f62d089d48377258c0dd914f1a8a27520ddc9c3229e284a0d6c66d064202620cfc31b1dc9065e3dc81d12129064e318881883030754796416994723b5454d415b899606ea0a1c867067d04fe034808b083e3b0a09dc9ff1346290a08fc7ed024e22dc08f80030c560182095c05d00ae438a08fc127000611aa087c239048103ee25487ac81a7388c3fb8408819f0ac41dc40cd8aaa164205fc59b20b5024620b83f50f5101de00f827c80732f9404c402f886a1ae2016d14512ad000e005800300ee00b42db851511e900b603b864f0006)) (q (ReplayFast.packedGroup 6 0x3f400d80db02cd040e07e8db50c3e36c46b480e50a861904098876081fb187c072801b1a12010c07e8103091204cc6d881291b5e03b40ab8db31a4a0fdc8428fb3013504a620c81288267039400d8d090086129c69280f901ea1b1435586bf1756026c08c8daf07e611a40288f428207187c072801b1a12010c0818db11c4636cc1fb841701361aa435887350eca113409b85cf026504de7118db30fbe36ba099c25b1b6d040e30f801b1a12010c20c81031b5e04a61fd83c3018d040e07e80ff800e3e7207ec61f003634240218c3701fa176c085869d0d4e0fdc36787651b6603fc6db84ff1aa217346b440ff8f4e35a207ecc37174e36bc30f80e5036a03841b28db30b4e413c1fb86ad0d621b1c3b2844d0a6a03e43fb85b906ca12c427840f98036342424484a7210a3492079c0f3000e006c07c40f389c24012076c3670912006c68480ed01c2129c69290850d8a38bc35586a30bb630dc0288d6909c21a2416a40ed81da30dc27080f281db03b46d8848901fa34942518db71ad2006c684818b0a7a05b207ec2d11ad103e61ff8fb704024012079d005199203b41b38db10832122400d8d0900a20e741f980f31b6a35a416a8ee1125d03ce00d8d0902ae35a469282d501e61aa2076c367091236c400d8d09079206d46da80510a4e13841ce8cc91ad2055c1f982d51a4a1ab4363908481c3001c07080f9020103860038db701c23e7407640e186ce388c07084fb0912006c684841b01fa349412d845481fb006c253814d1fd201441ce40e19c46122400383f307fe33240708d251f3a0532070c01b1a12421436286ab01c103b661b80f91c46122400d8d09007a354407e83f307fe053466480e51a4a0624076809a81fb401c1b38e2320221fe41ce839b00ba16dc04c85b5038d03e68b383d51b69036e2578e22812317547a78f38811f122c24982251b6901c600380711f3a01c41b28e231b66023c1dc8431186e03a429a80db1c361d7435580f90122332207cc01b0441038616a8d6881b701c436983651c4636cc04787f7077210c406d80070c3e0244070839b013216dc58e40e18a2e15d42fc829481230d9402b8d1d0739023e1f983f7073a015c66440718a5a20f46d785351ad201c461b8053043d01c671182251b5e36cc1fa8417011603ac29a801b1a12001c0328205199202343778183035606bc37086e704ca1d343b280dd0c16113421986011b71014e8b78f010121006e003801b0252014c07c8daf01fe36c40478d2501fa01c4811814f186e038409f8cc90836105c04686db232236dc6d984af06da0c54126408f811e35446b480f91b5e014c094801b0a6a001c03880eb0206332402381871ec1040e2148214811f023c02985510035023e047806501fe36c407c8daf000e10c40d084ff01ba36cc132808b1ad2105c0758fd6808301048bb40ff81fe03e40298dea81ff04a400d8007020603fc66486db0266349407e8841232104ce0298db501f236bc1e2848f15be014c09983a7003614a425b4103800e04a410a8cc901ff014c6da80f91b5e0f14094801b0a6a106403880e5027e112461b875f029e3b048808d2481f3014c00d810301fe36c409b80f91b6613cc2a8413781fe36c402983c91b6903fe00d81030a2e11f41b290e481f304a400381030ade332400d80531b6a14d420f836301f230dc0a78d25091e35a41d580e31d4503e620f8129000e040c2b78cc90bb61a9c3b2801b0a6a03a407f80f9089103860298db507aa176c35387650d461b94070801b0a6a112420d84171b6e36cc27f81371aa1040e0298553003504067ce8c3681ff04a4003821500a636d400d853501d20f5406440538252006c5dd815300a603fc6d7805b08f60d940b98e0d21ca040428b85f50aea460c2af8ce281ff054c0ae8c37027e106c20b8db722ce36ca029c01b000e04a410a85170db6054c02984dd08f6113a029c01b000e04a410a85170db6054c0ae8c3700a636bc795813f0836459c6db40538252014c0a9836502e60e8407f81031aa1054e00d815d186e14d46d881b5083203a409f8daf08f6054c1f982130892162c3af86a10bb645346648d7f080e145c2c38f3d0b85054e09f8daf01d204a400d8535000e3edc8728cc906ce176c6d986a707ee2fc209fc129003614d4038916f1e021ea2094c01b0a6a060c6b481291b5e03ac0d586e30d4245bc09f8c368253006c28c8129186e05742a94129825233246b4801b0a6a060c07581ab0dc61a840038bbb02a645346bf826115b503261f983ff019211220a9c07302a6006a094c01b030614d40948daf027e30dc6b4815302db038476685da82a714642a98ec50b9e06d20a6cc3707aa06d42538db4827f006c0ae8b1e825304a40718d68826f14c46b441318dca06aa094c01b008e060c29a83fb01361abc37281ab1ad1042e2ed80e11dd5041e13280dc81f30fdc66440f38e7e1b0c1d58015026d03b67d9914280e3001c1f983fb042a332200dcd6901da03cc00d84e7000e057461b80711b5e04a48b7869d01f21b6c10a884d1b66100441c40f99b5e45bc353876501ce33241fd827d1b62388c2058ac681e703b40388daf0252060c0ae80f88037006c0768071025236ba076c0711b5e36d40b68c3707a6006c0388daf000e03b46768f7f186e45bc34e87350fbe36cc2168fdf0a65) (ReplayFast.packedGroup 6 0x346d983610036342402483890e6e1cd41ec407187f21e42037c00d1b66022c00a8db5007a36b41388041186e006c68486c91992038c1fc91730d69010603183d301ce3a0c020403d802a36d46db800d1b66006c6848007008603ac2a18cc9011a21846dc806f186e00f402983d522ee36bc34e86a700ae1bec3b280c9015e418418582471b4a35fc0db823080df010c02540659b6a006c1e783c91b5e36c401dcf9502cd00566db80150076010c0da804b8d92332201dc01b1a1236dc0328c37007a039c03c86a70eca1a7436786c30d4200ec0068db3002a36c420f80690116010c664805700de349407a8eb31d7a012c0d081a71aa236b41a1817080df36dc01d80431992015c00a8db1003634240328c37007a039c03c869d0d4e1d9435081a5009702340068db3083e0d8c39f83ad00d2022c0038ebd04ca037421a8db90392180c6d2804b0895019607f803a80ab1b2461b403b801a36cc00a8db1083e0d8c6d7803b0eba01541d68069011603ac88a86b50c3e162c1328603201636e202ac741007700347e88db2802b006c24f85cf08620ee41b78015090a01c200ac49f08620ee4011801b000e384416b8162801b006c6848d69001a0054664400d801a100c200816a801b00ec61b8835001a006c27f8513032900ee01d8daf001a35a400d8d0922de1a7436784ff0b9a3542006cd6901d636dc29e81b10dbe003402a803b1b5e1b8c350916f186e3b046db808f0c0d01567118db080970fcc830400d891200ec6d7800d0e7e1b0c30380f91b6100ee00d8d09007601bc664403b80ae001c1ff80ad20e60d9c1ce878d0a45003600d8083199200ec025800d1b5e0ffc063400d816e01940418cc90076012c02a8db7001a35446da801b1a12001c05683ff196e36bc1e7853708da024426b84db091219b403880ab02b5024600d8d0901ee1de435f80ab1e7101960418cc90076012c02a8db71b6a006c68480071b62122c03280ad07e60ffc6d7860722e243ea032c0551b6e36d46d8848b003634240068d5101ee020c6648183012236bc079809b15bd00ee02a8db707ae00ea02ac0650106332402a80a9003634246da83ff1b5e11b41e78cb7001a3544491801b1a1202ae0c28d6880ab006c6848083199201941ff8daf196e0fcc0068d5101ee001c02a80b70155015600d8d091b6a11b402483cf0096015461b8d7f22de1a7c39c86bf071a046c0ef895c80cb006c68480651b5e00346a88083199236d406d804b186e0f4c7c38d6881b701946d780831992001c05680b7830635a400d8d091b6a00346a880f7045d01960418cc9000e2eec83984f31e6e447a006c00d09fe36da006c083199236d41eb801b1a1214dc01d80e11ad202dc07581ab0dc61b9c3638765220634940ce8105001a36bc1ff809b0f4e0194049800701ba036c1f8400d81d614dc0d586e70eca1b8c36086df01260f5c00d8d09000e0f3c79c87a7001200340328107000903860418cc907ae00ec0258db50a6e106c049801b1a12001c0c1883507e60ffc6d7804908da0f3c07084490ebe3b04363873b0ef617548818389071a136c6d88d2506ba0ec42158fa5078221ac17b40e181d635a201dcc3701d200ea06dc04b139a00dc13c8234816f14e400d8d0906ba0d9c1b68daf1b6211b41e2848b016d020e00d8d0900df00546b440438036342400ac18b002900ee6da8db30126006c6848c37007a001c1ea8537083601e48b6869d0d461a9c39f86c30e961df43b29103089234941f98065008636bc23685d509ae36c42448dd1224e17242c5859b007636e406e8265223901966d9842f0c4236e2021cdb50a6e30dc1ea841b0036342401e80790d4e1d9422483f30d3a1b0c8818d250d461df48b6861f0126018c0038ffb0076037413287631aa204141cd8ecf01c222646d880990916136201dc01b1a12067407d8d68802b036c00d8d09008603d4692803b002a0194123806f036a05341b28e6b077101be06d8083186d019661b801b1a12010c07a8d2501ee354401d80950f4a06d40a68365077a40e433390ab0905010e01d80150036342402180651b6a01bc04d80db186e042c2ed87a507e61a7c12386bf0232045c23482b31cea091c04a800713f6070a070c3f315f2031c1cd8e2308820174244809909b1036e07f803a818f0d9c09a409b879203846d8406f80ca00ec00d8d09008636d46d983f700de03fc61b406f87aa042a032c03b002a039400d8d090086019461b809b1b660fdc827810b0d5a06d436086c706ca046423480f900e20ef41dc84f10b6e39ac037839a8137019461b803b01da388c0da80839ad2151c0b64065898200ec1bc80e5003634240288d6902ae34940418db100ca36cc1b3809b008608144ef83f30ee9026e00a80e5013610f42208af88137006c68480430d16026a032c41900ca0394021808507ee0d8c04d87910d5a1aa436086c70d1a1cd408b9085053a0f6c24884950ab618d2041c03b1ad2006c68485cf026636dc711853d1b660fdc102403b81ca36bc5d586af0dca35a42a381aa802b039400d8d09008603f46da80c71b5e0f3c2368bab00761ab400a8082818f03f46da861f00363424021800701b636cc1fb8417018e0f5408040db82060d9407e8db50c3e006c684804301c2036c6db85370836031c8b683f3186e014409a40db8206)))) (q (q (q (ReplayFast.packedGroup 6 0x39e2b381fe818f43e406340d58b8614142e240c9870e077405580e70c6218cc2bc8d1b057d02ae064803d001602ac2868e5518bd032601e800b01563022060c0c1005102ae00580ab007a03e406a85c30052224c06f84ef1496294452380c9148903ee1c185f281ab16e406a40f98b76002c06ac0d5015503de0938a8481eb049c48440f38a0a15ca01ec309007902ae00580031452019401ec0ab0606000c01e889301be16ec5428a7314c619d453c403d81e60c0c01e40f380520c0c00184ef150103860ea883a81bf13b401440d5860e0c0c52b40c189de3022055c00306062a32038c34100e1029e04c8c21024601ba044c1e112ed021e15b801e810b1a144b540639cee3ef4070405fa1e60af202ecce916f634fc115824a80b728f4489809713a9014602f800b00a2021c044805b000620c440686811192141446c81dd0ea201a4423405b80b6141402e805080b7016c028405f80a219fc476405d8d02232202dc12711b1014602888f300b313bc0144051810e0214479864d0052002c0288a4b112613b44528857002a13a479e90b70a221f84438818f1cb238f2028c00b0c9a016402890b70fd101662748f3d10aa1444418889f005213040438085022a063c36c876b08ee4074449806310dd014600584e88097000c0934049809601241a3404b809619b408f8d5a8097049c77c80511462016409380030cda1a042e88ab316a6077c0254059824e012445b834680a3091c2b8812700a2443c0aa813880a3049c001866d0ae6077c17287b91ef600ca024c00b0d0226f40c1804916d2155c3368d5b048e15c452581f51262020408a87ed1bed01263408069156626f40ec81830762000c12385710016292c0fa825901020de471f4033800619bc64086290fad00ae0938952803f02ac525401d86ca353a007c00f00560074097801f0bb20ed433484590ca238940fc8b85113a084200fcfd90bb210c432890af0775003e019801f09c2397c0a3801d0cd211643288feb08fe04b433d82c922fa003c83781208067007c2ec84e1028e00ac7a091310dea0d94090803700a2059200fc4e1028e11642fc83af1e9a0e54164801d0cd2116423d84bb23320d9482584590ca2007c644403183ee0f443e3402b803a2f9c0a384e1074500761708647003a31d42ec84e1005616d42cb402b8b8a0ed443580c10632184200ece5f003a0aac15482a7053e00ac33484590ca213841d7833708fe037c33d8348803b007415482ab1a7a0a0401b401d85520a9c01581d70062016c02e805702560074144867b09be066c04081c6806311642fc80a701aa0164871401d8046007422c89110cf604ac108402b8bda215200fc3190092052c02f8033003e00c401586692222086c218910680930aac018802b0066118c00f837b0c9e01240a440ed83aa07744af895921ee27fa075c2cb1f5100a6192802881d307740ea89f281cf07741c382b90e2e1c643c981ee815b077405640e5a03a2d2a071cb59150e2d0c57789c708a61314181885081c30fc434340db929e04545a140c988a616ec51c8a4f08f2133c424401b840e006a014cced1cce393c0b080f10051031e25c85c6816f126c89684f6815b075450340ab9db62aca054c68314ed027e2aa848703ba1f5a04dc1150123077415e814103da1c62047c7030131023618c82f2801f1184007408ba0aa1414774408396ca29fa03ec437002901e618182070009006e181801a80e30d6c180822680df3f9404c40699df2049a032c0030875018e1c08ade80ab073c513404b8cae1d3a024c64f0675010e3a389c5142a075452740418a2217c4021804b008242240c684ff009219f2026c1bb175d012e2f8851107d2424417181c50bc205fc0be809f0371012631e833c808714442f8804107d2010c33e8cab07c618f486383390526218a021c4ff0cfa194c0c640418be220442f887c30c76362414785110be203bc161403d80061a0c545403b822a2502014cced1c22007c02691eb02cd005600a8b2b1eea37da00ac5711bee0054012c5b91ac9005600a807d13f9006e5c38004802b35946fb80151342091c0058a41003629ac001819f0b722a94596901b0faa2f6a00dc015165626840058a4103b221dc38b87930b72407c59640158b7637da006c5170a320202004c9930375001e0f4835a800b35a40218cc9000a018c02a4005800e14f4075800d1b66022c00480051e0900260148daf007634940208009004a00f46dc40099b6200540da83c9001100560068db306c61a8476080eb003634243e880150f3230da020c0070a7a03ac256403b800e14f4075803d1b723b8c00d8d0901ea00a46d7803b000d00f60218cc9005236bc02b8bbb04d636943489060807742140d48489130636c2014c0431992001c29e800d1b66014c02a4015811e001a004c1571b69001e0068db3082e00546db8065001236e401e8dad002a36dc00d800701d600ec0208269009600a201dc0151b6a36dc0068db3003634240348db1007636bc23683f50091012e0d28166808300546da800d1e5236ca004c00900863322004c0151b6e01940048daf007a36b413880151b6a36dc00d803b1b6201a40068db30116001c07585431a0606bc3b2818301923eda004c03d1b5a09c400a8db5001a36cc045801b1a1211b40208c3700de0024038804a8093) (ReplayFast.packedGroup 6 0x22c0638ef5009e0432032c009005616d404c800b00ae0a3c73b82c70cda1414020808b08be01941ba8073096a056439940738012189445e84f320190196312802b001601040458099051e019477a804f0b6a39dc1638733005622f41f68099051e019432185610b32415c149886506b20412032c72f0055015e2e5802a8083002c032402b8056049c045804101fa06cc48f40418016049c04f807300ae03dc32c830501ea010484c8305069a296a015c07317d200aa04fc00900e6147c7b480f480e701cc04ec00b022d01ce093839e80af002c0938a4e809b0e0c045403f887e022a017c38717de0afa011c28f1ce900861e8808a80270f5404540098012193c3268f488013193c32685c30026008432786370c9a19dc32985c7051e07d40118329005e193c32981f501e23e7c36480dd0011008e327864d0b8e0a3c329802301e203742fe8003022e0c6402640238c9e194c0fa802f002700840118e230cf2193c32686510cee194c2e385c3051e16f40fa80130aea0e6c004c00900862e52004c00901160084327864d0ca227bc4fb89f313ea322c4f840238012022c010864f0c9a19443298035178e0f541cd8bcb07e6171c278861f051e189429a81f5179a2ed4011841d007e027201ac3cb011500263278653048e07d40048247011619e4327864d0ca200d40788f9f0d9203745cb8203079e02041068b9a806b091c00480230c9e194c017c0431711008e04580210cf2193c328867700260f2c1e88b99172e15d41cd40138c9e19342e386250b86022c32786390c6e1934328865307960f441ea8013178e2ed42d9805703760e840f08035178a0d643d08ede802703bc01086790c9a194433b8e23114e10245e480af016213c401185aa8013004c12380210cf2193c32686510ca6154c56e8009176d004e327864d0b8e170c1238073012a0084328865309e2004c06a80210cf218e431b80032252153c1ad829301ce00bc22e40138c9a194401084f10cf2193c329815f0a9e066c009839b010206ec1018bb28027193c32685c70c4a170c01086790c7218dc31e86770aea103c2d984ff0f9e004c16f833880e719e40108677012a193c3288073073615d404f808b1f3e0f2c5c58249171101ce04a80210cf219dc03981210aea047c04f41218c9e19343288203048e194c08b411f80e6025433c86770826022c1e283c7048e19e4327864d0ca2080c040811f04922edc1068b88823f19e45e1820d1715027e5da8249178101ce5d98249177d0086010864f0c9a02ac32981e113950086010814700e6008404f86370c7a0bec1ac82fe80e700840a3802100e6047c09083191719048633c864f0c9a194c7cf88010b8e1b240dd8b51022d047e0108319175e38545c640738042193c326865300e6047c18c8163175e2004777411f8c9e1934329880100850136327864d0ca607d402640dd8cf219dc30c4031870a022a010ca49013e162c244864f0c721934329828f05160a4c0fa8a0d0c4a047c1ac9179004235ec1db80dd028a00c401581ba80632ea45d28bb117722eb420e826c8043022c327865303ea027c3288edf0bfa168c01080350742010c018411f8c9e194c14781f501ab010c5d7409f8c9e19342e1408b81160164045809f0b7216a204fcaef0116027c2dd80d515f1027e0058a3913222bb40ee8aed011626440558dd5013e1e5c38d8a63033e05a200dc58b0035035604580290d0613bc573406f80de0352045cafb20aa022c5768afb024e022c57d811f051e27b208fc0330f72002c0018aed05ca28e2045c08b15f5046e156823a81fb134c07e41198d021ee452590951565045e0f083ea8217292c76a8ab2820f044408340d9946215cc1aa80d90e9e195c340893681b3000c23a40638a1e116c73b8fbd00c6036424e41078d02007a082c17d0671040e76a86ec81c72c8c54640db81b6038a080c10d02be1cca037cef9016e04142fa855f0202000c01987b91cda041c76a81d10b120de408181fb0b6a01bc3b4810b0cfe1c7c500410b83aa2a5a083c103020a17d43278adb06a9041608080330f7239b400181050132074476a85b50f150416080800300661ee4736809903a23b54081806f0ed23c4c33f8aa7155a38f457c410380de040415980330f721da47368003020602640e88ed50696041415a82bd0c66041c33f86b30a0a2f3a083c54108de0e0448d4105953a150448e410380de04043368103020a2b7426381d50216279a082c10100de040c2da8105020e19fc4d481d51402042e28b8660820f19b42da810500de35e2082c5f50abe040c0e88589072e0de42da81ad020200cc3dc8769000615042af864f08de38ec22887dd1129040e03781010566000c01987b91cda3b542da82bd0cfe1aca037c1010b6a157c037800300661ee473681d11daa0d3a080c00b0ae6002c07fc50518d503f626a8014806719b40198d5b006619fc001912d045239240bb866e806703f401984e5006603f418c8429222e2c7c70a808081fb00cc340866d11960a3c508804915d203f42608f7b0632002c09e808e81fb19b43408003051e28440248ae90cde195477d40338d02000c0198b530cae13dc3374033851e000c07e80b70cde195c50580330016291a019c1df006503f62828b570cae19bc2668aec80a301440d7401980a2006207cc7f51565)) (q (ReplayFast.packedGroup 6 0x291a003c5190a9e04447d780ef0222042c7d780090a320d6400340099cae042c0888519032a3ebc58f812b052a09e412a835b0602139418f87a102f613fc004863f0bca034400c802b03aa078a068c041003200ac0fe8064801304ac14a827904ea39ac00480d10b661712068c0d501a2085c2e340d1825603442be85fa821704447628519032a06848408334800f02bc077825f000d041e04f81dd0506010a082c5050345040e0968df681170f0c045407580ea022a080c443011503fe1d4808a81f7000c085408980060222079c0ab041d039e0558180818f02ac39640c38156380205ed0830a6500f601e8da6816f047c37f404f809e3dec1c540b3a0e642aa030c29b05320182053c43d011500360068b3281430034082409f801a2dda04ec00d1375016e006805a80bb003402e4055801a0152042c00d0109020e0068082813300340de4081801a2dea03ec00d040501ee0068ffc80e700344824071801a272a037c00d140501b60068b8280d3003458e4065801a2b02030c00d14b9015e006897e809f00344ab404b801a266a024c00d135501060068b8080730034546402b801a288200cc00d14ad005e28b810c801b19fc00c8017007200345ba85e701aa254a00cc017098600e200bc017003219b41b94017801a002c0158017149d00ae005867f002e03cc52a40238a0a174200bc0230016005c0fa806d0f7239b401540339272045459040238016005c0fa809d0101005e00c84470a0a012c024801703aa00e4005804100460464019404b9df2015c00c8ef90092005c0ea867f00822a2c5bc83a50532081c38b871305b61be40384017903a005c04081d10016012c02b804100663be43dc8e6d0205012e282801701020744005804100e600cc77c8118802f00e40258393002d012e40e800b01161414020804e8057002c020800d149e0d3402182bc8033012c015804b001a00e400c82a70552018448440638276045430a4061851e42f469f4019809644ec00c80630072199c77c823280330184090801900c6012c0068069123d006600580390ace199c032801900d301841058038803300e403185670cce027c228803300321ee2032c07b046e039a00cc04b001a1da4736858b00721724024804111ae2cf45898ab916ae293c238846f0536076c32b81131daa0dfc3d881d30aba0062030c04b00c1018e01c8567018d012e25f803980820264034806f0072002c05381d1009600cc3dc8e6d0142019201cc0991df2012c33683fd016601bc04c80330f7239b402580690082018c083803880c701bc034807d00c502ce008806e81433be404cc04b00ae030a037c04b0cda356c005806900960104789812e80cb1a04085404b80ca012c03485f501a9019602580690cda019405e806f00e5012e034850d0cc2002c03485050cda317c05980330f7239b4034809903a214140208ed5036602dc050804b069d02860598069013214140508ca900c63bd481540b380d2141400587890a1a01a4330809903a2012402080b301f606cc05b86730cde1ee43838e6d16e6246407089dc81f714340348661013207442828041009606cc05b86730e9e0d3a059c0ff00d1019600580690a0a0104032407d88b622a42fa83930a1e0104307807c813b2fa4030406980d200344a580b3167a0034045800b013a293a059d12d00c10276020843680d30034484806101ea040404e40618cda003457440498d020122025c51302f606640e04049801a26f44e28505152d003602581270092018400680330f721e3c0e8804d0af5003633f80690166003407d84bd00922c6a07dc049016600445508049147e01241d88081032e00ca059c127011600cc3dc8e6d0092002c03081d100d243a407d8ed518fd0126006828f001a0484061400d824e00cc3dc8e6d000615c4006806913c601240218ed513ad01260988133001a286c2f3812700661ee43c78571221e05540e880b30c12407c50b400d801601240938133000600cc3dc82e502621c1c3c7857103ea010c1f58a53001a407c2bd8a5106f22d4475a8d3e8267049c01987b90f1e15c447381d1221e010a098c81d024e000c01987b905ca01243b4878f0cfe29548878dab139207440888cf916fe17ac58d8011005e2d2a097c04f011504b61c0808a82570bbc72b8800820b04ac0558b77020a078a095c301000623a2094c4c50115048e2f880ae824317e428b80ae80db00cc03640cf83be0af2004c009019d047e0048604822f002485b410d80123cba082c00910850406004861281fb002470b40f780120a4207ac009087103c6004900c81cf00248a840dd8012459206cc0090e0903560048ada818f002484640c580123892057c0090cf9027e004864a811f0024189407d87260ebc0458e411c460402039c057096501b6015806d1b460262036c02b0132015c020800b0cda01b40478be5088a13040888e9f0cde1ee4736867f18be1f4c545406d80ae01040058065811619b41bb85b080af0104005802b0116141402b8f13009f19b434085d100fa0d1a011c02b101600ac02b800b0132008c01585b50132002c02b828f1cee0b1c336850500ca13c403980090cda00ac2da80570cd61414278809900160a3c73b82c71e26204c1a281d122fe022c306810d009e38441ba8ef5018a19247ac850100da1f640a180d880e7) (ReplayFast.packedGroup 6 0xe601190ab022200f401c802d006e008c095835b0682006413190db004e05bc0558fe301f100f6011803d04c605ec86d403d804600e612b811680470d6c13b802d1ce600040088037007e0e6c0168e6b06b631b40c180190016224c02c807f0072000c01580231c46097445780e9007a0c8c0298d9080730004016835b006e31b401c8059112639ac13b8295007e0104008839b20fa3a040bc82390ad2010c05f802b008b02ac01340438002197c02180f71c460cc42f240438002197c6cc80dd225219240bd833c808300b42e0403f807e00042db802d065e045a01fc0010b6e00b4735803f000600ac44983be807f02d4000802d00b208e440f403d98523074035804517b900e609290aa806f00041ad827701b2208c02c810f014a224c28f802d001639ac14a80d720fa028c08e8da303ea00e42e08533048600dc1f280988073000406c802d01ae01640478370805b189c08b402383ea36346b8854b1bb90066000800b00b2292c00c86dc803b016400040198002006400581910039006600080230a2220e40008031003200a4260800b148e38ec3b6879313ae00c4658896c8047004429d401d8002002c06040199126000200bc5bb0c5d004606f8000801f0ef4015400d832600f2004c9c903ba2ad2000c001225a356c00087ed00120034000828f001e00b428e80f10086010404f80bd11ce1e5c387807b049e02542d2400f837e003404f8009051e010c00880bd009a15ec3cb85d1001e1c6c7e480a7151203ea008c009051e003404f81a30156032c0df400d8b6a00042e185cb0b3a0002004c0110003002c0048c5d00010026004810900010026003800900d2085c00b809f0082155c0798070801300fc000c02300120004016800d06320184036828f233e068c0ea80c30e2e1e4c385801900823c4c02e809e803300b400c400180120034005806d051e0004088831902be0d14011919f1bee00740d19163037e003c0ea8cad198a03242a2809f21ae16d410c80831979008e00580090ba10006000801d803a01b200cc0e700c90006005800923420024036828f001e02c4000400fa33e1d6404b81be801b002c036828f001e07d4011806d051e006400680390a0a3be4071801b0b6a0202011c00f001601b41478023068a14148cf8df70346328c3ac80ab00923fc41f48807084e06fa024d0b100f63432011c00f001601b41478f1303e90066036800b004601b4005856b001f002c00485d10012003c036828f003207548cf401980da0074004800f0156002c036828f0032467c6fb81bf0eb2328c04b8410803301b4789806d001206fc6fb800f01560a3c04f80c9070e04446c6829301650026024800f0012002c00c4009801601b428281070a0a027c00380088093003c005806d0a0a041c0558007051e027c522806f019e1c5c3c9804919f20102024c505013e0a3c03780070156033c38b87930e160172007c06d001e04140d1806d051e002c021809f0072003402b804912da001c018869a801f00e4024800b00da0a3c260804b0346001c007404b8a0a0272007c96d001a015c14d809f0086003c0258429034500e6005896d00da0a3c02489b5034614140038043009e04a401c404f8a0a0a3c4b2851900fa0284078805703fa010201cc45312da01cc23886990ee20a6438d8089057900be238907f003d00b6049805b047100ae0158c51006a375a015c08b0042314a009c51101f900360068085012608e433d8f1a801b06cc006400f870e0aec70187190ede00ba006c00f1bee0034009800f011a038c14c919f034606fc0ea8103009d0036006801d8a22048a006c06d1df2004c006802b003a02ac16e401d8c3e00e40168d5b0fa61c5c385801d00820b743e987170f26187c0f88d1500aa085c04f401d8c3e356c00b806901c20b72006c013001e001c341800c8027002c0d985d0801f02ec057800f002207d2007c0b7003a0044057809f225a031400e8011015e0a3c896809f001e004c18080cb0fda0342009d12d003a0a3c00880af013e003c00980d5019603447cf83ae81ab44b406a4013a25a138400980d5815600740d140138026364a068c01d037d032e0538a81009a029c52580eb142103162e88d5b03be02f6147919e817702bc00e8800815f143c3808583015d02de00e859c8027004c614401d89be00a2007c00f0a1e1c02007c4e1003a08a47ec85d90862397c04684f50632051c51583990722059c0078f0d08fa02dc06580bc801f00740058669001e116414380c503e50076005850f063a023405d800f0e0213842ec8379003a10a42e8919f013e000c0ef825900c902662328502812701f42f48085810a03546ad40859e2601f602d807d0472356c2f3811680fb021428c817b022e01f408d809321920cf42e9850908ce0c5c240409382f6046c28c807d0c920abc2848093043a00da042c09f00b6186a03ec46507de142202dc12b07f90156178809700d1002601881cc800f44b402c800700aa04540048d7680ab002c02c800918bd001e0038059005a002689680070016016404280ab0a0a0a3c04f8043013207d40048429073601f42bd8d8d0f2e0c64387871b00aa2dcc02d8250810b0214039400989ca1304005850500b20a3c0fa8007225a0264021809f015603d41cd807d1b1a002418c8054801303ac2bd8a450a36))) (q (q (ReplayFast.packedGroup 5 0x1bc40ae800e803f00040cf80ab0022016444980290982002c00a801f0e321dbc238845316a50076000819f0156004402c8893000a00a4260800b003a00540438936803b0004055819f112600140138011000a006449090f712690036000800d00b200144a380070d0600042dd8036803701e44a6400d8002001c2dd801100b2003400c4013801200445a08019003629ba006c1151ac9001e00080130156224c0048005003200a4260800b00221704006828f003a001c1bc87f700ee363c8c68d05006603fc4a48253166d001e000800d001200140148d8d007a0574682808b000e363c81b8322803b000400c80ab00b2224c005801103aa1f34056813b003a43d4076819f13b5007600c800b0022018a009c009001617042b58001015600640ee80130012224c6c687f71b1e00d47cf8c2880270004014804d00620034009815d0d92055c6b08d0519821a946904013804230a2006c0090b82002c2b540098002001400c80110b7216dc00689c90156002402c801512862d84018809a801300044498001001a00e42db85b900262724055801900122d540188090801300044e480ab003243dc87a805f03ba00240cf8a8280270004008853500490036000800d0b720164317400d800216dc002800b0022004c006834c800f001c00c801100760052006c0110026001c00680050032002c36a80231abd004e0008013015616dc002800b0022040400e8041170a26dc4558d11006200fa020c0010b6e0014005801100523414378815d02a200f661480211b19007600085b70b7200741044013800216dc2dc801903ba0164104400d800216dc00280190016004400681dd069a000400680110d0600fc000801903ba067c2db801300b229ea009c001015600640ee85b70052130400582990fa62e8c38c812d0ede11c4229803d0f9a004c584403d800200640ee84e30a1a02b441c8b04801b1a0c000819f0b6e001400c802909820044006889300b2005453d8b4f177a2502006c03d0156006450c8001007a006401484c10022003401fc059002900f600085b7000a006401484c10022001c3418015022a224c4a0893700623de471d4033800200640088893006500e600085b9006f001400c8011169604544aa402d800e001400c801112020052015ce3b19b200c448140278d0624ea011c031018d001601b801d005a011401b802d004e00dc011801103ce0004449803700460c2c70a835b04ee060c000802b1c46002c01490a3017e001401c90371ea216dc2ef403980ce22bc01c8075004235c46ec8ddf1bba108c137853d00a100e660e8c5117ba01ac02385dc8047008c01c825f022d) (ReplayFast.packedGroup 4 0xc32e82cd000e00444498009000a006401484c101b603fc24c82d30d0627242dd80cd1389002e000800700b226f2001c001000e004402c80290982002c006800f005a00544b984530006067c017400f801a001c4bc8001001e001c0cf8003000a0064009890721ce2602009c007002226b2007c005000e004438c876f001e26b4000801900521304015400f8002001c02c8016801b0004003801100b2224c0028019005213044d788ff133e25c408a8003033e25f405c8edb00621c644d8876f001d001e00080591126001c00e800d0026006c53a40138002003400e805900262a02006c001003e0034055801100b2224c00480190052130403c8b590026005415b87d2803f00740048b868037000444985bb0151004e3418001001a001c2dd80590022004c38c876f203a3592009c001003a001c2dd8009170e004c004800500322a2c055911900350076000800d000e16ec0558019033e007c080801d00423b6c55f402180221c643b780e4803b0004003800d003e04042dd801d0156004444980290982008438c876f164a003e007847080430004003800d003e00642dd819f0156224c76d81011559003e00085bb1126002400c8029098218cc5f68379025a003c080808b160e344c2fa851101a5003e00088930012001400580110052)) (q (ReplayFast.packedGroup 1 0x40038893136a001c00889ad0016001c00280190006336448340038006001c00280190ee21c6c0049119120d002600087670ee61db43ce84530016) (ReplayFast.packedGroup 0 0x1064a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28524 : (runProg 6 (evenMask 217) (s28524,get4 s28524 0) p28524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h15 h40 h63 h64 h76 h80 h84 h88 h94 h96 h100 h104 h109 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28524 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4172 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z921,Z5274,Z921,Z921⟩,⟨Z1959,Z6752,Z1959,Z1959⟩,Z2829⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4548,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R (R Z5493 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z6887,Z2185,Z2185⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u65 Z421 65),(R Z4914 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,Z5715,Z1394,Z1394⟩,⟨(R u109 Z2339 109),(R Z7075 u80 80),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3522⟩,⟨⟨Z646,(R (R (R Z5114 u63 63) u84 84) u127 127),Z646,Z646⟩,⟨Z1723,(R (R Z5871 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u116 Z2590 116),Z7493,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R (R Z5312 u63 63) u127 127),Z973,Z973⟩,⟨(R u7 Z1992 7),(R Z6786 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 (R u40 Z2886 40) 64)⟩,⟨⟨Z287,(R (R Z4588 u63 63) u127 127),Z287,Z287⟩,⟨(R u121 Z1268 121),(R (R Z5541 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z6920,Z2221,Z2221⟩,Z3353⟩,⟨⟨(R u76 Z470 76),(R (R Z4978 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1433 96),Z5755,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2401,Z7205,Z2401,Z2401⟩,Z3582⟩,⟨⟨(R u71 Z746 71),(R Z5150 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),Z6142,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2648 116),Z7551,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4366 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,Z5375,Z1073,Z1073⟩,⟨(R u40 Z2044 40),Z6815,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z318 71),Z4662,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1322,(R (R Z5586 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2242,Z6949,Z2242,Z2242⟩,Z3415⟩,⟨⟨(R u76 Z523 76),Z5036,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1553,Z5780,Z1553,Z1553⟩,⟨(R u64 (R u40 Z2471 40) 64),(R Z7298 u80 80),(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,Z3644⟩,⟨⟨(R u65 Z845 65),(R Z5180 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z6466,Z1817,Z1817⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7609,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R Z4499 u100 100),Z88,Z88⟩,⟨Z1121,(R Z5448 u100 100),Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z6856,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z335 7),Z4715,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5689 u100 100),Z1373,Z1373⟩,⟨(R u76 Z2272 76),Z7018,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3470⟩,⟨⟨(R u76 Z592 76),(R Z5069 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),Z5840,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),(R Z7401 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3692⟩,⟨⟨Z887,Z5231,Z887,Z887⟩,⟨Z1898,Z6724,Z1898,Z1898⟩,⟨(R Z2769 u125 125),Z7748,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4184 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,Z5282,Z938,Z938⟩,⟨(R Z1971 u104 104),Z6760,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2852⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4556,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1212 88),(R (R Z5505 u63 63) u127 127),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2189,Z6892,Z2189,Z2189⟩,Z3319⟩,⟨⟨(R u65 Z428 65),Z4921,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1409,Z5732,Z1409,Z1409⟩,⟨(R (R u109 Z2346 109) u125 125),Z7097,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3530⟩,⟨⟨Z657,(R (R Z5131 u84 84) u100 100),Z657,Z657⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨Z2611,Z7502,Z2611,Z2611⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4292,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z994 u52 52),(R (R Z5326 u63 63) u127 127),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u7 Z1997 7),Z6796,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z293,Z4598,Z293,Z293⟩,⟨(R u121 Z1276 121),Z5549,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6925,Z2226,Z2226⟩,Z3372⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,(R (R Z5760 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u109 Z2428 109),Z7221,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3594⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z5154 u84 84),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1773,(R Z6294 u80 80),Z1773,Z1773⟩,⟨Z2655,Z7572,Z2655,Z2655⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4420 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z5397,Z1082,Z1082⟩,⟨(R u40 Z2052 40),Z6821,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4671 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1339 u94 94),(R Z5663 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2247,Z6961,Z2247,Z2247⟩,Z3427⟩,⟨⟨Z531,Z5042,Z531,Z531⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),Z5786,(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨Z2481,Z7307,Z2481,Z2481⟩,Z3651⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1823 40),Z6614,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2719,Z7619,Z2719,Z2719⟩,Z3887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4512 u63 63) u100 100) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6862,Z2136,Z2136⟩,(R u121 Z3060 121)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4722,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1379,(R Z5694 u100 100),Z1379,Z1379⟩,⟨Z2280,Z7056,Z2280,Z2280⟩,Z3489⟩,⟨⟨(R u76 Z596 76),(R Z5082 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1694 65),(R (R Z5849 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z7413 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z899,(R Z5252 u100 100),Z899,Z899⟩,⟨(R u109 Z1905 109),(R Z6733 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2803 126),Z7755,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4206 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R Z5297 u63 63) u127 127),Z943,Z943⟩,⟨Z1975,Z6767,Z1975,Z1975⟩,Z2864⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4570,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1224 88),(R Z5522 u100 100),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2204,Z6897,Z2204,Z2204⟩,Z3323⟩,⟨⟨Z440,Z4946,Z440,Z440⟩,⟨(R (R Z1420 u12 12) u32 32),Z5741,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7129,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3563⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1746,Z6002,Z1746,Z1746⟩,⟨(R Z2637 u52 52),Z7525,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4311 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z5353 u100 100),Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z6803,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z297,Z4616,Z297,Z297⟩,⟨Z1282,(R (R Z5558 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2234,(R Z6934 u80 80),Z2234,Z2234⟩,Z3380⟩,⟨⟨Z491,Z5014,Z491,Z491⟩,⟨Z1484,Z5771,Z1484,Z1484⟩,⟨(R u109 Z2440 109),Z7250,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3611⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R Z5159 u84 84),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1791,Z6366,Z1791,Z1791⟩,⟨Z2659,Z7590,Z2659,Z2659⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4475 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5411 u63 63) u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2083,Z6840,Z2083,Z2083⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z327 71),Z4684,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1347,(R Z5669 u100 100),Z1347,Z1347⟩,⟨Z2254,Z6978,Z2254,Z2254⟩,Z3443⟩,⟨⟨(R u76 Z575 76),Z5052,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1584 96),Z5800,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7322,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3671⟩,⟨⟨Z864,Z5201,Z864,Z864⟩,⟨(R u40 Z1831 40),Z6714,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7669,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4527,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),Z5471,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6868,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4730 u63 63) u127 127),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1386,(R Z5702 u100 100),Z1386,Z1386⟩,⟨(R Z2289 u100 100),Z7061,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3501⟩,⟨⟨(R Z620 u15 15),(R Z5093 u84 84),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1701 65),Z5858,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z7445 u80 80),Z2560,Z2560⟩,Z3715⟩,⟨⟨Z910,Z5259,Z910,Z910⟩,⟨Z1920,Z6740,Z1920,Z1920⟩,⟨(R u126 Z2812 126),Z7769,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4239,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z5308,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6780 u80 80),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R Z2875 u127 127)⟩,⟨⟨Z268,Z4582,Z268,Z268⟩,⟨(R u57 Z1239 57),(R Z5530 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z6907,Z2213,Z2213⟩,Z3328⟩,⟨⟨(R Z462 u12 12),(R (R Z4965 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5750,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u126 Z2390 126),Z7152,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3569⟩,⟨⟨(R Z703 u94 94),(R Z5145 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,Z6074,Z1758,Z1758⟩,⟨(R u116 Z2644 116),Z7532,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3784⟩⟩,⟨⟨⟨Z35,Z4342,Z35,Z35⟩,⟨Z1060,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1060,Z1060⟩,⟨(R u40 Z2031 40),Z6810,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z309 7),Z4652,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1312 u58 58),(R (R Z5576 u63 63) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2238,(R Z6939 u80 80),Z2238,Z2238⟩,Z3386⟩,⟨⟨(R Z517 u12 12),Z5023,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5776,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2461,(R Z7293 u80 80),Z2461,Z2461⟩,Z3633⟩,⟨⟨(R u1 Z823 1),(R Z5175 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u100 100),Z6398,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2697 116),Z7596,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4490 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5419 u100 100),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z6845,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4691 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,(R Z5674 u100 100),Z1361,Z1361⟩,⟨(R Z2267 u12 12),Z7009,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3454⟩,⟨⟨(R u76 Z582 76),(R Z5059 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R (R Z5810 u63 63) u127 127),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u57 Z2518 57),Z7355,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3679⟩,⟨⟨Z877,(R Z5210 u100 100),Z877,Z877⟩,⟨(R Z1893 u45 45),Z6718,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2761,Z7742,Z2761,Z2761⟩,Z4082⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4542,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5480 u63 63) u127 127),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2173,Z6882,Z2173,Z2173⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z398 1),(R Z4905 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1390,Z1390⟩,⟨(R u109 Z2328 109),(R Z7070 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3512⟩,⟨⟨Z631,(R (R (R Z5101 u63 63) u84 84) u127 127),Z631,Z631⟩,⟨Z1712,(R (R Z5867 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7461 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3726⟩,⟨⟨(R Z914 u84 84),(R (R Z5267 u63 63) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1931,Z6745,Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z7804,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4176 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5275,Z922,Z922⟩,⟨Z1960,Z6756,Z1960,Z1960⟩,Z2832⟩,⟨⟨Z194,(R (R Z4550 u63 63) u127 127),Z194,Z194⟩,⟨(R u71 Z1174 71),Z5496,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z6888,Z2186,Z2186⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u65 Z422 65),(R Z4915 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1396,(R (R Z5716 u63 63) u127 127),Z1396,Z1396⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7078 u80 80),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3524⟩,⟨⟨Z652,(R (R Z5127 u84 84) u100 100),Z652,Z652⟩,⟨Z1724,(R (R Z5872 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2598 116),Z7495,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4250 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z5320,Z978,Z978⟩,⟨(R u7 Z1993 7),(R Z6789 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z2905 116)⟩,⟨⟨Z288,Z4594,Z288,Z288⟩,⟨(R u121 Z1270 121),Z5542,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z6922,Z2222,Z2222⟩,Z3355⟩,⟨⟨Z473,(R Z4992 u100 100),Z473,Z473⟩,⟨(R u76 Z1436 76),Z5757,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2423 u15 15) u45 45),Z7215,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3583⟩,⟨⟨(R u71 Z748 71),(R Z5151 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z6158,Z1763,Z1763⟩,⟨(R u116 Z2649 116),Z7561,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4414,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,Z5376,Z1074,Z1074⟩,⟨(R u40 Z2047 40),Z6817,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z319 71),Z4666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1328,(R Z5653 u100 100),Z1328,Z1328⟩,⟨Z2243,Z6951,Z2243,Z2243⟩,Z3422⟩,⟨⟨(R u76 Z525 76),Z5039,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1564,(R (R Z5782 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u40 Z2472 40),(R Z7299 u80 80),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3645⟩,⟨⟨(R u65 Z847 65),(R Z5181 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1819 40),Z6478,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7612,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4502 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z6857,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z336 7),Z4716,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R Z5690 u100 100),Z1375,Z1375⟩,⟨Z2274,Z7046,Z2274,Z2274⟩,Z3471⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5071 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5842 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z7403 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3694⟩,⟨⟨Z888,(R (R Z5234 u63 63) u127 127),Z888,Z888⟩,⟨(R u109 Z1899 109),Z6725,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2770 u125 125),Z7750,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R (R Z5284 u63 63) u127 127),Z940,Z940⟩,⟨(R Z1972 u104 104),Z6763,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2854⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4562,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5507 u63 63) u127 127),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2194,Z6893,Z2194,Z2194⟩,Z3320⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5736,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7100,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3531⟩,⟨⟨Z663,(R (R Z5132 u84 84) u100 100),Z663,Z663⟩,⟨Z1735,Z5982,Z1735,Z1735⟩,⟨Z2613,Z7503,Z2613,Z2613⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4306,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5337,Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6798,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z294,Z4602,Z294,Z294⟩,⟨(R u121 Z1277 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6928,Z2230,Z2230⟩,Z3373⟩,⟨⟨(R u76 Z480 76),Z5005,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5768,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u109 Z2429 109),Z7226,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3596⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5155 u84 84),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1787,(R Z6322 u80 80),Z1787,Z1787⟩,⟨Z2656,Z7577,Z2656,Z2656⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4470 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5402 u63 63) u127 127),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u40 Z2053 40),Z6822,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z324 71),(R (R Z4672 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1340 u94 94),(R Z5665 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2248,Z6963,Z2248,Z2248⟩,Z3428⟩,⟨⟨Z535,(R (R Z5046 u63 63) u127 127),Z535,Z535⟩,⟨(R u96 Z1580 96),(R (R Z5787 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7308,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3661⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1825 40),Z6638,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2735,Z7620,Z2735,Z2735⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4514,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2138,Z6863,Z2138,Z2138⟩,(R Z3069 u127 127)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4726 u63 63) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1381,(R Z5696 u100 100),Z1381,Z1381⟩,⟨(R u76 Z2281 76),Z7058,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3493⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5086 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1695 65),Z5850,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z7415 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨Z907,(R Z5256 u100 100),Z907,Z907⟩,⟨Z1909,Z6735,Z1909,Z1909⟩,⟨(R u126 Z2806 126),Z7758,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z5301,Z958,Z958⟩,⟨(R Z1976 u104 104),Z6771,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4575,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5523 u100 100),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2207,Z6898,Z2207,Z2207⟩,Z3324⟩,⟨⟨Z450,Z4950,Z450,Z450⟩,⟨(R u96 Z1421 96),(R (R Z5742 u63 63) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7130,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3564⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5138 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1755,Z6030,Z1755,Z1755⟩,⟨(R u116 Z2640 116),Z7527,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4312 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R Z5356 u100 100),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6805,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z298,(R (R Z4618 u63 63) u127 127),Z298,Z298⟩,⟨Z1288,(R (R Z5571 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2235,(R Z6936 u80 80),Z2235,Z2235⟩,Z3382⟩,⟨⟨Z493,Z5019,Z493,Z493⟩,⟨Z1485,Z5772,Z1485,Z1485⟩,⟨(R Z2452 u127 127),Z7254,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3613⟩,⟨⟨Z811,(R Z5162 u84 84),Z811,Z811⟩,⟨Z1802,Z6370,Z1802,Z1802⟩,⟨Z2665,Z7591,Z2665,Z2665⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4478 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1103 88),(R (R Z5414 u63 63) u127 127),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u57 Z2086 57),Z6841,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z328 71),Z4686,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1349,(R Z5670 u100 100),Z1349,Z1349⟩,⟨Z2256,Z6993,Z2256,Z2256⟩,Z3445⟩,⟨⟨(R u76 Z576 76),(R (R Z5053 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 Z1585 96),(R (R Z5801 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z7324,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3674⟩,⟨⟨Z866,Z5202,Z866,Z866⟩,⟨Z1833,Z6715,Z1833,Z1833⟩,⟨Z2755,Z7672,Z2755,Z2755⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z141,Z4530,Z141,Z141⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5472 u63 63) u127 127),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2160 u58 58),Z6870,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u116 Z3117 116)⟩,⟨⟨Z387,(R (R Z4731 u63 63) u127 127),Z387,Z387⟩,⟨Z1387,(R Z5703 u100 100),Z1387,Z1387⟩,⟨(R u109 Z2323 109),Z7064,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3503⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z5095 u84 84),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u65 Z1703 65),(R (R Z5859 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7446 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3716⟩,⟨⟨(R Z911 u84 84),Z5262,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1924,Z6741,Z1924,Z1924⟩,⟨(R u126 Z2813 126),Z7778,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4242,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R (R Z5309 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6781 u80 80),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R Z2876 u127 127)⟩,⟨⟨Z269,Z4584,Z269,Z269⟩,⟨(R u57 Z1242 57),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z6909,Z2216,Z2216⟩,Z3337⟩,⟨⟨(R Z464 u12 12),(R Z4967 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u96 Z1427 96),(R (R Z5751 u63 63) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2391 126),Z7154,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3570⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5146 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1759 u100 100),Z6086,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2645 116),Z7539,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4350,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1067,Z5363,Z1067,Z1067⟩,⟨(R u40 Z2035 40),Z6811,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z312 7),Z4654,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5582,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2239,(R Z6942 u80 80),Z2239,Z2239⟩,Z3388⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5026,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5777,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z7294 u80 80),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3635⟩,⟨⟨(R u1 Z827 1),(R Z5176 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1814 u100 100),Z6410,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2703 116),Z7605,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4491 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1114 88),Z5425,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6847,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z332 71),Z4694,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1363,(R Z5676 u100 100),Z1363,Z1363⟩,⟨(R Z2268 u12 12),Z7010,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3456⟩,⟨⟨(R u76 Z586 76),(R (R Z5061 u84 84) u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5812,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u57 Z2525 57),Z7379,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3689⟩,⟨⟨Z878,Z5216,Z878,Z878⟩,⟨Z1894,Z6719,Z1894,Z1894⟩,⟨Z2764,Z7744,Z2764,Z2764⟩,Z4086⟩⟩,⟨⟨⟨Z164,Z4543,Z164,Z164⟩,⟨(R u71 Z1167 71),Z5488,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6884,Z2177,Z2177⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z401 1),(R Z4906 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1391,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1391,Z1391⟩,⟨(R u109 Z2330 109),(R Z7072 u80 80),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3517⟩,⟨⟨(R u109 Z635 109),(R (R Z5103 u84 84) u100 100),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1713,(R (R Z5868 u63 63) u127 127),Z1713,Z1713⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7470 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3727⟩,⟨⟨Z915,Z5268,Z915,Z915⟩,⟨(R u40 Z1937 40),(R Z6749 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2821,Z7820,Z2821,Z2821⟩,(R Z4164 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4178 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R (R Z5276 u63 63) u127 127),Z924,Z924⟩,⟨Z1968,Z6757,Z1968,Z1968⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4551 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z6889,Z2187,Z2187⟩,(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩,⟨⟨(R u65 Z424 65),(R Z4919 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,Z5719,Z1398,Z1398⟩,⟨(R (R u109 Z2344 109) u125 125),Z7085,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3527⟩,⟨⟨Z653,(R (R Z5128 u84 84) u100 100),Z653,Z653⟩,⟨Z1726,Z5958,Z1726,Z1726⟩,⟨(R u116 Z2599 116),Z7498,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4251 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,Z5321,Z984,Z984⟩,⟨(R u7 Z1995 7),Z6793,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 (R u88 Z2911 88) 116)⟩,⟨⟨Z291,Z4595,Z291,Z291⟩,⟨(R u121 Z1271 121),Z5544,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6923,Z2223,Z2223⟩,Z3357⟩,⟨⟨(R u76 Z477 76),(R Z4995 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5758,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R (R Z2425 u15 15) u45 45) u63 63),Z7217,(R (R (R Z2425 u15 15) u45 45) u63 63),(R (R (R Z2425 u15 15) u45 45) u63 63)⟩,Z3585⟩,⟨⟨(R u71 Z749 71),(R Z5152 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),Z6178,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2651,Z7568,Z2651,Z2651⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4416,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R (R Z5381 u63 63) u127 127),Z1075,Z1075⟩,⟨(R u40 Z2048 40),Z6819,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z320 71),Z4668,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1336 u94 94),(R Z5661 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2244,Z6955,Z2244,Z2244⟩,Z3424⟩,⟨⟨(R u76 Z526 76),Z5040,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5784,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u64 Z2473 64),(R Z7300 u80 80),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3647⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z6542,Z1820,Z1820⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7614,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4507 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5454,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6859,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4719 u63 63) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1376,(R Z5691 u100 100),Z1376,Z1376⟩,⟨(R u76 Z2275 76),Z7054,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3472⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1689 65),Z5845,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z7404 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨Z895,(R Z5248 u100 100),Z895,Z895⟩,⟨(R u109 Z1902 109),Z6731,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2771 u125 125),Z7751,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,Z5292,Z941,Z941⟩,⟨(R Z1973 u104 104),(R Z6764 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2855⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4564,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z5508 u63 63) u127 127),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2196,Z6894,Z2196,Z2196⟩,Z3321⟩,⟨⟨(R u65 Z431 65),Z4935,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1417 u12 12) u32 32),(R (R Z5737 u63 63) u127 127),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7108,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3533⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5134 u84 84) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1738,Z5990,Z1738,Z1738⟩,⟨Z2632,Z7523,Z2632,Z2632⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5339 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6799,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z295,Z4610,Z295,Z295⟩,⟨(R u121 Z1279 121),Z5556,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,(R Z6932 u80 80),Z2232,Z2232⟩,Z3375⟩,⟨⟨(R u76 Z481 76),(R (R Z5011 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5769,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u109 Z2431 109),Z7228,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3606⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,⟨Z1788,Z6350,Z1788,Z1788⟩,⟨Z2657,Z7588,Z2657,Z2657⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4471 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5406,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u40 Z2054 40),Z6825,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z325 71),Z4674,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5666 u100 100),Z1341,Z1341⟩,⟨Z2250,Z6974,Z2250,Z2250⟩,Z3430⟩,⟨⟨Z545,Z5048,Z545,Z545⟩,⟨(R u96 Z1581 96),(R (R Z5788 u63 63) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7310,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3663⟩,⟨⟨(R u65 Z856 65),Z5194,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z6650,Z1827,Z1827⟩,⟨(R (R Z2741 u54 54) u61 61),Z7627,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4515,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),Z5469,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z6865,Z2151,Z2151⟩,Z3071⟩,⟨⟨(R u71 Z361 71),(R (R Z4727 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1384,Z1384⟩,⟨(R u76 Z2284 76),Z7059,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3495⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5087 u63 63) u84 84) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5851 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),(R Z7416 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩,⟨⟨Z908,(R (R (R Z5257 u63 63) u100 100) u127 127),Z908,Z908⟩,⟨(R u109 Z1911 109),Z6738,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2807 126),Z7763,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4214,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z5302 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z6772,Z1977,Z1977⟩,(R Z2873 u127 127)⟩,⟨⟨Z247,Z4578,Z247,Z247⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5525 u100 100),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2209,Z6900,Z2209,Z2209⟩,Z3326⟩,⟨⟨Z459,(R (R Z4951 u63 63) u127 127),Z459,Z459⟩,⟨(R u76 Z1423 76),Z5748,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2386 126),Z7138,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5141 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1756,Z6046,Z1756,Z1756⟩,⟨(R u116 Z2642 116),Z7528,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4322 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R Z5357 u100 100),Z1056,Z1056⟩,⟨(R u71 Z2023 71),Z6806,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z305 7),Z4650,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5574,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2236,(R Z6937 u80 80),Z2236,Z2236⟩,Z3384⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5020 u63 63) u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1487,(R (R Z5773 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2454,Z7265,Z2454,Z2454⟩,Z3620⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z6374,Z1805,Z1805⟩,⟨(R u116 Z2693 116),Z7593,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4486 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1105 88),(R (R Z5416 u63 63) u127 127),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u57 Z2097 57),Z6842,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z329 71),Z4688,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1355,Z1355⟩,⟨Z2259,Z6994,Z2259,Z2259⟩,Z3446⟩,⟨⟨(R u76 Z580 76),(R (R Z5055 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1590,Z5804,Z1590,Z1590⟩,⟨(R u57 Z2509 57),Z7326,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨Z875,Z5206,Z875,Z875⟩,⟨(R u40 Z1836 40),(R Z6716 u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2757,Z7734,Z2757,Z2757⟩,Z4060⟩⟩,⟨⟨⟨Z160,Z4534,Z160,Z160⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5474,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6878,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u1 Z389 1),(R (R Z4732 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R Z7068 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3505⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z5096 u84 84),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u65 Z1704 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7449 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3718⟩,⟨⟨(R Z912 u84 84),Z5264,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u40 Z1925 40),Z6742,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z2815 126),Z7799,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4243,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5310,Z969,Z969⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6783 u80 80),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R Z2877 u127 127)⟩,⟨⟨Z270,(R (R Z4586 u63 63) u127 127),Z270,Z270⟩,⟨(R u57 Z1244 57),Z5532,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,Z6918,Z2217,Z2217⟩,Z3351⟩,⟨⟨(R u76 Z467 76),Z4968,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1430 76),(R (R Z5752 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2393 126),(R Z7195 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3574⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),Z6118,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2646 116),Z7542,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4358,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,Z5371,Z1070,Z1070⟩,⟨(R u40 Z2041 40),Z6812,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z316 7),Z4659,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5584,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2240,Z6946,Z2240,Z2240⟩,Z3390⟩,⟨⟨(R Z519 u15 15),Z5027,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5778 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u40 Z2463 40),(R Z7295 u80 80),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3641⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),Z6422,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7606,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4492 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1115 88),Z5429,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u121 Z2117 121),Z6848,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z333 71),Z4698,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R Z5678 u100 100),Z1369,Z1369⟩,⟨Z2269,Z7012,Z2269,Z2269⟩,Z3458⟩,⟨⟨(R u76 Z587 76),(R Z5063 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,(R (R Z5815 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2530,(R Z7398 u80 80),Z2530,Z2530⟩,Z3690⟩,⟨⟨Z879,(R (R Z5221 u63 63) u127 127),Z879,Z879⟩,⟨(R Z1895 u45 45),Z6721,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2766 u125 125),Z7745,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4088⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4546,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1169 71),Z5489,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,Z6885,Z2180,Z2180⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z4909 u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z5710,Z1392,Z1392⟩,⟨(R u109 Z2334 109),(R Z7073 u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3519⟩,⟨⟨(R u109 Z641 109),(R Z5106 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1714,Z5869,Z1714,Z1714⟩,⟨(R u116 Z2587 116),Z7489,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3729⟩,⟨⟨(R Z916 u84 84),Z5270,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6750,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,Z7827,Z2825,Z2825⟩,(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z5279,Z926,Z926⟩,⟨Z1969,Z6758,Z1969,Z1969⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4554,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z5502 u63 63) u127 127),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2188,Z6891,Z2188,Z2188⟩,Z3318⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1403,Z5722,Z1403,Z1403⟩,⟨(R (R u109 Z2345 109) u125 125),Z7088,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3528⟩,⟨⟨Z654,(R (R Z5129 u84 84) u100 100),Z654,Z654⟩,⟨Z1729,Z5962,Z1729,Z1729⟩,⟨(R u116 Z2602 116),Z7500,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4252 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z992 u24 24) u52 52),Z5325,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u7 Z1996 7),Z6794,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 (R u88 Z2917 88) 116)⟩,⟨⟨Z292,Z4596,Z292,Z292⟩,⟨(R u121 Z1274 121),Z5548,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z6924,Z2224,Z2224⟩,Z3359⟩,⟨⟨(R u76 Z478 76),(R Z5000 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1447,Z5759,Z1447,Z1447⟩,⟨(R (R Z2426 u15 15) u63 63),Z7219,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3589⟩,⟨⟨(R u71 Z751 71),(R Z5153 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,⟨Z2652,Z7569,Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4419 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R (R Z5389 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u40 Z2049 40),Z6820,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4670 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1337 u94 94),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2245,Z6959,Z2245,Z2245⟩,Z3425⟩,⟨⟨(R u76 Z529 76),(R (R Z5041 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1576 u15 15) u32 32) u63 63),(R (R Z5785 u63 63) u127 127),(R (R (R Z1576 u15 15) u32 32) u63 63),(R (R (R Z1576 u15 15) u32 32) u63 63)⟩,⟨(R u64 (R u40 Z2474 40) 64),(R Z7303 u80 80),(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3649⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z6602,Z1822,Z1822⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7615,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5458,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6860,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4720 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1378,Z1378⟩,⟨(R u76 Z2278 76),Z7055,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3475⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5081 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),(R Z7411 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩,⟨⟨Z897,(R Z5249 u100 100),Z897,Z897⟩,⟨Z1903,Z6732,Z1903,Z1903⟩,⟨(R u126 Z2800 126),Z7753,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,Z5295,Z942,Z942⟩,⟨(R Z1974 u104 104),Z6766,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2863⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4566,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z5521 u100 100),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2198,Z6895,Z2198,Z2198⟩,Z3322⟩,⟨⟨Z436,(R (R Z4936 u63 63) u127 127),Z436,Z436⟩,⟨(R (R Z1419 u12 12) u32 32),Z5739,(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7114,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3534⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5136 u84 84) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1744,Z5998,Z1744,Z1744⟩,⟨(R Z2634 u52 52),Z7524,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4310 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5352 u100 100),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z6800,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z296,Z4614,Z296,Z296⟩,⟨(R u121 Z1280 121),Z5557,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z6933 u80 80),Z2233,Z2233⟩,Z3376⟩,⟨⟨(R u76 Z482 76),Z5012,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5770,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u109 Z2438 109),Z7249,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3610⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5158 u84 84),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1790,Z6362,Z1790,Z1790⟩,⟨Z2658,Z7589,Z2658,Z2658⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4474 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5407 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 Z2055 40),Z6828,(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z326 71),Z4682,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1346,(R Z5668 u100 100),Z1346,Z1346⟩,⟨Z2253,Z6976,Z2253,Z2253⟩,Z3441⟩,⟨⟨(R u76 Z574 76),(R (R Z5050 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 Z1582 96),Z5796,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7320,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3670⟩,⟨⟨Z859,Z5197,Z859,Z859⟩,⟨(R u40 Z1829 40),Z6713,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7644,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4519,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z5470,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6866,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4728 u63 63) u127 127),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1385,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1385,Z1385⟩,⟨(R u76 Z2287 76),Z7060,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3498⟩,⟨⟨Z599,(R Z5092 u84 84),Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),(R Z7419 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨Z909,Z5258,Z909,Z909⟩,⟨(R u109 Z1914 109),Z6739,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2809 126),Z7765,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4227,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z5306 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6779 u80 80),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z2874⟩,⟨⟨Z267,Z4580,Z267,Z267⟩,⟨Z1235,(R Z5529 u100 100),Z1235,Z1235⟩,⟨Z2210,Z6903,Z2210,Z2210⟩,Z3327⟩,⟨⟨(R Z461 u12 12),Z4964,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1424,(R (R Z5749 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u126 Z2388 126),Z7145,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3568⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5142 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1757,Z6070,Z1757,Z1757⟩,⟨(R u116 Z2643 116),Z7530,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4334,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1058,(R Z5361 u100 100),Z1058,Z1058⟩,⟨(R Z2024 u104 104),Z6808,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z306 7),Z4651,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5575,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2237,(R Z6938 u80 80),Z2237,Z2237⟩,Z3385⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5022,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5774,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u40 Z2459 40),Z7274,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3632⟩,⟨⟨(R u1 Z817 1),(R Z5172 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,Z6386,Z1808,Z1808⟩,⟨(R u116 Z2694 116),Z7594,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4487 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1106 88),(R (R Z5417 u63 63) u127 127),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u57 Z2099 57),Z6844,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4689 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5673 u100 100),Z1358,Z1358⟩,⟨(R Z2264 u12 12),Z6995,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3449⟩,⟨⟨(R u76 Z581 76),(R (R Z5056 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1605 u127 127),(R (R Z5806 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2512 57),Z7354,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩,⟨⟨Z876,(R (R Z5207 u63 63) u127 127),Z876,Z876⟩,⟨Z1871,Z6717,Z1871,Z1871⟩,⟨Z2758,Z7741,Z2758,Z2758⟩,Z4064⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4539,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5478,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6880,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z392 1),(R Z4904 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R Z5705 u100 100),Z1389,Z1389⟩,⟨(R u109 Z2326 109),(R Z7069 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3509⟩,⟨⟨(R u109 Z629 109),(R Z5100 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1706,(R (R Z5862 u63 63) u127 127),Z1706,Z1706⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7454 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3725⟩,⟨⟨(R Z913 u84 84),Z5266,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1928 40),Z6744,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2816 126),Z7800,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4246,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R (R Z5311 u63 63) u127 127),Z972,Z972⟩,⟨(R u7 Z1990 7),(R Z6785 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2878⟩,⟨⟨Z286,(R (R Z4587 u63 63) u127 127),Z286,Z286⟩,⟨(R u121 Z1265 121),Z5539,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,Z6919,Z2220,Z2220⟩,Z3352⟩,⟨⟨(R u76 Z469 76),Z4976,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5754,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u126 Z2394 126),Z7203,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3581⟩,⟨⟨(R u71 Z745 71),(R Z5148 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),Z6134,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2647 116),Z7548,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4362,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R (R Z5372 u63 63) u127 127),Z1072,Z1072⟩,⟨(R u40 Z2042 40),Z6814,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4660,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1316,(R (R Z5585 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2241,Z6947,Z2241,Z2241⟩,Z3413⟩,⟨⟨(R u76 Z522 76),(R (R Z5028 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1499 u125 125),Z5779,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u64 Z2464 64),(R Z7297 u80 80),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3642⟩,⟨⟨(R u65 Z843 65),(R Z5179 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),Z6462,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7608,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3864⟩⟩,⟨⟨⟨Z87,(R Z4494 u100 100),Z87,Z87⟩,⟨(R u88 Z1118 88),(R Z5447 u100 100),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6849,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z334,Z4711,Z334,Z334⟩,⟨Z1372,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1372,Z1372⟩,⟨Z2271,Z7015,Z2271,Z2271⟩,Z3469⟩,⟨⟨(R u76 Z588 76),(R Z5066 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),(R (R Z5816 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z7399 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩,⟨⟨Z882,Z5229,Z882,Z882⟩,⟨(R Z1897 u45 45),Z6723,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2767 u125 125),Z7747,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4094⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4547,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1171 71),Z5492,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,(R Z6886 u80 80),Z2183,Z2183⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u65 Z418 65),(R Z4912 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z5713,Z1393,Z1393⟩,⟨(R u109 Z2336 109),(R Z7074 u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3521⟩,⟨⟨(R u109 Z644 109),(R Z5113 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1717,(R (R Z5870 u63 63) u127 127),Z1717,Z1717⟩,⟨(R u116 Z2589 116),Z7491,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3732⟩,⟨⟨Z917,Z5271,Z917,Z917⟩,⟨Z1957,Z6751,Z1957,Z1957⟩,Z2826,(R Z4170 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28524 ok28524)
