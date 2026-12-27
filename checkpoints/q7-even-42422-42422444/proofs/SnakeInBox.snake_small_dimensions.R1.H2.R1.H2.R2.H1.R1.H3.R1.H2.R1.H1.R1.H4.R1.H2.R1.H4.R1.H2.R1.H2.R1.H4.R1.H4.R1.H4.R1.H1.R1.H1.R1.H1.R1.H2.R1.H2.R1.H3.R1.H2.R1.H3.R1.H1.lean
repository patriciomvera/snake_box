import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s43109 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375473) (lf 7231871349203642138632) (lf 155653)) (node (lf 123708011454617) (lf 8456585227) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 8412553067204515938358) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1130491476795719692) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 79791760605869320014209030) (lf 116557561364520) (lf 6125057704176870785044) (lf 79791760605869320014209030)) (node (lf 58827831861283) (lf 1026904285038542872) (lf 58827831861283) (lf 58827831861283)) (node (lf 936859236700815496) (lf 918836584605384762) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023669) (lf 1130507970409906202) (lf 2023669) (lf 2023669))) (node (node (lf 14026940553) (lf 8456142859) (lf 936849888300892192) (lf 14026940553)) (node (lf 12886352016) (lf 1008918473160097832) (lf 12886352016) (lf 12886352016)) (node (lf 5436465225) (lf 8265096218100487585864) (lf 5436465225) (lf 5436465225)) (node (lf 3227907) (lf 1130517867088445482) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 105560230330379) (lf 7453340386469849055280) (lf 1269787)) (node (lf 1581245) (lf 954857685043019820) (lf 1581245) (lf 1581245)) (node (lf 745549) (lf 1035951066443415642) (lf 745549) (lf 745549)) (node (lf 3211569) (lf 1103512764549021776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3416479) (lf 7305703361494888349704) (lf 1204359)) (node (lf 1351717) (lf 774702702281457688) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 8412616117599299239990) (lf 125907571875973) (lf 125907571875973)) (node (lf 827433) (lf 1130517865075179532) (lf 827433) (lf 827433))) (node (node (lf 1663115) (lf 136348770959400) (lf 6272631657866327261206) (lf 1663115)) (node (lf 11068262641749675245580) (lf 94566456066088) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 927853687049044106) (lf 1008908578226700346) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 1130507970812559392) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 100062672109575) (lf 828759099465662500) (lf 1220629)) (node (lf 34638307581975) (lf 8456454184) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229187940496) (lf 9150611991234194735176) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195149) (lf 1130525564072607792) (lf 3195149) (lf 3195149))) (node (node (lf 12684894357) (lf 112159246467148) (lf 108863999901766) (lf 12684894357)) (node (lf 96114251522628260181950494) (lf 1035922479409578028) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 1026943868799320160) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 630578720528236552) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 837753102634795032) (lf 7453367386077380771848) (lf 2483134469)) (node (lf 1026915284114751620) (lf 819738702179123224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512067) (lf 1026920777310224438) (lf 13490512067) (lf 13490512067)) (node (lf 130307430383788) (lf 1103489670777962516) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 253959) (lf 94564040146955) (lf 8191246163922941165590) (lf 253959)) (node (lf 6936768500368374268044) (lf 954863182198259752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 918839883140268096) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 138001058660388) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 102263641817146) (lf 828759099599880230) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 864785690750517292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134154714382484) (lf 1117004865827717196) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227927) (lf 1103490773108179006) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 126452897726554) (lf 8781560015069509140550) (lf 6375596055)) (node (lf 106115691421881) (lf 1035937872303685684) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589553824) (lf 1130484879457419272) (lf 140752589553824) (lf 140752589553824)) (node (lf 3260743) (lf 7674521149379438624776) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 94560953106439) (lf 828753600296828940) (lf 73735)) (node (lf 1035927981061849222) (lf 900803495471939608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 1116992771602710582) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040902862) (lf 138001058545686) (lf 16040902862) (lf 16040902862))) (node (node (lf 1140957193) (lf 100064618266676) (lf 7674611231267590848538) (lf 1140957193)) (node (lf 1450033) (lf 105559156588584) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 1008911876761583680) (lf 6375989319) (lf 6375989319)) (node (lf 1941693) (lf 138001058676774) (lf 1941693) (lf 1941693))) (node (node (lf 48930482233353) (lf 102263910547514) (lf 8781559997477323096102) (lf 48930482233353)) (node (lf 1414164371814629418) (lf 8412553061706957799468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48933972287513) (lf 116555346821204) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162407) (lf 1103496271203270726) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293657) (lf 123154631475296) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595480224) (lf 8456454196) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008066820260036) (lf 1103489669972656136) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277151) (lf 720650713075810312) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548871) (lf 3359091) (lf 747672310840082440) (lf 548871)) (node (lf 2885984291) (lf 136348771008632) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 837769594705231926) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1130496974353940492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379382255801213173892) (lf 123154631229480) (lf 891813891221798932) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 83571340296216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 954865381624414266) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 1130517866014703642) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 837769590141796363) (lf 891800693055733792) (lf 1204243)) (node (lf 3959873587) (lf 116554273030184) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 1008916274136957000) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 134702523875376) (lf 3318163) (lf 3318163))) (node (node (lf 10404224882845061103626) (lf 1116998270033264704) (lf 882802289893998640) (lf 10404224882845061103626)) (node (lf 35738356244527) (lf 1026915279752085548) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 125351439925338) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 1130534363252768862) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3441023) (lf 882806691161735176) (lf 1335435)) (node (lf 55528357437477) (lf 8412490000317058220056) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 900819989488533558) (lf 125908377182341) (lf 125908377182341)) (node (lf 991305) (lf 1130485979774369812) (lf 991305) (lf 991305))) (node (node (lf 81000834017446539126980612) (lf 94561490010123) (lf 7305658333195195957270) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 112155286732840) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 9150620990736868098106) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 1103492970118201376) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876947) (lf 1116992772206690358) (lf 8781442902787499622436) (lf 10268876947)) (node (lf 101717107957911) (lf 1117015860944044072) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 1035937873914544200) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 138001461477438) (lf 3326221) (lf 3326221))) (node (node (lf 103364831690892) (lf 1035940073810214988) (lf 130854232637528) (lf 103364831690892)) (node (lf 864796144299327646) (lf 94566456573996) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690018385) (lf 1117015861346893920) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 828743704423596040) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 900803497418096664) (lf 7674737322161552801800) (lf 4630814725)) (node (lf 30239724216359) (lf 8264979098121896673304) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503794375) (lf 100064014581814) (lf 15503794375) (lf 15503794375)) (node (lf 7449960527) (lf 1130517865612050452) (lf 7449960527) (lf 7449960527))) (node (node (lf 81605370723245044590002182) (lf 1026915282100977708) (lf 7453205266386399789082) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 100062672109608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 954868680159297600) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058410315284664) (lf 1103490771363348516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282224791) (lf 1008908580441292858) (lf 855785095410728998) (lf 12282224791)) (node (lf 106115288719513) (lf 94566456131628) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577716423) (lf 9150593979034708475980) (lf 16577716423) (lf 16577716423)) (node (lf 3162395) (lf 134702925807678) (lf 3162395) (lf 3162395))) (node (node (lf 12819112095) (lf 136347495645195) (lf 999913472794493008) (lf 12819112095)) (node (lf 106115691323553) (lf 1008918473160097844) (lf 106115691323553) (lf 106115691323553)) (node (lf 106993846205060452603936802) (lf 1103469878763061256) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3195211) (lf 6125012661583527231496) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 9328558120) (lf 7305703363693911605260) (lf 1122439)) (node (lf 26940786663433) (lf 8486421091800106762264) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 8265006138411358617658) (lf 48933166948361) (lf 48933166948361)) (node (lf 909393) (lf 1130512368188047382) (lf 909393) (lf 909393))) (node (node (lf 2214731785) (lf 105562444922932) (lf 7453340374375221149722) (lf 2214731785)) (node (lf 26941055115281) (lf 1116998268757737512) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448519) (lf 1116998268758081600) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884563640414) (lf 1130514568285077542) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88520954929289) (lf 954868679756480523) (lf 7674638261661448142890) (lf 88520954929289)) (node (lf 105016045559963) (lf 864785692495446060) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769369) (lf 8486511196778003169364) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309863) (lf 1103503967784779846) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516225552) (lf 1117018059967332363) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 1035953265466703924) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 1103492968507588616) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3514795) (lf 828752500516749320) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 7010528434717234380808) (lf 548899)) (node (lf 12013838499) (lf 954846689523728408) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 8265006136212335362102) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040425) (lf 138001058463756) (lf 6913040425) (lf 6913040425))) (node (node (lf 1138699) (lf 126450682626059) (lf 891794095985967124) (lf 1138699)) (node (lf 102266125508746) (lf 900814488306286632) (lf 102266125508746) (lf 102266125508746)) (node (lf 58829979639883) (lf 1008908577555562554) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 1103472079396962336) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 900819990092513334) (lf 7010510435711887654948) (lf 5570224147)) (node (lf 12550824099) (lf 116555346772008) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 109959619231816) (lf 123709085556937) (lf 123709085556937)) (node (lf 3482023) (lf 1103490772168654896) (lf 3482023) (lf 3482023))) (node (node (lf 12550660251) (lf 918844284475113544) (lf 936845485422542896) (lf 12550660251)) (node (lf 69823350956087) (lf 94566456442924) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451359) (lf 1117019159478976602) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 6124949611188743929864) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 94567060045835) (lf 101164197281800) (lf 1597603)) (node (lf 55528894275589) (lf 83568923934744) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 918834386655871030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 1130493676355878932) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 13758472325) (lf 837764097751072812) (lf 891813891356016662) (lf 13758472325)) (node (lf 130304007577771) (lf 125351036878888) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 1116994970625966138) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 137999447425056) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235077) (lf 100064014286859) (lf 1071946878650351652) (lf 117108257235077)) (node (lf 101717107859607) (lf 125352782102568) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385299) (lf 954875277229064268) (lf 5973385299) (lf 5973385299)) (node (lf 3260687) (lf 138002266783818) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 116557561413716) (lf 8781541996272953114686) (lf 2214846491)) (node (lf 105015844192414) (lf 100062672109620) (lf 105015844192414) (lf 105015844192414)) (node (lf 141302345490641) (lf 1117018059967381604) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 6051207670890045292552) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 83572212580376) (lf 909801897425715208) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 7379562404179991855128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1008906380545622070) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1130488178931875862) (lf 8523735087) (lf 8523735087))) (node (node (lf 1695889) (lf 94565113888779) (lf 828753601236353050) (lf 1695889)) (node (lf 4228259887) (lf 102260621656104) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 9150539929242110165056) (lf 1695823) (lf 1695823)) (node (lf 2105595) (lf 1103496268921569316) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 102263641948218) (lf 7305766428382346068006) (lf 13745439023113)) (node (lf 105565532897432) (lf 8486322023603420708908) (lf 105565532897432) (lf 105565532897432)) (node (lf 135254830104726) (lf 9150621000632472748108) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293467) (lf 1130512371275055172) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 1026943869403299936) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 116554273030196) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 1130494775062216712) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 7305604282303086018568) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 105562176487464) (lf 7453340366678639755276) (lf 1122313)) (node (lf 3288670245) (lf 9150539907251877609496) (lf 3288670245) (lf 3288670245)) (node (lf 5436416009) (lf 7527172404258653405242) (lf 5436416009) (lf 5436416009)) (node (lf 202317522141232) (lf 1130525562327777302) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 5436088337) (lf 9328869428) (lf 7305649331493499338784) (lf 5436088337)) (node (lf 35737416572945) (lf 109957203165224) (lf 35737416572945) (lf 35737416572945)) (node (lf 14966972619) (lf 918844281186779208) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 1130525563401519142) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349909) (lf 105562445135936) (lf 999900283755282474) (lf 101715631349909)) (node (lf 9224227824150620029082) (lf 7527172396562072010796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087627) (lf 9150611997831264501844) (lf 6376087627) (lf 6376087627)) (node (lf 3260715) (lf 1130517869235929162) (lf 3260715) (lf 3260715))) (node (node (lf 15100813471) (lf 1117019160485757030) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 1117019159478976564) (lf 13624713411) (lf 13624713411)) (node (lf 6912794663) (lf 134699301928968) (lf 6912794663) (lf 6912794663)) (node (lf 3457381) (lf 7674584199774221926408) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 8191120055436793167880) (lf 1204357)) (node (lf 15235080355) (lf 1035911484024356888) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 7527172402059630149686) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121016393) (lf 1130512367516958732) (lf 8121016393) (lf 8121016393))) (node (node (lf 614411) (lf 7113867275) (lf 8191048005539336503318) (lf 614411)) (node (lf 26941055131685) (lf 1026915279751708712) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385855918090) (lf 1116994970223067194) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 1103478676466827296) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 100064886997046) (lf 6494019616045590200356) (lf 14161191059)) (node (lf 169328347856916) (lf 125351037190184) (lf 169328347856916) (lf 169328347856916)) (node (lf 8265082710607389065360) (lf 9150593976835685220424) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227913) (lf 1103496269726875696) (lf 3227913) (lf 3227913))) (node (node (lf 10805797005) (lf 1035937874518523976) (lf 909831590682116158) (lf 10805797005)) (node (lf 69823216705567) (lf 8486529189186280128556) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357382577569822) (lf 136347898544218) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359035) (lf 7010393326728413020168) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 774702707851493400) (lf 855758701897170952) (lf 1409359877)) (node (lf 94569074278532) (lf 83569997676568) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217785703672605851654) (lf 8265096208204882935862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630361895557480490) (lf 1130500273425743892) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385041) (lf 864785690750451723) (lf 8191210135125922136086) (lf 385041)) (node (lf 130304007577765) (lf 8456142888) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 8265042170506912530496) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712130743) (lf 1130496975964553252) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 864793387331960843) (lf 7305676356389798494246) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 136347495776296) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 1008918473160212556) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 16845832280) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 1117009265149542484) (lf 7674737355146901635140) (lf 2080595991)) (node (lf 175926223028256) (lf 105560230330420) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668560) (lf 136347898544234) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227973) (lf 828744803935240200) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 83569997447175) (lf 6272586616372495335436) (lf 11074183301)) (node (lf 100066766635142) (lf 7527172385566955733016) (lf 100066766635142) (lf 100066766635142)) (node (lf 48933703852103) (lf 9150620988537844842550) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291535) (lf 1130494776001740822) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 1116987274916986924) (lf 8191102050933888303130) (lf 1695879)) (node (lf 7449468971) (lf 102261695397928) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 1116998268757950528) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 1130525563267301412) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346057) (lf 1116994970222805003) (lf 7674737338654227218470) (lf 48929945346057)) (node (lf 1116998273120780440) (lf 7379535393577343860780) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287332425) (lf 1117004866230616140) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 1130525565414785092) (lf 3244321) (lf 3244321))) (node (node (lf 8191210140627843104918) (lf 1117015861950873696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 123151745499188) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778560549) (lf 134702523547656) (lf 6778560549) (lf 6778560549)) (node (lf 3178841) (lf 6493974564656153624584) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79790579942186610048679940) (lf 109960491499560) (lf 828744804740546580) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 83571340165144) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614601) (lf 8486403096093294919738) (lf 114912455614601) (lf 114912455614601)) (node (lf 811091) (lf 1130494776270176282) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 9329000500) (lf 7305703374689027883040) (lf 11879456909)) (node (lf 105564995944592) (lf 109958276907048) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040845519) (lf 918844282260521032) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 1130507971483648042) (lf 3162371) (lf 3162371))) (node (node (lf 720660063086346376) (lf 1035933476472012864) (lf 8781541985277836836906) (lf 720660063086346376)) (node (lf 12953559227) (lf 9150485875051465343020) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 1117009263874359380) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 1103512764146368586) (lf 3440941) (lf 3440941))) (node (node (lf 15100813465) (lf 136348502524010) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 7379535399074901999670) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 1130534357481406472) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 6272640657369000624136) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 7305658325498614562824) (lf 286725)) (node (lf 8265006124671624741008) (lf 9329164394) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 42336097181763) (lf 8486340043499488362550) (lf 42336097181763) (lf 42336097181763)) (node (lf 1071983720075411622) (lf 1103472078054785036) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 110511187370117) (lf 9328869416) (lf 6493992585651732906004) (lf 110511187370117)) (node (lf 90067113590792198824411146) (lf 9150611964845915668504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514207752328) (lf 8486421110491804434490) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056437) (lf 1130511268944838682) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 9329164340) (lf 101165807894560) (lf 11879587985)) (node (lf 1466419) (lf 1035940071326973992) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 8412670170690432434248) (lf 5436448841) (lf 5436448841)) (node (lf 3252619) (lf 138000118513706) (lf 3252619) (lf 3252619))) (node (node (lf 50029859659795) (lf 105562445267008) (lf 855780692129726512) (lf 50029859659795)) (node (lf 1548461) (lf 8265096202707324796972) (lf 1548461) (lf 1548461)) (node (lf 794709) (lf 123152416637018) (lf 794709) (lf 794709)) (node (lf 3260721) (lf 1130534362313244752) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335431) (lf 3359103) (lf 7674638242969750470664) (lf 1335431)) (node (lf 29139809902627) (lf 6862963498122637312024) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377247941) (lf 8486403093894271664182) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121000009) (lf 1130525561656688652) (lf 8121000009) (lf 8121000009))) (node (node (lf 1155085) (lf 8456044555) (lf 6493992586751244533782) (lf 1155085)) (node (lf 1351106279510458404) (lf 100059182432296) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 113263389532298) (lf 9150593969139103825978) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007269) (lf 1130511269347491872) (lf 2007269) (lf 2007269))) (node (node (lf 46732801155093) (lf 100064618692662) (lf 7010555471708161441828) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 1026943867054456872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 1026930674659786824) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 1103512762401538096) (lf 3244301) (lf 3244301))) (node (node (lf 12684894349) (lf 112159514902604) (lf 999907981276201030) (lf 12684894349)) (node (lf 106115691405495) (lf 9150620983040286703660) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510338137) (lf 9150621011627589025888) (lf 6510338137) (lf 6510338137)) (node (lf 3211583) (lf 6051198663690790535176) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630618117) (lf 837753097467133963) (lf 882780299661443080) (lf 4630618117)) (node (lf 125355869642884) (lf 7379535382582227583000) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007083520195) (lf 1035927976699183158) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 1103490770289606676) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 94567328858156) (lf 936831191771381782) (lf 385055)) (node (lf 8707709976289488486564) (lf 100061598367784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 8265060184905422045248) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147481) (lf 1103486373316771876) (lf 8121147481) (lf 8121147481))) (node (node (lf 10671562903) (lf 102260621656075) (lf 7010555472807673069606) (lf 10671562903)) (node (lf 9076626847213796245654) (lf 1008900880973856812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967005383) (lf 112158642487372) (lf 14967005383) (lf 14967005383)) (node (lf 3277079) (lf 1130512370872401982) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 126453166162010) (lf 936857580050448454) (lf 6375858207)) (node (lf 106115691421857) (lf 109958276907060) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 1103464381204840456) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 675614716802023432) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 94567060045864) (lf 7305658327697637818380) (lf 188423)) (node (lf 26940786663461) (lf 9150485864056349065240) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528713) (lf 7379562422871689527354) (lf 4899528713) (lf 4899528713)) (node (lf 1958094) (lf 1130507970141470742) (lf 1958094) (lf 1958094))) (node (node (lf 2214731789) (lf 102258474123275) (lf 8191120065332397817882) (lf 2214731789)) (node (lf 26941189365801) (lf 1026926274868150312) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 1008911878103760960) (lf 7449731143) (lf 7449731143)) (node (lf 1153058959936815292) (lf 1130507971215212582) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 88520954929301) (lf 900825487919087680) (lf 7010555475006696325162) (lf 88520954929301)) (node (lf 1414164371814629402) (lf 837764095804915756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865689) (lf 1117009263874228308) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211559) (lf 1130517868967493702) (lf 3211559) (lf 3211559))) (node (node (lf 10625612834976808763408) (lf 1035953267949748324) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602264933327044768) (lf 1026943867054456884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008066820260004) (lf 1130511267736879112) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293535) (lf 6125057697579801018376) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 8191102041038283653128) (lf 286731)) (node (lf 2886000675) (lf 774702701744554008) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 7379562420672666271798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1103478675124649996) (lf 843877) (lf 843877))) (node (node (lf 900799099506311300) (lf 125353386082344) (lf 101165002588180) (lf 900799099506311300)) (node (lf 102815948431523) (lf 819749693805658152) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081294923) (lf 8265096210403906191418) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056439) (lf 137999044771866) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 6272640672762163413028) (lf 1543675923)) (node (lf 12550856883) (lf 1008922871206674472) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 1026930672914874440) (lf 114912858317001) (lf 114912858317001)) (node (lf 3350935) (lf 138001058758704) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033136959498) (lf 105562176995392) (lf 7674737344151785357360) (lf 10404368998033136959498)) (node (lf 35738356244511) (lf 1035922479141044268) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034767) (lf 1117018059967332442) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424565) (lf 5534653800828964536328) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3473791) (lf 891813890416492552) (lf 1597579)) (node (lf 29139809902597) (lf 774702705905336344) (lf 29139809902597) (lf 29139809902597)) (node (lf 7822338331541218279556) (lf 918834385582129206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 991273) (lf 1130488178797658132) (lf 991273) (lf 991273))) (node (node (lf 9887797121270329483274) (lf 94567328546860) (lf 747680007421476886) (lf 9887797121270329483274)) (node (lf 97318390292645) (lf 116553870114856) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1035930177333149754) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 1130514567882424352) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235091) (lf 1116992771199516683) (lf 101166076330020) (lf 117108257235091)) (node (lf 105015777091751) (lf 1035953265466703912) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 1117002666804592712) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 134703329247300) (lf 3162383) (lf 3162383))) (node (node (lf 103364428988556) (lf 1117004866834595916) (lf 7674737351848366751806) (lf 103364428988556)) (node (lf 105565935583414) (lf 1116987274044571692) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690018337) (lf 1035953265735155812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 7305577260705321746440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 900803497686532120) (lf 891787498916200456) (lf 9463472261)) (node (lf 56628540153895) (lf 8412553050711841521688) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503777987) (lf 8412724203990356328502) (lf 15503777987) (lf 15503777987)) (node (lf 7449960495) (lf 137998642118676) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187979) (lf 1026915282369413164) (lf 6272631660065350516762) (lf 1187979)) (node (lf 8707709976289488437388) (lf 100064014286888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 8265096213702441074752) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905708437688) (lf 1130512369127571492) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6715326495144419672198) (lf 1026922978950807610) (lf 891813892429758502) (lf 6715326495144419672198)) (node (lf 136902151184567) (lf 7379517379178834346028) (lf 136902151184567) (lf 136902151184567)) (node (lf 14966907031) (lf 1008918475173527628) (lf 14966907031) (lf 14966907031)) (node (lf 3195163) (lf 138001460691006) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 136348770959450) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744801) (lf 1035940071326974004) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 1130491476527284232) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 6272586614173472079880) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 100064886702120) (lf 855785093665898508) (lf 1237127)) (node (lf 3288670247) (lf 9150503878454858579992) (lf 3288670247) (lf 3288670247)) (node (lf 4899512329) (lf 864793390150582330) (lf 4899512329) (lf 4899512329)) (node (lf 909361) (lf 1130514567211335702) (lf 909361) (lf 909361))) (node (node (lf 3288473609) (lf 109960223064116) (lf 8191210137324945391642) (lf 3288473609)) (node (lf 3288703017) (lf 105561572507688) (lf 3288703017) (lf 3288703017)) (node (lf 14966989007) (lf 105561572851776) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884563640382) (lf 1130517866820010022) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 101715631349911) (lf 954868683447631936) (lf 855785095679164458) (lf 101715631349911)) (node (lf 105015911276699) (lf 8412580083304722071596) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426767385) (lf 1008922871877861460) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162411) (lf 1130525565549002822) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972919787536) (lf 1117018061242564708) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 1117018059967332404) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1130514566271811592) (lf 1892455) (lf 1892455)) (node (lf 3228003) (lf 7010501413119470108680) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 7305676339897124077576) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 83568923836440) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 864791191127326774) (lf 117111747289283) (lf 117111747289283)) (node (lf 991335) (lf 1130507969470382092) (lf 991335) (lf 991335))) (node (node (lf 106507) (lf 126453166161960) (lf 8191246162823429537812) (lf 106507)) (node (lf 837764100167843978) (lf 954857684640038952) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 58829979607107) (lf 1026922976333479994) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 1130493677161185312) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 900819990360948790) (lf 7674593222366639472676) (lf 10134659219)) (node (lf 12550824083) (lf 1117009263874179112) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 8412724213885960978504) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 1130512369932877872) (lf 3383707) (lf 3383707))) (node (node (lf 12550627475) (lf 954873081225707592) (lf 999895880608448560) (lf 12550627475)) (node (lf 34638576148527) (lf 8412724198492798189612) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 126452293746778) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 6272523563778688778248) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959367) (lf 999900281473581064) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1008889885857579032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 1130494775867523092) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 13758734477) (lf 837764092583575563) (lf 936849887629803542) (lf 13758734477)) (node (lf 95119232770189) (lf 126450682724392) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 7527172407557188288576) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 1130525562998865952) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 100064887291958) (lf 6494019617145101828134) (lf 14295408773)) (node (lf 135802102669479) (lf 126450951569448) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933445) (lf 8265096220299510841420) (lf 5704933445) (lf 5704933445)) (node (lf 3293455) (lf 134704134553680) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 1008922874092453972) (lf 999903577189843006) (lf 2214846487)) (node (lf 1581121) (lf 1008908577555300404) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 125352782151780) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473729) (lf 6124994647185017716744) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 1008889888475185176) (lf 936823495189987336) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 864774697379168280) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 8486529194683838267446) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 1130491477466808342) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 94567328989228) (lf 7010510430214329516058) (lf 1302667)) (node (lf 7449485359) (lf 1008908577555300392) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 1008911876090445888) (lf 5436465227) (lf 5436465227)) (node (lf 2056429) (lf 1130517866685792292) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346069) (lf 102261695397899) (lf 8191210143922015158310) (lf 48929945346069)) (node (lf 136352328261814) (lf 819749697295401004) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254024700054) (lf 1035940072937799756) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326235) (lf 1130514570298343492) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 1026943869671735392) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 1008922871206674484) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 1130496974085505032) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 693629115311538184) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40134925950981) (lf 105557411561483) (lf 891789697939456012) (lf 40134925950981)) (node (lf 2751766537) (lf 1026904284635807768) (lf 2751766537) (lf 2751766537)) (node (lf 5973286921) (lf 900822186095870010) (lf 5973286921) (lf 5973286921)) (node (lf 974947) (lf 1130534358420930582) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 123154631229492) (lf 6494001599448057430048) (lf 5436219409)) (node (lf 4362477609) (lf 1008916274136809512) (lf 4362477609) (lf 4362477609)) (node (lf 16040714443) (lf 8265060189303468556360) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 1130534359494672422) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715094446217) (lf 1008911876090232843) (lf 8191210146121038413866) (lf 101715094446217)) (node (lf 9224227824150619963546) (lf 900814489514475564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087579) (lf 1035944469642133588) (lf 6376087579) (lf 6376087579)) (node (lf 3309867) (lf 134703731114058) (lf 3309867) (lf 3309867))) (node (node (lf 106113677910169) (lf 1117019160754192486) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 136347495776308) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 137997836812296) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 738665111585325064) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 8781415865796572561416) (lf 1335429)) (node (lf 12013887651) (lf 83569997578264) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 7822320307239519846454) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121016361) (lf 1103492968776024076) (lf 8121016361) (lf 8121016361))) (node (node (lf 1155211) (lf 9329000488) (lf 828750302432985110) (lf 1155211)) (node (lf 26941055131661) (lf 1035922479140667432) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 102263037837370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 1130500274231050272) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 7010528450110397169700) (lf 10403111059)) (node (lf 1387137825643986964) (lf 126450683035688) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 941365585509941392) (lf 1008916276150272072) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260681) (lf 1130517867491098672) (lf 3260681) (lf 3260681))) (node (node (lf 12684894363) (lf 1117002667811340360) (lf 104465953390654) (lf 12684894363)) (node (lf 96111964126363120197550110) (lf 1026915280154820652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 8486529217773582450784) (lf 15101321423) (lf 15101321423)) (node (lf 3391803) (lf 7231754255613330292744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 774702701744422923) (lf 8191210127429340741640) (lf 2483101701)) (node (lf 125355869642914) (lf 1116976278525083672) (lf 125355869642914) (lf 125355869642914)) (node (lf 12027736542807803314182) (lf 954863183674900534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676941) (lf 134702523645972) (lf 15906676941) (lf 15906676941))) (node (node (lf 647185) (lf 864785695783780396) (lf 882787996242837526) (lf 647185)) (node (lf 130304007577741) (lf 837769590141796392) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 8412616123096857378880) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023655) (lf 1103478676735262756) (lf 2023655) (lf 2023655))) (node (node (lf 10256524826167014998022) (lf 864793392365174842) (lf 7453250308979743342630) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 8456585256) (lf 105015642742935) (lf 105015642742935)) (node (lf 134154714497220) (lf 1026932871938129996) (lf 134154714497220) (lf 134154714497220)) (node (lf 3227925) (lf 138003608961118) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 123154362794074) (lf 891820484265033796) (lf 4228112411)) (node (lf 1441187619047604256) (lf 918844280247222324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709957996704) (lf 1103458883646619656) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162439) (lf 7010438362724686807048) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 83569997447179) (lf 7305631306099873546252) (lf 13221666949)) (node (lf 126455045701766) (lf 7822320290746845429784) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436416071) (lf 1035927978309894198) (lf 5436416071) (lf 5436416071)) (node (lf 110621361574202983892762670) (lf 1130496975025029142) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695903) (lf 94567060717612) (lf 6494019610548032061466) (lf 1695903)) (node (lf 4228243495) (lf 1116994970222805032) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 105561572720704) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 1130534359360454692) (lf 2105533) (lf 2105533))) (node (node (lf 18143619751945) (lf 1116994971498381370) (lf 891803991590617126) (lf 18143619751945)) (node (lf 136352328261784) (lf 7527109346167288709164) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769429) (lf 1008922871206723668) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 1130534361507938372) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 1117015860944044043) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 125351037190196) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1603336999258325028) (lf 138001058430984) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 828750301493461000) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 112159246352424) (lf 675621313871790100) (lf 79791760533807327459983364)) (node (lf 58827026571307) (lf 8412724187497681911832) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912455598217) (lf 900822187169611834) (lf 114912455598217) (lf 114912455598217)) (node (lf 811059) (lf 1130496975293464602) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 136348502523956) (lf 8781442900588476366880) (lf 14026940557)) (node (lf 12886352044) (lf 1117002666804314152) (lf 12886352044) (lf 12886352044)) (node (lf 8781650092566125297862) (lf 9150503904843137646664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3187075) (lf 1130511270018580522) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635278484) (lf 1035933476740448320) (lf 909828291610361904) (lf 828750302635278484)) (node (lf 12685107373) (lf 918828888023990316) (lf 12685107373) (lf 12685107373)) (node (lf 12765570287405265141786) (lf 116556689129556) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457325) (lf 1130534361910591562) (lf 3457325) (lf 3457325))) (node (node (lf 12953329809) (lf 136347495776267) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 7527109351664846848054) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 1130484879725854732) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539307) (lf 6494001586253917896712) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 7453232278088559411208) (lf 548869)) (node (lf 1335331) (lf 136348502573176) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 837769593363054646) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108012517094375590) (lf 1130493675819008012) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 110511187435657) (lf 123154362794024) (lf 828753600833699860) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 9150620972045170425880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699792520) (lf 918836585679126586) (lf 114362699792520) (lf 114362699792520)) (node (lf 2007267) (lf 1130512368456482842) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 837769590141796359) (lf 7453340377673756033056) (lf 14027071633)) (node (lf 3691421747) (lf 112157300195368) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 9150539933640156676168) (lf 6510223437) (lf 6510223437)) (node (lf 3285391) (lf 1130525563669954602) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 1116998269764829248) (lf 8191210149419573297200) (lf 50031738740763)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1564735) (lf 1564735)) (node (lf 794701) (lf 1117015860944044122) (lf 794701) (lf 794701)) (node (lf 3309873) (lf 138003608223832) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3383707) (lf 792708307113869320) (lf 1597575)) (node (lf 55528894275619) (lf 7379472332187444281368) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 900819988146356278) (lf 117111747289221) (lf 117111747289221)) (node (lf 8120999977) (lf 1103512759985618956) (lf 8120999977) (lf 8120999977))) (node (node (lf 9887652990688889487364) (lf 9329164328) (lf 738672808166719510) (lf 9887652990688889487364)) (node (lf 1351106279510458380) (lf 105557411659816) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112163810721930) (lf 1008908579568877626) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007253) (lf 1103490771094913056) (lf 2007253) (lf 2007253))) (node (node (lf 10182836929063844724740) (lf 100062672109579) (lf 7305703376888051138596) (lf 10182836929063844724740)) (node (lf 11437512784544503578646) (lf 1035951066443415592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1745107) (lf 1035937872572366920) (lf 1745107) (lf 1745107)) (node (lf 3260685) (lf 1130534360165761072) (lf 3260685) (lf 3260685))) (node (node (lf 87971266199692) (lf 1008918475777507404) (lf 114361558040656) (lf 87971266199692)) (node (lf 106115691405471) (lf 1035922480751755308) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338129) (lf 1117015860944126048) (lf 6510338129) (lf 6510338129)) (node (lf 3244351) (lf 6124985639985762959368) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 837753102903230488) (lf 8781532959386884407304) (lf 2483200005)) (node (lf 1368103) (lf 7527109335172172431384) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 100062672404534) (lf 13893181639) (lf 13893181639)) (node (lf 7449960551) (lf 1130512368053829652) (lf 7449960551) (lf 7449960551))) (node (node (lf 647199) (lf 1008900880973791243) (lf 999881586957287446) (lf 647199)) (node (lf 8707655931444491223180) (lf 1026920777309929512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 8486421113790339317824) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307161176) (lf 1130507971080994852) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12282175639) (lf 102263910252602) (lf 7305703377987562766374) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 94565113954348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005335) (lf 8412724216084984234060) (lf 14967005335) (lf 14967005335)) (node (lf 3293463) (lf 1130514569895690302) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 9329000538) (lf 8191291226307494019142) (lf 10805829787)) (node (lf 106115691389105) (lf 1117002666804314164) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1130485978969063432) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 8191029983444245594120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 94560953106443) (lf 6494019602851450667020) (lf 319495)) (node (lf 22542605918217) (lf 900803496814116888) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 7527136375461634375738) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040902862) (lf 1130511268676403222) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473613) (lf 102263909990452) (lf 909828290133966874) (lf 3288473613)) (node (lf 4362477615) (lf 1035933474257109032) (lf 4362477615) (lf 4362477615)) (node (lf 7449862223) (lf 8486529200181396406336) (lf 7449862223) (lf 7449862223)) (node (lf 69826975096895) (lf 1130511269750145062) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 84122774184073) (lf 918839886428602432) (lf 7305703380186586021930) (lf 84122774184073)) (node (lf 1414164371814563866) (lf 837764097147093036) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526963769417) (lf 116556688998484) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 134703462678598) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884619280) (lf 125353654567012) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9445602263833815416992) (lf 123152416636980) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099004218327990436) (lf 1103490769484300296) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 6272631650169745866760) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 8781397851398063046664) (lf 286739)) (node (lf 11208532131) (lf 83566373699608) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 7527136373262611120182) (lf 112713432342723) (lf 112713432342723)) (node (lf 8121016421) (lf 1130500272888872972) (lf 8121016421) (lf 8121016421))) (node (node (lf 900803497552822404) (lf 125353654517800) (lf 7305793440084505690132) (lf 900803497552822404)) (node (lf 837764100167843978) (lf 837764092583575592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 50032947060803) (lf 954865382698156090) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 1130525562596212762) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 864791188308672523) (lf 6494001601647080685604) (lf 1812111379)) (node (lf 12282388643) (lf 1026937269984591912) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 1035937872303833160) (lf 123709085573325) (lf 123709085573325)) (node (lf 3416479) (lf 1130507971886301232) (lf 3416479) (lf 3416479))) (node (node (lf 10404369013426501148682) (lf 105561572507659) (lf 891809489148756016) (lf 10404369013426501148682)) (node (lf 69823350956091) (lf 94565114265644) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 125352782102618) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 5903588682303826657288) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3539327) (lf 909828288926007304) (lf 1335443)) (node (lf 55528894308389) (lf 900803493190074392) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 598057) (lf 1130491477332590612) (lf 598057) (lf 598057))) (node (node (lf 11611021453) (lf 819749693805658123) (lf 792716003695263766) (lf 11611021453)) (node (lf 103915728511147) (lf 6040223784) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436448843) (lf 1116994970223198266) (lf 5436448843) (lf 5436448843)) (node (lf 8121147447) (lf 1130517866417356832) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 1116992772475125814) (lf 891802892078989348) (lf 14295408787)) (node (lf 105015777091735) (lf 125351439925288) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 109959619362888) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 134703463465030) (lf 3211535) (lf 3211535))) (node (node (lf 103364831641740) (lf 1117004865827602443) (lf 891817185730150462) (lf 103364831641740)) (node (lf 105565935583390) (lf 900819985864507444) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332689952801) (lf 9150621013826612281444) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 666607517547266056) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 918817895927611416) (lf 8191246156226359771144) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 837753100688637976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503843527) (lf 1008906379203444790) (lf 15503843527) (lf 15503843527)) (node (lf 8523735143) (lf 1130525562193559572) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187975) (lf 1035922481624170540) (lf 6493992588950267789338) (lf 1187975)) (node (lf 3288719403) (lf 864793387331960872) (lf 3288719403) (lf 3288719403)) (node (lf 1062962225558880396) (lf 8412670166292385923136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140754200461496) (lf 1103492970386636836) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1253401) (lf 1035930178205564986) (lf 909828290939273254) (lf 1253401)) (node (lf 136901614297241) (lf 819749696221659180) (lf 136901614297241) (lf 136901614297241)) (node (lf 135254830104774) (lf 8486529206778466173004) (lf 135254830104774) (lf 135254830104774)) (node (lf 3244315) (lf 1130525565012131902) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 9060728922) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 112157300195380) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 1103472077786349576) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 828747002958528520) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1368199) (lf 102258474024971) (lf 891813890684928012) (lf 1368199)) (node (lf 2751782921) (lf 954846689926742040) (lf 2751782921) (lf 2751782921)) (node (lf 5973352521) (lf 9150449853951027707962) (lf 5973352521) (lf 5973352521)) (node (lf 7449747505) (lf 1130517865746268182) (lf 7449747505) (lf 7449747505))) (node (node (lf 5435957257) (lf 109960491499572) (lf 6125057710773940551712) (lf 5435957257)) (node (lf 35737416605713) (lf 918844280247222312) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 1116998269160849472) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563509310) (lf 134701315194918) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101715094462601) (lf 105559156588551) (lf 909828291207708714) (lf 101715094462601)) (node (lf 105015911211163) (lf 864785693569187884) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987481672) (lf 9150593983432754987092) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195179) (lf 1130534361642156102) (lf 3195179) (lf 3195179))) (node (node (lf 10805829785) (lf 125353654730852) (lf 10805829785) (lf 10805829785)) (node (lf 5033746499) (lf 125352782102580) (lf 5033746499) (lf 5033746499)) (node (lf 7449927751) (lf 1103496267042521096) (lf 7449927751) (lf 7449927751)) (node (lf 3391845) (lf 7305649318299359805448) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 7453250292487068925960) (lf 1106053)) (node (lf 11476983971) (lf 1008889885857480728) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 9150449851752004452406) (lf 125907840311491) (lf 125907840311491)) (node (lf 843849) (lf 1130511268005314572) (lf 843849) (lf 843849))) (node (node (lf 221195) (lf 7113867271) (lf 7010456384819777716246) (lf 221195)) (node (lf 102266058326154) (lf 94564040146984) (lf 102266058326154) (lf 102266058326154)) (node (lf 99739700883462732043010058) (lf 1035930175722438714) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 1130494776672829472) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 8191102056431446442020) (lf 10403094675)) (node (lf 837769598262853778) (lf 116556688949288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085524113) (lf 8486511190180933402696) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178761) (lf 1103492971191943216) (lf 3178761) (lf 3178761))) (node (node (lf 837756402512576650) (lf 1008916276754251848) (lf 8781650074967428808752) (lf 837756402512576650)) (node (lf 69823216705591) (lf 1008900881645305900) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 136347495776346) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408183) (lf 6493884492663606050824) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 83571943735320) (lf 7305766411889671651336) (lf 1089541)) (node (lf 125905692565667) (lf 1026904284635496472) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 918834387998048310) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098538) (lf 1130496974890811412) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 837764098019508268) (lf 101165136805910) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 7113965608) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448781) (lf 7822320312737077985344) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 1130534359092019232) (lf 16712130791) (lf 16712130791))) (node (node (lf 954846693886673028) (lf 864793387331960839) (lf 828755801064947750) (lf 954846693886673028)) (node (lf 135802102669463) (lf 1117019159478976552) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 8486457149184428113996) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 138002669437008) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 1117009264881107028) (lf 1071961172301512766) (lf 4228128799)) (node (lf 35738356162593) (lf 102261695397940) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490593) (lf 1117019159479009382) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522881) (lf 6272568599774962565128) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 1026904286984699928) (lf 6051225687487578062860) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 864774698452910104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1026920777712959542) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 1130493676490096662) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695883) (lf 1116987274648551468) (lf 7305658335394219212826) (lf 1695883)) (node (lf 3154468903) (lf 1026922976333217832) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 1026926274868363328) (lf 5436465223) (lf 5436465223)) (node (lf 2056381) (lf 134701180977188) (lf 2056381) (lf 2056381))) (node (node (lf 18143619768329) (lf 102263910383674) (lf 8781505954281794551846) (lf 18143619768329)) (node (lf 1116998273120780440) (lf 9150404810258172526636) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 135254830006422) (lf 1117004865827848268) (lf 135254830006422) (lf 135254830006422)) (node (lf 3178785) (lf 1130517868833275972) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 1035951068926492768) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 116555346772020) (lf 141300197695665) (lf 141300197695665)) (node (lf 1035953273856082082) (lf 1103478674856214536) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 6051252706886319079432) (lf 3490133) (lf 3490133)))) (node (node (node (lf 22541666230281) (lf 105562444922920) (lf 6124994653782087483412) (lf 22541666230281)) (node (lf 3288670217) (lf 83569997987864) (lf 3288670217) (lf 3288670217)) (node (lf 114912455614661) (lf 8265042167208377647162) (lf 114912455614661) (lf 114912455614661)) (node (lf 974931) (lf 1130491477735243802) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 125353654517812) (lf 7305658338692754096160) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 1026930672914726952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972615) (lf 8412634141893413404744) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 1130500274902138922) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715631349897) (lf 1008911878976176192) (lf 8781505956480817807402) (lf 101715631349897)) (node (lf 9224218816401005428890) (lf 8265042159511796252716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107586635) (lf 9150621005030519259220) (lf 6107586635) (lf 6107586635)) (node (lf 3375405) (lf 138002265997386) (lf 3375405) (lf 3375405))) (node (node (lf 10805780625) (lf 126452293746699) (lf 10805780625) (lf 10805780625)) (node (lf 15235326147) (lf 8456585268) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 1130525561388253192) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 8191093033839028895752) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 828759097586614280) (lf 1597573)) (node (lf 15235113123) (lf 1116976278524985368) (lf 15235113123) (lf 15235113123)) (node (lf 125908377215173) (lf 900819987072614454) (lf 125908377215173) (lf 125908377215173)) (node (lf 991333) (lf 1130514566540247052) (lf 991333) (lf 991333))) (node (node (lf 1269899) (lf 136348502523944) (lf 7305631311597431685142) (lf 1269899)) (node (lf 24741897609229) (lf 94565113888808) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 8412724206189379584058) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 134702523744288) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1008906381418037302) (lf 7453250307880231714852) (lf 14161240211)) (node (lf 169328347742228) (lf 7114276904) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322190992) (lf 8486529204579442917448) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293449) (lf 134701986283568) (lf 3293449) (lf 3293449))) (node (node (lf 10403094669) (lf 1117002668079775816) (lf 1071961177267748926) (lf 10403094669)) (node (lf 96114251527134608856825886) (lf 9150611975841031946284) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321375) (lf 1026943867457142880) (lf 15101321375) (lf 15101321375)) (node (lf 3440955) (lf 7305541231908302716936) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 83571943833624) (lf 8781505937789120135176) (lf 4630585349)) (node (lf 1026915284114751620) (lf 7379517368183718068248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106405347334) (lf 9150539923744552026166) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906676909) (lf 138001058529300) (lf 15906676909) (lf 15906676909))) (node (node (lf 253963) (lf 954857688062918700) (lf 7674737329858134196246) (lf 253963)) (node (lf 103915460010125) (lf 900819985864507432) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 900825485704495168) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 1130500274499485732) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856673923078) (lf 918836587893719098) (lf 8191120071929467584550) (lf 10256632915856673923078)) (node (lf 7010591510958326464662) (lf 136347898544168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134154714497172) (lf 1035940071327088716) (lf 134154714497172) (lf 134154714497172)) (node (lf 3162391) (lf 138004682702958) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 123154631229530) (lf 8191246189211708604484) (lf 6375596059)) (node (lf 1441187619047604256) (lf 1008916274136809524) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140752589668512) (lf 1130480481410842632) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211591) (lf 7305586267904576503816) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 83572212711448) (lf 6493992581253686394892) (lf 13221798021)) (node (lf 1035927981061849222) (lf 8265042148516679974936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 1116992771199942710) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040902862) (lf 1130500273559961622) (lf 16040902862) (lf 16040902862))) (node (node (lf 927828394321723526) (lf 94566456066059) (lf 828755800259641370) (lf 927828394321723526)) (node (lf 7449468967) (lf 102263037575208) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 8412724209487914467392) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 1130496976098770982) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233365) (lf 102263642112058) (lf 8191246172719034187814) (lf 48930482233365)) (node (lf 1531963) (lf 837764094731173932) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 1026937269984641108) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293473) (lf 1103492972668338246) (lf 3293473) (lf 3293473))) (node (node (lf 53330676293663) (lf 1117015862219309152) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545776) (lf 7114276916) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 1103486371437723656) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539291) (lf 7231844327605877866504) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 112159514787880) (lf 7305631310497920057364) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 1008889886529028120) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362699792580) (lf 9150485882748046737466) (lf 114362699792580) (lf 114362699792580)) (node (lf 679987) (lf 1130500273828397082) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 136347495333899) (lf 855785095008075808) (lf 10805715081)) (node (lf 11879678096) (lf 954875276826345512) (lf 11879678096) (lf 11879678096)) (node (lf 1712209) (lf 918844283602698312) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 1130512369530224682) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 105560230330375) (lf 101166881636400) (lf 828746454143238280)) (node (lf 1548475) (lf 8265060173910305767468) (lf 1548475) (lf 1548475)) (node (lf 794715) (lf 1117009264277127252) (lf 794715) (lf 794715)) (node (lf 3522861) (lf 134704133767248) (lf 3522861) (lf 3522861))) (node (node (lf 15100813457) (lf 136348770959466) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 837769592289312822) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 1130485979237498892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211631) (lf 828753600028393480) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 7674593206973476683784) (lf 286727)) (node (lf 2617548835) (lf 136347898544139) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 9150422830154240180278) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 1130494775330652172) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 684626317392527492) (lf 123151745089547) (lf 8191120062033862934548) (lf 684626317392527492)) (node (lf 90068884532267570048622602) (lf 1116976278525526040) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114362699776136) (lf 918836587021303866) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007251) (lf 1130514567479771162) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 837769595309211702) (lf 7305793446681575456800) (lf 14027202705)) (node (lf 3959857203) (lf 1117004865827602472) (lf 3959857203) (lf 3959857203)) (node (lf 6510223433) (lf 954873080621727816) (lf 6510223433) (lf 6510223433)) (node (lf 3293443) (lf 1130534359763107882) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 1116998268757737483) (lf 7305793455477668479024) (lf 50031738707987)) (node (lf 35738356244535) (lf 1008900880974168108) (lf 35738356244535) (lf 35738356244535)) (node (lf 696397) (lf 123153758814298) (lf 696397) (lf 696397)) (node (lf 3375413) (lf 138004682096728) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3408255) (lf 855785093397463048) (lf 1204363)) (node (lf 29140078370853) (lf 774702704831594520) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 9150485880549023481910) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778593321) (lf 1130534357749841932) (lf 6778593321) (lf 6778593321))) (node (node (lf 9887797105876965343236) (lf 94567060111404) (lf 828753600967917590) (lf 9887797105876965343236)) (node (lf 1351104630041640972) (lf 109955995041832) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113263322349706) (lf 1035930175990972474) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023543) (lf 1130512368859136032) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 100064887128118) (lf 7453277329477995986980) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 123152416636968) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 134702926594110) (lf 3293453) (lf 3293453))) (node (node (lf 103364831690900) (lf 1008918476045942860) (lf 1071971072872398928) (lf 103364831690900)) (node (lf 106115691372703) (lf 1116987273641803820) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338081) (lf 123153758896224) (lf 6510338081) (lf 6510338081)) (node (lf 3277119) (lf 6493920521460625080328) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 864774695634010123) (lf 7453376393276635529224) (lf 4630683653)) (node (lf 30239321546787) (lf 837753099614896152) (lf 30239321546787) (lf 30239321546787)) (node (lf 127007486189767) (lf 1116992771199811638) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523735147) (lf 1130514567077117972) (lf 8523735147) (lf 8523735147))) (node (node (lf 647215) (lf 1008900883859898412) (lf 6272613645666841002010) (lf 647215)) (node (lf 8707709976289488486540) (lf 1035927976698888232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 9150503900445091135552) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140754200477940) (lf 1130511269615927332) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282159251) (lf 1008908577555300359) (lf 8781442903887011250214) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1116987273641361452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14161600663) (lf 1008918473831350348) (lf 14161600663) (lf 14161600663)) (node (lf 3326231) (lf 1130517868430622782) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 136348502523994) (lf 999907975236354118) (lf 10805829783)) (node (lf 106115691389089) (lf 112156226453556) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 1130488177992351752) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 6051225685288554807304) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 94567328481320) (lf 8191120057635816423436) (lf 581639)) (node (lf 2751782949) (lf 918817892907712536) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 864793389076840506) (lf 5973286981) (lf 5973286981)) (node (lf 16040902862) (lf 1103490770423824406) (lf 16040902862) (lf 16040902862))) (node (node (lf 5435957261) (lf 105557411659787) (lf 101165405241370) (lf 5435957261)) (node (lf 35737416605737) (lf 105560230330408) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448523) (lf 9150611986836148224064) (lf 14027448523) (lf 14027448523)) (node (lf 69826438225983) (lf 1130512369261789222) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462613) (lf 954868683179196480) (lf 7453277332776530870314) (lf 101715094462613)) (node (lf 1414162721943142426) (lf 7379562415175108132908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287234073) (lf 8412724220483030745172) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260711) (lf 138001997561926) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225560) (lf 1117018060974129252) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1597507) (lf 1117015860944044084) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1130512367248523272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342687) (lf 6493992579054663139336) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 6494019600652427411464) (lf 548883)) (node (lf 11476967587) (lf 918817891967893528) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 864791190053584950) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040457) (lf 134702523580428) (lf 6913040457) (lf 6913040457))) (node (node (lf 900803498022609030) (lf 126452897726504) (lf 7674737328758622568468) (lf 900803498022609030)) (node (lf 94569476931722) (lf 864785690750451752) (lf 94569476931722) (lf 94569476931722)) (node (lf 58829979623499) (lf 9150539925943575281722) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1130534358689366042) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 864791193341919286) (lf 828753601907441700) (lf 1812127763)) (node (lf 12282388627) (lf 1035944469373550632) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1117002666804461640) (lf 123709085573321) (lf 123709085573321)) (node (lf 3449251) (lf 1130511270421233712) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 105562445430848) (lf 8191246178216592326704) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 1116987273641672748) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451407) (lf 126450951569498) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 6051162634893771505672) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 83571943604235) (lf 936849886690279432) (lf 1597587)) (node (lf 55528894341157) (lf 954846689523826712) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 8486421108292781178934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8120770601) (lf 1103472078591655956) (lf 8120770601) (lf 8120770601))) (node (node (lf 112711552868493) (lf 837764092583575559) (lf 855785094336987158) (lf 112711552868493)) (node (lf 97318390292621) (lf 123151745187880) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 102263037968442) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 134700912541728) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295441557) (lf 100064618856502) (lf 909817290588504100) (lf 14295441557)) (node (lf 135802505339063) (lf 1117018059967332392) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 1117002667207360584) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 138001998348358) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 1117004867103031372) (lf 8191246185913173721150) (lf 1302559)) (node (lf 105565935550622) (lf 1026920777309929524) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332287299617) (lf 1035953267077333092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408193) (lf 5682272789415183171592) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 954846692946640920) (lf 8781541966586139164680) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 9150422813661565763608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 1130534358286712852) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302673) (lf 94567060553772) (lf 6272640667264605274138) (lf 1302673)) (node (lf 3288719399) (lf 900822184887795752) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027648652) (lf 8486457142587358347328) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056379) (lf 1130514568150859812) (lf 2056379) (lf 2056379))) (node (node (lf 18143619768341) (lf 102261695397895) (lf 101166210547750) (lf 18143619768341)) (node (lf 136902151184537) (lf 8412535047308448284716) (lf 136902151184537) (lf 136902151184537)) (node (lf 122059885166742) (lf 9150611993433217990732) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277083) (lf 1130534361105285182) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 9329164378) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 1117004865827602484) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789603) (lf 1130493675550572552) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 7010456377123196321800) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 102263909990440) (lf 909828289194442764) (lf 1630343)) (node (lf 26940786647049) (lf 8265096191712208519192) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852041) (lf 864793391492759610) (lf 48933703852041) (lf 48933703852041)) (node (lf 663601) (lf 137998776336406) (lf 663601) (lf 663601))) (node (node (lf 3288604689) (lf 112159514787892) (lf 6493992592248802672672) (lf 3288604689)) (node (lf 4362477613) (lf 954873077803057192) (lf 4362477613) (lf 4362477613)) (node (lf 13893198023) (lf 7822338331533634011208) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884026638398) (lf 137999850078246) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88520954912905) (lf 105559156588555) (lf 101166478983210) (lf 88520954912905)) (node (lf 9224227824150620029098) (lf 9150449846254446313516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087635) (lf 1008922873220038740) (lf 6376087635) (lf 6376087635)) (node (lf 3244331) (lf 1103496271471706186) (lf 3244331) (lf 3244331))) (node (node (lf 12953329823) (lf 126453166194790) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 126450951569460) (lf 13356277955) (lf 13356277955)) (node (lf 7449927719) (lf 1130517864806744072) (lf 7449927719) (lf 7449927719)) (node (lf 3424613) (lf 7453223270889304653832) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 765686709349597192) (lf 1138821)) (node (lf 12013854883) (lf 1026904284635398168) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 864791192469504054) (lf 125908377182403) (lf 125908377182403)) (node (lf 843817) (lf 1103490769752735756) (lf 843817) (lf 843817))) (node (node (lf 352267) (lf 9060565032) (lf 7305604289999667413014) (lf 352267)) (node (lf 1417261) (lf 1008900880973791272) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 102261695660090) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1130496975696117792) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 954863185889493046) (lf 8781397866791225835556) (lf 12013707411)) (node (lf 169328347856932) (lf 123151745499176) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322191048) (lf 1008916274808094792) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3211529) (lf 1130514568956166192) (lf 3211529) (lf 3211529))) (node (node (lf 10805797013) (lf 1026930675263766600) (lf 891817192172601406) (lf 10805797013)) (node (lf 69823216705583) (lf 9150593961442522431532) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357932668928030) (lf 8456585306) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3424567) (lf 828739306377019400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 83565568262155) (lf 7453340364479616499720) (lf 872488965)) (node (lf 125905692565637) (lf 1035911484024455192) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027628456416746422278) (lf 954863182601158710) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630363545428901930) (lf 1103478675661520916) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 864785695515344940) (lf 7305766419586253045782) (lf 253969)) (node (lf 97318390243469) (lf 136347495333928) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 900825484630753344) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040055) (lf 1130494776941264932) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 864793392096739386) (lf 7010528451209908797478) (lf 1237015)) (node (lf 105015642841239) (lf 126452293746728) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544182333624451366932) (lf 9150539935839179931724) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178773) (lf 16443179096) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 1117009263874179083) (lf 8781650082664010203198) (lf 6375612447)) (node (lf 175926223028272) (lf 1026926274868150324) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 1117019159881777254) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 6493929528659879837704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 1035911486239457304) (lf 6125012663782550487052) (lf 13221601413)) (node (lf 127005875298467) (lf 864774699795087384) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 1035927976967716918) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 1103473178237517846) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 7453232287984164061210) (lf 1302663)) (node (lf 4228243499) (lf 1035930175722176552) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 105560230543424) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 1103503965503078436) (lf 2105589) (lf 2105589))) (node (node (lf 48930482233367) (lf 1116994971229945914) (lf 7453376409769309945894) (lf 48930482233367)) (node (lf 136351858475160) (lf 7084387488397454164012) (lf 136351858475160) (lf 136351858475160)) (node (lf 1108007568218308758) (lf 112158642618444) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211553) (lf 138001863344196) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 123154631311456) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 1117009263874179124) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 1130500272620437512) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 6125039683181291503624) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926016521) (lf 109960223064104) (lf 6493929535256949604372) (lf 40134926016521)) (node (lf 1400875) (lf 1116976278525394968) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 8412616119798322495546) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 1130493676758532122) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 126453166161972) (lf 8191120068630932701216) (lf 10805715085)) (node (lf 106114751766673) (lf 1035937872303685672) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 8486421118188385828936) (lf 16040714439) (lf 16040714439)) (node (lf 141303889002688) (lf 138001058709546) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6789122479188201341064) (lf 1026926277485690944) (lf 891806190613872682) (lf 6789122479188201341064)) (node (lf 9224227823600260169882) (lf 8486403088396713525292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107521051) (lf 1035944470984310868) (lf 6107521051) (lf 6107521051)) (node (lf 3391789) (lf 1130525565817438282) (lf 3391789) (lf 3391789))) (node (node (lf 12953329817) (lf 126453166358630) (lf 12953329817) (lf 12953329817)) (node (lf 13624729795) (lf 7084387493895012302902) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 1103512759717183496) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 8781388844198808289288) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 7010555456314998652936) (lf 1138823)) (node (lf 8338730055520019054755) (lf 83571339755544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853765) (lf 8265042165009354391606) (lf 117111478853765) (lf 117111478853765)) (node (lf 827465) (lf 1103496267310956556) (lf 827465) (lf 827465))) (node (node (lf 1400971) (lf 136347495235595) (lf 720658409657204758) (lf 1400971)) (node (lf 26941055082509) (lf 1116987273641295912) (lf 26941055082509) (lf 26941055082509)) (node (lf 113263389532354) (lf 8486511182484352008250) (lf 113263389532354) (lf 113263389532354)) (node (lf 9224480056518695862450) (lf 138001058627616) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 1035927979182309430) (lf 765702102512386084) (lf 7748434236364146507923)) (node (lf 1499191) (lf 136347495645224) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 1026930673317609544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178765) (lf 138000521166896) (lf 3178765) (lf 3178765))) (node (node (lf 10805747853) (lf 109960223506504) (lf 936857586492899398) (lf 10805747853)) (node (lf 96114251527134608588390430) (lf 1026915281496997932) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123160269275294) (lf 9150612004428334268512) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473723) (lf 7453115184498247565320) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 83572212269080) (lf 7305793433487435923464) (lf 1409392645)) (node (lf 125355399856260) (lf 819738701105381400) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736546106338197510) (lf 1008906378532306998) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906480301) (lf 1130507970007253012) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 94564040146951) (lf 891795195497594902) (lf 385035)) (node (lf 130303739076749) (lf 918834384642424872) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 900825487046672448) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023607) (lf 134702523777060) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856606773254) (lf 954865384912748602) (lf 8781415882289246978086) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 819749693805723692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 112157300310092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211543) (lf 1130511271360757822) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 125353654517850) (lf 909835982286176326) (lf 4228112407)) (node (lf 175926222913568) (lf 1026930672914726964) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564843680) (lf 1103463281693196296) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227975) (lf 7453160220494521352200) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 1116976279532273688) (lf 6272640659568023879692) (lf 1105927)) (node (lf 126456052375686) (lf 8486403077401597247512) (lf 126456052375686) (lf 126456052375686)) (node (lf 5973286983) (lf 100064014712886) (lf 5973286983) (lf 5973286983)) (node (lf 1958118) (lf 134702523662358) (lf 1958118) (lf 1958118))) (node (node (lf 1187857) (lf 94567329153068) (lf 7010528444612839030810) (lf 1187857)) (node (lf 7449600047) (lf 954868679756480552) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 8486511185782886891584) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 1130500274633703462) (lf 2007229) (lf 2007229))) (node (node (lf 48929945329673) (lf 102263037575179) (lf 8781541983078813581350) (lf 48929945329673)) (node (lf 34638576050203) (lf 8264979109117012951084) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 1035944469373599828) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 1130514570432561222) (lf 3195173) (lf 3195173))) (node (node (lf 35736342700049) (lf 123153758814219) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545760) (lf 136347495645236) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307497435301) (lf 1130507969201946632) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211615) (lf 7305631303900850290696) (lf 3211615) (lf 3211615)))) (node (node (node (lf 79791760605869319544422404) (lf 116557292929064) (lf 720657310145576980) (lf 79791760605869319544422404)) (node (lf 58827831894059) (lf 9150593950447406153752) (lf 58827831894059) (lf 58827831894059)) (node (lf 936859236700815496) (lf 900822188511789114) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1666396739890462770) (lf 138001058578458) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 136348770959412) (lf 891813892027105312) (lf 11879456905)) (node (lf 105564995944592) (lf 112156226453544) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523156041) (lf 954873078205808712) (lf 44535523156041) (lf 44535523156041)) (node (lf 3219847) (lf 1130514568553513002) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635278472) (lf 105562176831552) (lf 1071957878195994672) (lf 828750302635278472)) (node (lf 12953559213) (lf 9150503889449974857772) (lf 12953559213) (lf 12953559213)) (node (lf 745557) (lf 1026943867054456922) (lf 745557) (lf 745557)) (node (lf 3178801) (lf 1130525566220091472) (lf 3178801) (lf 3178801))) (node (node (lf 15101075617) (lf 9060728938) (lf 15101075617) (lf 15101075617)) (node (lf 8338874188302428700867) (lf 8264979114614571089974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 1130488178260787212) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3285391) (lf 7010510420318724866056) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p43109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5436886cf25154b963b0881d0ea94b8e36783ad01ba0ecc26892e183c64b5e06492af0ea94a7e34b868b00d601b41a1929e817b4b3478386cf017a01a406b8df9075a49ac1e28eb50a023c9205ec6cf24d602f479283c5075a033c17c526b8d9e072493540bda59a3c1c05e82991db60a6c7138eb525ae37e4280c06101de4aec16680970a02075c0e981cf1f1239cc74792a302aa4b7e08792dd81924b6e39792d98e061d0409d4501859a025c36783b1075a0cb419583b31ce63bcc0aa820b0a014b5e02a86d501ea08e4043802d02e6069c96ac1cf24ed4b16089814a8a0309a407792bb00ca078c3aa87590df61c0c39587610e320324127808100f217ac21a8501007a3db47c191e91eb54a960b98086a4e71d0c3ff8766a4d304e403c873d0e73207438a4243903e1ce205ed2691e7a0f1479280bd048649cc367823b1db6098c779832b076149a605e86cf075902f693488c3117e02f49668f070d2a1a2c06781d703a6073c0e48f891ce63a3c08792a525894b4e04484790a994b4675a83c71e794b3e1e28f3ca59b1b3c965c09f05214b260788f82a58f12ec25152138142484a937c7090ed1090e34a868b152a090c93781d7039e3e247478579258b3dec961d22d0aad49be367926f07594b060ba92bf8096021a955c8270feb20843fa526f9e7a0ecc54e86cf151a219c3898f0704fe218443280bd078e0f1475a8f2501de4ac426892aa8487219c43186d50da2074c95982430352069c089926f257a0f94196816702954af607c82fca56b1da406487090e6549be367926f07554ace36792b28e271b3c14840bda5763ad405e8e8f037239cc121c1251e7908ee11d801b04850496367832d078e0eaa05ed2bb1d6a06bc05e80b724e61c4c367809d032a065c0cc8019005a042408d8e4f1c4e39cc01f80a50e421c8c37f87030f021cec95e823d1db608b495a8124a57b4aec75a81af018602dc36783ad07660f2417a8f24a57706bc36781b103663a3c73992b9813a4aca060c0c301824ade105824ca56b054c7c352b382360652958c2f501921dfc957c81d0e554ab607982f50efe1bec39580c909a6135495052ab81de0bd43bf87830df61c14395875b01924a8c7c492a98b3e4a9e2d081e8a54b3a3c75a92a3012a1b543678579171a2d7413f818b0352069c3a5874f00a602d437f870509521cb43e6849501920fac0788f5b09823e0a951c4e109ba4a867b6922d1ef54a7e36780d7076149ce93986cf253b0ec494dc1d703a64a5a94cd28f1db54a5e34a91f6a52b1b3c949c0cf07614a46036928f841a0962046c06901192016036820d04b51c463888804a51b16242df528b81fe4a261f283aca50f1b4c3498683009e01442f35285803a4a0e0188238a50301448f3527f81ea022a93ec57f171d49ce9379272a4f31a543419278a4f703f40435279883a14ea93bc6cf24eb02740ca5273a4e21b4c36786970d2a1a4c34586830686178430085510aa6075c27a91e90b3e47d4935c3c707592e6634a868b089e13d42a84713a4d61c4c5ce8b9924e30cac79e526f865a3cf25ccc6930d1618043098b9890471a5434585528e272e7c1c2926b24de1bbc41187130f5a1b44345868324ae1b247c38b6b069a0cb41dc8a2902ae39ca937c6d10d2a1a2c34185890d920cb42a8526d8d261a2c300526b97121b3c1d8926983ae073c7c485731d1d499e35284190a7549961b187990f361c4c38687870f2a0c5c1338322a49349243cc52638d4a1b2210bc21704321a7a930c6a10d8d497e0a28342a4bb1aa4376525b902a49664108788a4af1ae435086f306961b2292ad2170065494e38987aca4a31ac4376524f83c20ee2926c3b9064a1eb43c9c8250f251e2e3528525025e14f2387c78b07721c3c3d8524b904649264128786a48f0c1418c480d901a19fa3edc8250fb549160ff85c0a4871c3c3cb8324a4831b3c1b8837306220a3a91fc8190f1548f6016802f0ba948ee10e828e8a4318ec21184c68a2f145c0688520a4731a8c29d52378d620e4419152358422083c9135233a44e027c107828ea46301a4917c0ff010d48b605084ef07ee129a915d22b20a6116c82546cd8de21b32915c46d08be4122914c761103a1dfa1bac6cf06f60dd2913c6cf06e9489635b86caa4470dfc371522180de1aec227521f80d203f40b78088a43b1f0490dc7ff0e85486606a80d90065485e10882130d3d153e35d854f00de13bc2275215814237d4909c4f1094d484635b86c6a41f13e406e520d8d1a1a642a8520b8de61b32904c6b50d95481e07e8069240b05d404352038d421b32900c4eb0a3d47fe3678caea3fb040c8fdc3d3060147e621b85090f7620743e851f78d1615422aac5550d1e153a8fac6d10b8147ce2db86e2a3e316c437151ef89d6147c067859ea3db37ac2bc8df4a3d715442a786bb23d1128605083f1094147a6274806f08ea0fbc22751e780d204048f2c47b0115478e0e585b309d6167a8f0c06909d211e422751df80d2040423d8088894312dc27384a0a3bb1ab42b486c4a3b70e0c37151d987021b8a146c21505191fb641087eca3af18fc371450f8a1e145406e51d58dd6204c8e9c8251045474634c868f04b218128e7c6ad0d8946de29385290065192e324864b019146be8db91af0be6454a8e6c2ef0545472e28185071a91) (ReplayFast.packedGroup 6 0x39a43b5922d050a1d263188e6a8e1b025404b8e7a881b03cc0758dee87ff083413cc0550471047e04d850100da02f436a86d30da21b3c34b869505861c3413c83ad07620ecc195833b25120f9406e8199081a067c08f87491dee39847858e7f05b206e404a84d101361a543498063256203cc0758f351bb6012c27384e9016a486426083fe968b39f40dc8e5c8e933c2c76082991ded110e40e873c881b1b3c1d8832b263e012c98e42798e1a1b54369809b0a020b0c03680bd0d2a1a4c34180cf035e075c0e981cf03921d2404b82d9264a2e3412c825b06564c6c0258087011602d40a681a7025200cc20684430bce0ffc25d8e7f168a0a6413c8e9b01e23c6a5a2cb9b045a2d243238b4484f30a6474d8e5d1e42139413c4b9b9736191c5cf532580da3af472a8e771d263b6407784e525be05340a781551c62373c0298086971b02f404d85010e1a1d2416c80970392073c0e981d7035e033c36a86d305862e3474d8e7d1cba3c8427293211bae012c05a932525be03c478d84bb1e2e4c9e318857916394b7e03192dea64b01b40a68086a643018c01d80e902aa01e406492afa55e1c525c6c0bd013614043868749041207240e781d303ae06bc06d86d50da60b0c03682990f9a2e32982ce611e76018c27280c8971b026c3368e611e6a018c5c692c71e6122fe03687cd865609623a4c06d04b20cac77b470d8daa1b4c04d8501058602f400d802d00624b54386931f019e036c0d781d7039202d425381a709521d240e988be8e9300b496a820500361b543698501058601b404b82d9260a018c3e693211cfa3c8478b810f09ca15e431884990e92062a991c7ff0e9d4c861378299171a3cc49528dea971b0b6404b84df0c622e34142876d0dfe1cb406480ef1cea15e475947cd9d7a39dc7498ed91d9e043c07787cca63f1b5403686d10d9e0eb41d8832b25120f940fb8087263b3b0498dcf0b04de376a982c6d50da6140416186cf260a0ec4195833b1cc14c1601692d50062036c0eb81d3094e397472a8e511cd639c414c86310af22e3245fd3051cb51c3636a86d30136140416180bd0e1a0cac12b88bf26364c5477b52898daa1b4436780cf01ee4a2298dcb332633193459d4ec79d8e373c22b8ecaa62b1b3c13e8add0ca62b5a45fca9d1542194c54d470d805a4b54018801b0daa1b4c04d850105860914367838507564a541d883b3016a036c0d781d703a6072425484a70e1a397472d8e531ce239547288e6b05a6025c07784e50af20a6445f92b08e1b1b5436982c300c64c1498a86310e1a2b2298ac2d9012e3c5c7678eab1eee0a6407784e525611c363678631153a2b6458e8b3b06121ac419187950e1a1e6c1b185791db20a6479053059d2e3bd473d8f051dfe03bc1698095021e1f3627285790f9914063679316817b1b5436986cf017a4c1404d85010e0a4c541619317842a0a5298ac70525763cf2988c5eb087d4be61d981e2a5771b3c1e2832b07551c162808edb1de6099c2808edb1de6081c03280bd052e1b3c38280b7018606bc95d8eb507923c941d883ad259f0c7c1d9930ca45348a417a47058a023b6c779820700ca4c1404d92f9017a1b3c9888f25055e3c1c04b82d50e0a4b3c1d883ad063e0f14126876510224a7c39780dd09a20322967c0bd260a0abc78382d5012e019436781d71f124a8c064872f0e061d9495b831f259d1c1677980bd260a4c4479282af1e0e0b5428086930d2e087c1e48eb51db6081c04d92f90d9e03a40788df91f06012c98a81d3039e39cc747810f0e0a4b3e96783aa8e0b01a4032831f049a1d9c0438705029a1d0c09c531580d21b3c34b86950d261a2c1d883ad01ba0f1427384e923ce021c1a183ff02824862988c5011db63bcc1039305013602f414b86d50da61b3c17082c3052a00b496a8e8f012a4c4493880ef1d6a49ac79e53118d9e4c1404d829500464be426892a301ba075c7c45271859e019436780c925621cbc1d9870307561d9418f824c8a034c1497c80bd052e1b3c15982b700aa3c1c7928097059a140406b81af03ae074c0e781c91f1239cc7478eb52546018c07780c90e5e1c0c3b292711de64c4495892b726270ecc18f83aaa62309a46fc8087029a4b9a39cc7390ec149c6036820d24e20962968c1b90271140636783ad0a024b42987c6fb0e7a04ea986c2f524520932985c81d0ec114060ed9305017a0adc79282b31e0e015497c86d50da21b3c1d883ad07ca0d242808df9261301a40435305817a4bfc1e486d5260a4c1e0e781a8a60b02f497f86cf259e0eb2981c81f0e954c062bc818aa5ff1b5436986cf058e0b2c97dc09f25f54be605e86d50da61b3c06580cf075a0bdc97c82c725fb0b2c97dc20f05294be605e86cf019e0eb417b8f2507664a5406880cb052e1b5436880af01f603dc07a84a31f063ad41f28df91ef64aec195806101323bcc1678269255947e6254922d097a12ec7b68f5b1f06019c26a83e908a64bd47c484f10b3e16848fc52f7903a1eea97ac4d500ce06f4979c0c925e31cbc977c7030f7e10da976c74b25d7207c39647cd83161d2c3a786ff0e0a1cb43e680c9001212521e4c1c90d9e0f241d640bd817a3cf23a4c74f0ffe1f3213cc10f00c6025c36792e7019209e413d8caf0312325c3a4858d25d31bec3aa81e4a5cf043c03192daa517)) (q (ReplayFast.packedGroup 6 0x1bec37f84df09c64d1237fc0bd024a4ebc9da86fb01de0194169811f0e06374c04b80c926321cb437f876d143e0b4c175820b012e1a4c34582850c6237ac9a2922d0be618245d04a1f8416025c169829725fe0a143188deb258e4c7a381c6cf013e0a4414a829725fe0acc016820527724b5493880951b8d1bee07786cf04d21bec04f8291052a4bfc011802d00624b5438193cf012a20dc0aa8e508e07134426c84df09ca129c7b88f7701f6075c06e46fb84d203bc03293cd0e06134426c84df09c64f4c9c186fb0e2a4f547358155143e195c50d53d5a45a4e44734803702aa01e29e9ceff245a3bf29e6c097106e055472d470384d203bc03282d301921cac39786fb0e061c543b293191cb6055403c8a1f1436000c329824ea633019416980c90e5e1c0c3b2820b26a249c42f5931526314ed609280bd023e1a4c34593b524d64e3c6e58269279a3aac91686091d4e17cc9e8cb330c8e2cda9e6c06505a6026426f80c90e5e1c0c3b293cd1d2e4f3e04f86cf05220a5414b820524e14f3603282d30c624c649a853cb89464e442548037014d4f2610585f304a94f1e06493c5a6624ada9e1c10f26514f0672d8e351ba64efe0a88138a77b03ac0728dbca7772a843238a9ca773098c1348dcea76f0a7c14d8eb8a76b01a49da81c901fa021c9b1801924ed4ed603493b1010e04049d9c66d1d594ec636a801900964b540d453af8d9e074c19683b0a75b05b404353ab8eb24e964088718a7070194169872b0ec2032426f84e3268a09a49a886550cb22cea9a2cdeb245a379a960c06504d24e0a092c0bd05a6047c367939d25824d149d2806b03a61e0419681251cf20eac74a83b303624eac0a5814d02da374403092e0a7571e0436a8113034d4e9608f9345258202f472c93a50366070474a8ef123c64ea63368eeaa68b1b3c0488095012e39e476e81cf26894b0606f80ef01d63a546e8806925814e9608f8e592726018c05e939d05a61b3c064872f0e061d049d28e95078e0eac9d3c31f26514e969d281571ddd4e969c993a380c604ea9d0c6311dd14e7e0aa81e2a73b137c271939b9dd248b4773532980c64ca2960c0eb01ca37449608e06a72704240879392a73303cc0645397862e49241b15395904a1e629c9d2d51cf14e46050922d0946386425d8f62a71f03bc0758dcaa71b1934675538b8a22080a9c4c1b3037239d29c3c2991c09487e026921ea70b317c3268c56a70700e403c47898f120c5a9c0c6cf0d2e1a2c0e4926b06860ec29bfcee90be63d7a9bec81f0e414dee18f92b6a6f339e474385f3245a3a129bbcf630a963dfa9bac64d26e719146cb537188f24d929b7c763103e1db2998d3310ec94db60ff83e4974b01949a84ba1974a2e829b5c1b10192029c9b4c72b103a1c7a9b3c6cf1956191c653536580d61b549b1808902d205940d353638daa012c02681aaa6c300dc384807d049e1c5400886fb0f7610e25d2c64717494b1e27392c68e6b137c2718f5e8e171f14064870b0e691c263b087690df61c2438a87c317354d7e3368f00a6bb0324395872f0df61c0c38a87bf17372e6c03e535b819210e4397935990221efa9abc06500ce3b9a9aac2d30cda3bac7b1935109c61da438487c308794d4e1028294a6a3082c127534f9e264d362f99348a58f026c963534b8daa1b4436786970d160d0c1f283aaa6930fb421f53478be610e29a2d277268700b414a534180ca1b3c12692b7040a0a5477a533b8d9e0c7c99d83aaa67f066474d533d83fe167a99dc3c71e154ce626f84e3265b3c5c9168f12a56718c41f6857909351e0604e92b287ff48b47b5411f823e4bfc96683ff0f023bda983c74102714c1626c84e51e02478c7824781817a047c1ff806d0daa1b443678097260e1e041f283ab075a0c7c19d80cf035e075c0e78e611d3e4c14996814d029e021c0268e3ca65f3a149168e868f034c1c05e811f07fe4bfc36781c9075a0ec418f833b0f023842469c079000204e23c0ce6105360b6404b806d0f0206e4087806301ca0a6c16c809711a64cbc06e84d126514cbe082931b8cda3cd2469c0a111a618c47984781876601b473f9277003200b40fb81fb010e08e476080e500824c6c05282f50e42207c3c05307823e0ffc7855289809a021a3e6c4e701b90ffe36a86cf065649ac98383b0823f01b408f820d0f9a047c05e86d50da21b3c94483ff035e075c0e981cf03920f941d5831f265d4cde99980c8a6574cac064533590221d02997c09b0a021c347859335265d2bae573864715d54cd602a806d010e0534982c2d31cc23a7c73f8063021e03bc09c930526671d04998c8110e5d4cbe3868e61265b376c03182d301d63a7c73f930502aa043c995c731171b486c09c43ffa512047c10680550136140403680bd0daa1b4436783ad076203741d983e5067606641ff8297171a096c785806d0d261a2c2ff84e9088e022c13a931ea653032439787030e8204fa98fc66d1bdd1e163848784971b2e345a2931f23c64c940dc93278cda39b2992c66d1d114c7e98e8e8d0382394298ec1b9037a39c25c6cb8d1e152e6e0028438971b1c34268820d00da1a4c345800701e62e6c78084e917192e6e0798b9b245a13a427a8f711d124c9c7bf4b9b841a01b4349868b171b17fc12d400785a60bd4958877f000e018c03386fb1cb6) (q (ReplayFast.packedGroup 6 0x2a2418c81210246286e29e8d7a8f5b19d450d83090f592b2634586950b12154250dc67517620c1c3d6c3630f3220943d6889785e60eda33ac6cf0cea2b6444b8ae716760e340ed83b928521eba44bc675163a07fc2be8b26902f206440b48959d021e04731481387924bfa33ac6cf15b22cec36a86d10cea0e141c6839515ce2b241f083df06960d2459c8ab514361aa41838813112a225c18c87910f6e206c36285630ad62c4457c92790c3a2cb244bca1b112e1b5434186950242048c0ad8b110a7e069c0d680570f0203e40438dc4912b0d2450d8ab5112a496c59948138d9e2b6459d8675072a2b2436a86d1070a0e3457383df156a0d2458e8e750f02394c4098e2d022a49dc0e894271d65204e50d86d50d061a54090812302a22c446e5853f035a01449f346758d9e2b6436a8675102639d43c093b125aa394c7168019035a4f9c58293fea7cf225c50d8ba102a2372a582c675102639d444cc1cf27d1204e33a8b3b0da2226450d942b27ce2ce43548b050f321e8441287b7102620b4362925d0b561624a1253ffa7fe508a44cc14d113219d444b86d5285e50c4090815b28660cb47288dc525aa0064a1acba1035950ce3678ad916762b2418486b1064a1e54410879b06c550c6a1881d30f020cb40a581131c5550c672893b11c5150be730942d8f0239fa9ffc82710421e6c9ff48998cea1b3c44c83b3075a2c7459d86d1039e075ca138e8c91332b9c44c942ba846209ca14c8210f362c12a11cb1d16761b44a118b3924ba1624a13c58d284b16f459354238d061a2c36886c89667053c18c489991322c123eec307063119d63678ad90daa1b447408ea10f02398c33a82e10fba2b9c1ef8ab511322a76183836291332cec3678ad90d261a2c3cc879d0f42209440c87b710261e5c416889515920c243588323048a1bac2f786430c022cca44ac34b06922ce450d86a902ae1b123eec6cf15b2494c9ff46759d421b5436883e11e1a2b9c1778f0d01de3a043c08e6303662c7459d88990daa1b4c54e87dd1df20b1c166819d1c7e042c58287a10cea1edc4168894960b1b3c9ff8ad8912b1bac37786b10b1e4ca23eece810f021b3c56c8b3b11361a5c345827706ca1e843db882d0cea1bac3588501068e2b2233ac7a10f6e20b43ee8b1d1676225427284df0dda19d42bd489585a62a7458e8899112a0324395881d0e3e160458280ab0166384aa09c2951df1304e1d986cf1826504c8ff541d8d9e5072a10ce8f1cfa47fc3738e8d283f478c9924b6d8d9e2d8c5d4838d16d950766098c6aa837019436792b7049a4d4c73d5419878a39fa609cc13070e0e546754c1398be0e346095253876e494c3cc54178c021814a0ac4f70cc5504e1c88c04a8234d44a07c5eb0cb950361838316a8173d1426f8f4e8e2702743895409839e0ec2a03c27707a606649c38e0d053a3af23c0c1cd0f01501601b80391c26067471f540386120e541b14dfb82aa054471681991bf54ffe1b1830715694eee27686628b23164405e93ff2775500673d86311d0d4ffe1708591023e21941358ee0a517033c07e928aa7ef03f40b480868b23219417086d50d2e1a2c36886cf27ee0ec41d683e527fe0d0c2c88ee104c609a47608ddb009e05a493851eda3da371a430c505091e3dc22c8d2cd27ee1a2c34b86cf076221949ff83430f021c349f883ad07662a845468a9510c2198c26884f309da13e42c892b101e63dfc7b885791d1116460c285911d194ffe36793f707620cec32f868b0d2a17f49fec55727f713e433153f790ca0b84345869501b6074c0eb81c90cce4fd49a553f389da03729f8c2cd059e3b729f6c4f90b3d4a6e1f6801290cb0b84432812525364fb49f893f327ee0cac9fc82751ba14fe60269270a7ef219417081250d9e4f941d8539b89c213749cd53f3a4d64fca9fac5fd0aad4fce36a81a6a7e30b8409286cf039e4b541d8802d00320cac9388dd104724fbe1378eb6a7db2194170812527da2a54550926b0da21b3c06d84ed09f20ec42df832b152e163477853ed90ca0b849f5c66302494ec608a92d490cb1b549358865276205cc9f481cf034d4fa636793e8a7cf1b3c1a7834d07554ec6432927f24d64ec4938c069010e48a6068866290cb48a493f926b259a1b549c7886500324b54386929b27ba4f9c93893b900aa06a294dc6cf25352196367886525374a6c9f4c3b106920eb2432c86527d24f7603581d327b94fa6966886525aa1c3493f926b271e48a49f3826b24e14f9e6e98e971cb609a40aa8a0aa4e3082c9f0927090cb49fc43293e581b6198a432c02d24fe49ac9c79229059e019436783ad076608e49dc886527c74ac49f0c4d10cc548a693582cf259a1b5436781af016e4f5c1d883ad063e0cb41d98349271249dc0168021003204540d6823917424ee491480c0a7bf3aac0d98e6aa7bb0cb40a553db82ea49ea9ecc06902da0cb494a8086a72f0c1c9cb5389a71239440d88e52a7af06bc74b81b1036639ec3c08e5a971b2e3432c53cd8272043c0858e2a8cb3019439887670192196412a53b7850a4ed606492eb0ed91dae40e876aa70f4edc9c38e08a7071a542a9527f8cd602f25d0c0f5010d287e3368f708e0701a49168f71020211e404746ff89c6137c26c84d100d24e4439a8e1d1ee211e4025927e8df74ed405e8125275e) (ReplayFast.packedGroup 6 0x69c36886d50f32304ca0e83850732076c1f089ff10ca248c33a8c4d03a249dc016825903ce38cc59682671c61079e62681d124ee042433a879910ca27fc1cc822b0cb624843c08c13036a1a2c34a814f02721cf440e875503ce1684492c59f09ea154a115c65b18be0e5c622878103b608ac49281d11ce21b9c2c694291ce5249636886d5182650741c281db165a0f82115cc45124a317c4908781013a1b4436a8c13283a0e141f08e551762088c115822716a6355c93b81ad016600bc08482af1862129472d8e6b050a1234383c77300261f943834d578f024f9a32dc781013a248c1c983951402355c95780db03a239c47588e5904be140494782590bd6396c72a8031040a2fd411384a7050a39ac3b684dd0cc6207c32d8e729d631e046ab92af019e1b540ed81ad1d621b4436a8c13283a0e140ed83e127b30adc17e52af8f02355c36886d5182650741c281db07c2248c93b802d04b239645968eb184ce39526abc3950da21b54609941d070a076c1f089230642315493b802d04b2076c36a81ad1b2e2fd45968eb7044e2ea405985811aad31560e88c4d8f024a5a50dc1e30ffb4b643ac439993fe1e6443289230cea1b54367839907260e546cb8a031402286c73a87811ca60c8474a825f0a024a3c12c85eb1d2e3a4c0168031040a2fd4113819517520a140d680db01661db425386631aae207c7558eb50916196e3fe865a943727fc3cc88651246286c7158781038a49dc714802d0642313250dc8650f320e544ff86830d2a286c3cc8865182650741ca81f72842048c5fa4a418d161a542a643998f32304ca0e8a4103ee0e6261dc0c9255e01ea1ccc39913fe1e6443289231826507433a8c3b1c56071493b802d1c7a0f4c71c8269189b09647194c3b8f322194a1083991246304ca0e867502a2057ca1783d31d161e040e292771cba00b413482591cb10e6661d879910ca317c1cc8397188a2494609941d1b8e1e040e29277033237140848dbd03fe31342c68ddb1bea0f4c2cf8dd709a203949944c3b93fe21943cc8c13283a19d407e81f712461a0c34a9421010e013c02892870a7e31545d88c3b045a048c7184a4193fe1e644328923182650741c286d50da20f7c1f08e751c5a1e047298a411b9603fc758808723cb012c0d64eb19c5a1a0c3688695069e317429e8eb1187614d42ad855f1d4631348f28c24948327fc038815102f229024ffc9ff0f024f62a14d3ff189939be93c8e6ea84f1ffc3985279a4f2394c0b08dc4a4f305640ab8dca9cdf39bc75881551be527fe3cc83851826507493c94251b8e2194a13892393fe0e5449154278cea09cc1368e77251e39e2a12c6d50da205bc0b983dea4f321943cc8c13283a0e1436a86d124f23944a1094251b8e01a4026808701fe03f41f0542582b23a2aa10ca41072a2a22944c0cf01ae4a2293cc79900d6044c0a580db038e075474692792842508e3318e8ea84339d43738da70b563a2a93cc6d10b7921963cc8c13283a0e1436791ff192e254443292791ca2508408994230296071c0ea8e8d0dce163474793ff1941508e36a86d102ce058c1ef542190ca49e4728879918265074341868b0da21b3c34a94211d1a0754a118ca10b3e13ac29e8e8b1d1232342ae85af0ab6293473a8cad02d61b22a11c6d503fe069aa10d2790d9e325c8ff8799182650742c486e70b1a3a3c65081ff27ff1b449dd85bea4f31e0443291ff0f3249e408a927727cf036c0e88e710dce4a963318e72a4f31a0c34a853d0f02219471486cf0f32304ca0e86d1191a50bc5da8123149a07dc1a78cad1cde156c2af853502f2328463d8e6523cb11ec2e048658d9e325c432878b0afe3232725c1f707bd21963678c05149a1e6419089511826507433a88651c9639fc7158e7923ca0f4ca108e7d27f209646e3820d23ef09bc73b51e59cea055c7454e4b826e1a5495288650d9e293471991e51c5a055c72551e58d9e25444aa81c5032a2c46016825890cb1b3c5da8a4d0d061a54090812324f11e6633a86cf0f32219444a8e811e5204dc9ec8e3f23ca29341a8814f16220f4c75051e58d9e255409b93d91c7e47dc0ca801912a21b5434186d10d2a3d2c29e8c8d0a6a3cfc9f38ca103f206b40bc85c101ea47929f3c6830d161b44367855b0d8e32b28fbc1370d2a47da9ecc695254b045493b91f783a247da588c6cf176a1b5436886d31e1a0f8458881991d8a0b2c1138b6290cb1e643678bb512a2255433a83ab10ca502436a8e7f078e069a93cc53d1919219636a86d3276239fc9328e7d24f239dc113826310ca39e428082c2a4f34ec49328e7d252a4a3c02c8e7904d24a946e34b058daa033c0e28b0505f1499636783c507551eb60eb85508f331eb45d887ad0cea1a0c34986d3060e0d8c3cc88250f0e0c5c110822d0bc6315292dc3c925aa0664016801925fe08e259dc5c10b3d2cce0b981a6965b027436781950daa00b400c8115160a08e2588c09d0daa1b4436986cf05c20f840e28195033200b400c8239052a0b1a582c2b7035904960928ede8f5b1eb45888b050f292c4618486b1064a04dc5649251104e2c16410879b28051eb618486750f5a36e4356926517e92b9e71583c71cea053c0ad8e511b8e013c9ec47ad86121eb467586cf06c61e64412878715ce3ca4a048e7e95cf1a0c34a834f17ea)))) (q (q (ReplayFast.packedGroup 6 0x4441118349150e08fc34186d30d2617843c0809d0d9e01b43178179022a00cc2088c7b197a162c5e148998f02027436a86970d161b4c0cc881318be0d023f5c92102ba02743f581c524ee066401689fe8fd705743c08921013a079c03886d50d2e1a2c3698111044622641a385010fd60b22490ca4d02ba079c33a8071195a24840888223069228e413a8ebc8f1320843c44a398daa0be406780f9145749dc08a81ac924305743c08a4d195a3954389867503ce06640cb8e3102a23b0449081f703ea28ac7628b6d270e0be475e4a2b87920cac75e82691d6d24860ae87131d7228e45159407124132b60ae81e7150e08e45fac7810d2e1a2c016820d25aa0d1a5d4c2e7077d2a1e04e86d50d9e006402c8055032a07140d6475d97ea05743ae81c524ee00b40cc86cf195e29343c0809d03ce1a5c3458a87175227fc656925b068132b636a86970d161b4c9cb838518bf0d1c28091fd058d2a1e0e29277003200b40cb81990f021a5c34582970e2608e49c38e551c623af40a883c902062a241a0834905f12936139867494030e341db49ff8daa1b4c3678295059121660ae81e700e2044442c8223069a2fca42cc75d03ce04440ae807104460d341a486750d9e33a4656858b871a162a3f5c19d02f11d7633a81e702ba01c40888223069a36e46cb86830d261b4c31786251a5a36cc2f0841d0afe35ea2c5c307272e0d8c137925284471e0434b868b02ee4ec41a0411180c205743c0809d03ce0c7c33a86970d1621641d9822301b606bc0e781d1068e140408880750fd6365c50089ff02aa22547388e5b05ae0e7c3d487e50e661d74064858b03d127fe030809d1d423acc74b82d7073e1ea4432c7e50e661c9c06484d709ba13849e58eaa8fd71e040e781d101b61a2c34a87eb1d423acc37385c91d691fae3c081cf03a2036c345869502aa225473886e71ce617269fa86668223057411181d1039e06bc0f3885910ca0d2c1d98781151229d451c8a8713fe044444a8e710b1a1b9c53e93ff1ce504460748a890d521b3c52683070cea317c007800d0222042c3ee879103c61edc3ac880f102219fc3f586250c36172262fc1e7063e216a4ffca7515123a84759858d0dce29f49ff8eb48447079c42c886506960ecc030815d063e1b3c93b8109022a2b245448a4d14ea28e454383070446216c7168c5f13fe04e262fc1c1037e49741b18bb1904e1e6e410879a93ff00e439e881d0e6e15fc093485b80c203a40d981e302724cd43ac422390b221940ae8ac91472216c3678a4d15121e0433a86d50da2394c07482231cba0f841378385272d088e0ae87811ca602740f383b30cea1a5c34583c5165a0d1c44a8e55036a0e5c11182270a02078c72d89ff0eb52b2636a9277022a06b405187811591219642c815d0f02079c36a86970d161b441f28341039e2cb44324ac99bf638a452ac15b1ca5219633a82731d8121660ae867510ca216452a8ac9076e09bc4908a38959329d43678a4d15121b443d787b510421edc3cd882d06c619dc37685890b1a16f453e486580e21e0473747ad819e0c0232dc0711cdd05760f386750daa1b443d68e7d10ca196c73a815d1b8e09a473f8e7906560cc474083e11ca2055442c415d90ca1eb473e815d1c5601a4026808702024fe4744866d1d1d196e432815d1c56196c6e38069009a49ea32dc8650f5a39f40f386750d161a541348e7f1cf2196c1988e811ca23a2c2a8855302b2072c27a933d10b1219633a815d1c561eb473e886504ea371a432c1731cfd1eb60ae8e2b03ce1a5c34586d10d2a2194034804d01fe022c043817302de05941a087ad074e2b247468553088a11e459d48659b8e2ec4a0c8bb103ce19d434b868b18be39441a0834906960f4c73a815510c9317e5d881e70cea1b5434b868b18be0cfc73c83d304ca39dc0d480f927b1317e0f383311cfd1ca63d58728989b1c5440e873d02792166367885897631eb47408bb106011eb634586cf0d2a0eb40e987ac97731dcc5dac7e50e4d2ec674586d10d9e041c0818e891cea17042d78ca11b4e0e346704b539cee2b9e07c885d856e0be20aec1e70cea057473f834910ba05d46e382751cfa2a0608183008cb70cac1e4865a93ff1ffc3b8828490bb1b5409081a68f330f2473e415d9cfe04840ae83991b8d05763cc815d03ce1b3c5da8bf5177228e41c681511d020cb4728479990ba1e646e3485d90ba0574490892382be3a2a490c6cf1512293452a838d272d21760ae81e70cea1b3c73f87991b8e09bc1328e7d1cf24aec1988e811ca2054442cca89149a0e3452a479982420e6603486d503564d8c5d0415d83ce19d473f879914720e6473b885d07a639d40ae8e8a8f3339fc09081e70cea21641cc8e770f32217673e82631cf20cc472881531d151e6636a83d3034d0e663cc8dc71cfe0484573839890b31e646e38e7f0d9e293442c8e7910ba39dc9cb8385073121760348675045a098c5408e7d250e48ba42cc85b0d9e293442e885915121e646e38e7f03ce048418f867506620cac7288e81037e4f341cb87430ffe1dc41cc8e770446089c14293171cf50e6636a86d10732481c91883e08f33079c73f834b0cea1e64432c62b150d1e660a8815b1ca239d419883d30cb739e41348e7c8733048436a8055035508ae22b8e8283cf1b541cc81db13fe) (q (ReplayFast.packedGroup 6 0x26465687a9038a073c0d780db27ce199c04c8cad00c217ac9a485fd1e863a9c5cd8efca7cf3d3c75a8f0717370b5c9904b0581ae018412c825f041a17ac9a48b0504e63b6a582c5fd04e63b2a3d4c245030204440e281d1039e1e040d780611cb2394c7318e71195a03a4a1c8e5b012e0b5c064872b0e5e207440887150f7e2c1418f92731cd618c473987a9173549ce06d80d701a6018491684a71cd200c41f383f104c239942f58d5788ae10e2582c78103a239c4a1c81cf1cc6091472c8cad1cb60b5c0e28e5301d206bc030809701921cc43ff87a70e5e20443df872b103a1c546ab8b9b1ce61b9c1cf83b5160a3972714c5eb04b52e6e06d80610cce17f42f58e6908c62e6a6abc7811aae09d472e4d578f0207447389439039e398c1228e59195a396c16b81c51ca603a40d78061012e032439887ff0f4e036c9528b05835e033c373839f10cb0ecc18047a98f02091472c80d7251e09cc72a4245830204440e281d1039e1e040d780db00c21a5c34586cf048a0d1c71487a91ca6398c73880e905b650e4432943b160a03246fe872b0e5e00dc40e88110e3e1d946ab82651caa317c72d820b04aa17ac33380a51ce609f43738c089aaf034c36792b7049a4d4c72d48658f02073c3d48e6305b6071472980e91c521a5c3458245068e060408880610daa1b441f08e5d04d20ed44868d568f53071403887a910ca3136074938f1d3521963d48e29030204440e281d1035e036c030886504d2099474d92fb28521ffca1848659c5207140e88781035e036c0698061189a0b6c4698a5502aa38b4759819d1c02024c93488650ed149a606986cf256e09349a98e9691a7018446987e50ed20934006800324d11ea671481c503a206bc06980610d9e1ea462682db24e64f9c759815511a61f943b492b7049a4d4c78248d380c21c743a288d2a4e71ea462682db1c5207140d7806101d20384700819d24f638b474b815102164adc9398138a7cf1ea462682db1c5206bc06d8061287e1ffc3988767049a094c00593e6a8931394951543f8f5231347148781039e1a5c3458245068e50c4a1f8acaa6634cc4129543f838a036ca1f4c4d9c52073c0e281af00c2501475080e902aa313403c47a9819e1ea418054478d9e31241c68bfca8833aac9168ea6a8631d0c0d7806102aa04f23d4c1c504ca510c71481d1035e036c06980610d9e0ecca1882db2882511c75c8ed924f60a5470282050cc6024c3d48edb0dce0e7aa23c1d118be3c1462f81af01b6033c17e8663056e3c1c70484e50dce024c064839f0e621ffc3d354459d2e317c7495443819e03a40708e9327b23802a20c2db1c52060408881c503a206bc06d806128521ffc3ad87a7073e4e7c759943f8dce50f63318eb4a73f06bc9cf54319c52060408881c503a2073c0d780db00c23a8476280e902aa317c77c94290ffe1d6c0f14e29830204440e281d1039e06bc06d80d300c238a419094311d423d3413482650492092c0748f0d1d8a317c77c80970cc63d3c272863101923d14397922d094e20447a183e70f7e10fa714c181022207140e7878100c21b5436886cf1ca6398c07482db1c520f8497c8269076a355c49c83951319355e3c081c51ca6073c73183b503a239c4a1c81af0d9e4ac414b87131cb609f46ab8c6e9c531e040e88e712872073c73182db038a394c0748181022206bc06d80d300c250ec064872b103a1c7c5828dfd006e029c05284a9052e128c3898e6b1cb618c49524b058f0207447389439039e398c16d81c51ca603a40d7806128760324395881d0eaa1c540ce8e290072056c03c8265160950ee04b80931cb649ec6fe543989ba1384735922d1cd150c60e281cf00c20c84a028ea101d2055403c87150e2e207440f872b0e7a1c84a1880bf059e0b547868ef90e2649ec14b80a51c2550c60e781c51d4205540d78061286250de71f810b027550ce26e80c8a863073c0e28ea101d207447a681af01b6034c030819d1c26024c06484dd09ae13849e58f44a5f33c341908e5c960b07143c081af1caa394c97c8b04a85706bc06786d50da60b2474992f905f150a616a820b012e1cc43b380c904aa17ac32a86672851217606f80e901c239d46ff83d310b950a69518f88a8471b3ca045421821e06e404b835f064206243f593350e99501e6098c6aa5d7004c06492eb0df94ffe39982830ee71f943b94f3982c23ce297dc6cf1d7a4bec77a53f984161ea41cd839f06be4fd637394228f531e943d488110fca1d94399825527cf03242f584e50cce4a8a9d5d3ab1d1d317e1078c5ea79b129c76753ab86be3c1a99ec4a71e2d1ee640887b8a62f083c16352ed82264f72957c7ab0f894a1e1e28300a4f7026c36782af052149769b480c8a4a70154159922f841e08e2758c72d019138c61af8dfb81924bb40c44d7b81d2038474a81991c0d3386086810b1cf21e0472c4cbd9dea0d7c7864cad813e140263dc0f905f1317e367809f05560a4a52ac15114a92fd69d581e2917f083445f4b6d8d261a2ca0b4a4d86be062244cc06101c22262490c1511c792266052807b10b34e9439147eb821e04e23aec35f050519d6367862f839e0eb22c5c0970505044634b868b0cea079c0ae878112421fac44c827502220d1c0e78b2d04da3b7a088c67503ce1d740ae89210fd62fd444c885900e2) (ReplayFast.packedGroup 6 0xecc12287a919c138b698787149af7034c36782050416504a3fec4691e951ea60e786cf063e0eac1908e81021e055407481af00c21ea43fe81e48f531b540ed81cf03521b3c18f83ab06423a040878155035e018409d873d103a1c543d48f4b08a2168406d80cf0b5e3d1c234851909823cfa3d4c6d503b6073c0d486cf063e0eac1908e81026e07642c4815501d2018403d8081007609a43d492f899c30ecc3678245063e0eac0aa81cf035e018473c8ee3012a043c1c38c4d83122d4e96c874c94ab00dc0524251839e06bc0678a8704a20c0473e4251835e2a1c128815501d2018404a87eb0e7a1d0c40e87ff0e2a1cc43b387ad1c1a295401b826500f12a1e0aa80e904d20b3c469438f9e0e317c76d425182aa03a40d780cf00c20e3c04a87eb0e7a1d0c40e87ff0e2a1cc43b3825104d209941808a55835e036c97d820b05aa032412a93390bd609863338f24848b0ecc0ed81cf0daa06a4122838f012a1b540ed81cf035201840aa81af071e1fac39e881d0e2a1d0c3ff876704a20994134874110221d340878261031606242bc87a925f63c8413b81d719791ea693d8ae71db23ae40eb94211d8909460aa80e9035e036c03088d300f20b3c16a82dd000600ec97d825124f617ac3338f06871f055407481cf035e0e3c46982cf05aa39f493d8e7a871f073c13482650f5109860aa81af00c209843ff8743027909860ed815501d21c6c1c782608f532d4c73e438f8ece1cc436a81db039e06a407481af01b6034c03086cf007a0e3c91684a3258e12f40598f511eaa0a4426a8efb05aa03221c7c03b00063b3c3d48269071d1ea60aa80e9035e036c03088d304a20b6c16e85eb1e8a199c38242618daa073c0d481a700c201c403c807b04d209941308ecf071f2b9c78b426180a6036c069922d0946129c25e8ec701664a0a122c6d503b6073c0d4815501d204dc0d780db01a6018473c8095021e1fac39e87430e8220743ff88110e2a1cc43a6818903160914774922d09464b1c25e8ee71dd63b9422e803d00f5091604a81af0d2e1a2c2bc8ef103ae0d1c7718c130712124406441cf835e036c06986cf039e07440e282450f5209841c78d7b1dc63bc474a944d28723b743898295052e00c42538ee9013229541da8edf286249ec3ff8e070e4a029252ac155289a35ec0f1885b0eb633843ff8e330e4a067421dc0a51c0d0e3e0e8878101b632b41c78a5527ce10ea52ac68b0d2a025c04c85c9a5863bfa21dccad038a07440e78781035e018452a8ef91d2e03a42e4843b0191172665680db0d161a5416f85c91e0d10ee3d481c5195a3a5c0aa843a94ab1ea40e281cf0f0206bc030939f189a29540aa8ea11c5a0b5c01b80c90e56207438f80a5052e0a745438e92989b4e7c13087a9039e06bc0308c4d0002501409c82d7266d4e7e070942a989b0714038939f189a073c9cf943f035e018421d80c8a87f0b5c1668f0ca73f07440e78781035e036c030868b0d2a4e7ca15843b01920b5c16c85c91e9d10ee13087a9035e018421d872e9c5b38040ce8e2ca857060408881c501b603a40768ead1c024b1ca1f8eaaa73f32b40c08111038a06bc03080a301c24e7c14b827b053a0324395881d0eaa50ac543c20d150e08e29cfc0e104c21ea40d78061014a1c8c21dc8110e8204f21c7ccad04c21ea40e281d1039e06bc06780611e9a3acc78280e902aa025c16b838f01921cac397881d10221c7c3aa8741273e04e41d983b50002042c7908e4d05f2067414b80a51c450e3e0e880db28ae3ddc9168f6b09c6198c7c442618f5209140e281d1039e06bc06d80d701a6018418f838f1de23d347598cad01d20554782809705ae2e6c76c803b28a64c8403c8715103a1eeca2b8f77245a129c7b5803107ce0fc41308f590bd6115c21d545781b6136c26f8f6b1f1251562fe8666a8a70e3c0e8831f048a3bc45cd82731db12c163188f76871f1ea412281c5039e06bc06d80d300c21b3c5828d7b1dc63a540aa939b289a50e476e8713052a0a5c018820f094e3adc7748099071e207c39080a51c0e49ec76f83b505a2514613792b0871f1cb43ab80c9071e078aa1cc2452736073c7718d7b030204440d780db00c2025c16b80c90e5e20443df94391dd218c4a27c6631de5513601b80391c0e06747195439848a4e6c06d80d300c248b42538ee707ce0fc421b84571dc92c1606d8b0527cf139433192a2960b1ea40e281cf00c22c143dd881d0e2a50e401d93e7289a3a829f3d43900762c143dd881d0e2a32b43d481c500c24f9c74b944d81d205541398078a8970b7c78353e7a8722c143df88110e5e060408881c5035e036c030809705ae032407493e7287f18c4a1e5439960a1efc408872f063e07140e781af00c22e6ca1d8ec51d26025c16b80e901912c1618f80d7160a50e494780db01a601840388ecf245a129c76583e707e23b1c21b543b995a2e6c75c5439960a4f9aa14c0db01ae034c7a2922d094e3d0c01883e7262209829f3ccad063e1ea40e281cf035e036c06b80d304b200c42538eab1e8a3bfc04b82d727cd2c16656831f0f52060408881c5039e06bc04c8b050c623be474b82df17363ae49f3c27326412e6e06b928e960b0c7c06b8061160a2e6c9f385eb26924a642fe928f1d954a6618f80d725314f9e06d80d704c2199c1068eda9737))) (q (ReplayFast.packedGroup 6 0x7541a38e631ca23964123826904ca397472a8c5f1cb60d7c9f28e730492092c60486531809092612281d51cb2091c1348e5d27ca073c72881d71cc6099472a8c5f1cb60d7c325809505b6072c72980e9035e018436786590492195465546599ce61a4c34586cf0512329c3b68609103e48b43968e6b09be032232ac1d5048a4f943238e7284931a4c3458e730c1218c49168e6a848f09140ea8e5903ae398c0e58e530d2e1a2c1a380db048e304c38c92a50c96073c728809505b603a40d780db00c209243b487e50e661c74064849109b2138c9ea8e6a84930b6c367824d070e0e4456e4247848a075472c864b039e394404a81d71cc60b6c0e58e5301d21a5c3458347035e036c0308249049e17ac32a86671cba39cc2f98e69245a39ac26f80c90e561cb440e881f0e3e1db41238e5b06be18c414446558c96073c72880951cc606bc36a86d105c20f84a0e93e51ce61954943464b81a61b3c102820b052a396a124c061048a07540eb8e63039e39440e58e5301d2025434b868b068e06bc06d86d50da21da43f2873304920f84a0e864b254909260ea82450396394c07481cf1ca2025472c81d71cc60b6c0d780610ed21f9439980c90eca20443d2876f0e4e036c1238e5b04160d7c1ce82890cae4a92123c1cf03aa394404a81cb1ca603a406986cf052249ec14b8a551bf9091634b868b026e0914123824915960e141a38abb0642196442e813719ae216c5da4cd7835e0c8416d865910ba043c03081cb24d12fde26f84e328812ed61c281cf0d9e076479d8f2107a62ed45fb4abb848a091c1248acb064204dc34b868b070a0d1c32c885d00c20b8407593e510b6335c55d8f8899af0c8432c885d070a1b5436881cb07c238b255dc09505b61b3c66b8f0506be2aea66bc1af01b6034c3678295052200c414b84a72562137c7bb485d85b6073c0d780db01a6303ca0d876510221e949fa839e8cb30c8416d81cf035e036c030826904ca196473a8c0f1cfe39f473b83d318be217448693f91cf51966132826906420b6c0d780db00c21b3c04a8cd71d36510ca22820b06be30241cd87a50f4e20443ff87650cb20954a078eb499af09a40e5885b25063cec1e98f209597091c1228acb1d42335c1348f291e1a0f4c9f34cd7839e2b2c74082451d42091c09b93eb258609249c981ef19ae4f947a74cd7839e3a0404a8d7b026e06bc03082dd09ca4a1c97c92e7049e1da43f287330f8603249cd80e11e8a384c2bc927b19ae4e363188ef8a5cf17cc7a1922d1e8a15e4570528785ba018407580c90e5e20443b2824f0c8a4e32565c137048a4fac9618247039e4e0473a8acb25ce073c73a8095035e036c74f83c51d3603aca1e8e9b09ca4f3c98c8e969597033c1348e9f250e3a6a124c245159609249f5c1cb03ae3a829f3c0cf06023c329cfc44f08a201f29cdc0db01a648b42538f4307ce138421f480b9042202c33f53939af6043c0d7806127261d14126539381b60b743318f4ea5cf091c122813701b61b3c9c083ab063e4b9c16e943ca5cf018408781af24d349a43a2c7690fca1d1409f52c39e9a4e047594acb8766091c1228137039e1a5c345838506420d1c42d8c0f1c5a4a0c5654bb5812a0b6c06980610d9e0d7c7828295052249ec10282971c4609340708037014a2ed43b44acb8d9e2b2c1c68abaa507033c13483011e4138b619082db1c594996105835f052e0a0a716c1cb021e06bc0678061027e1d0c3ff876724d209a41808e9a981f3a340e58e7490b71624124c137252d091e1228137039e1a5c34586951cf23a549c081cb068e3b8c778824704921c663679447070e0e4464d424781b6091ca2743938d9e303c66d839518cd091e1228e9503963bc409b93811dc61a2c0e78e790d9e1a5437382471dba0d7c64d82498af24b0c7744247848a3a540e58ef1026e4e0477186e705be4e6c0e78e79012a06bc06d80d300c21b3c14a82910062083c14b84a71d6e3ba42bc8cdb1dc20f4c76f80eb28a109161228393048e092438c831f24ca3b8238cc2450726091c9c9825182aa216a124c393048a091c0ed813701b63b7c9f5934a848f075c0aa80e9039e06bc06d80d300c2094471692830eb21d6c40887ff0e021c643a0873125ce01e41348249048e39f47908095021e032400984dd07ce4cf2973c155035e0184000813aa507055407481af03c538b6128831f03ae055407481cf035e01849328e7f1e76043c9418ec11c5a3d52941c1cf1cfe02540aa80e9035e036c069806118be3bdc0f192e705aa1d6c06487ff09ae1374270872527963cc2128c1cf035e2a1c96c8e7d1cfe0f141284f5580c2099401d8078872709140aa81cf07264a0c7aa8e80a5074a0c0d78155072603a416d88d304ca2a1c09b86970d160d1c12281cf01b61a4c96c81111cfa39dc62f8e7b0cc63a3ca008631245a4de4304930f8c8e316a96cc1551ea931163248c44a5070e4c0e7824502aa39e47aac10f10b51ea61af839a872709143d48ee31eaa381c0e78e79048a055407481af01a6018436781e319c21d6c1c9835f0ffe3b743c18295052249ec10782971dbe3adc13782f49eab073c73c8095048a055407481af01a6018436781e319c21d6c1af87ff1dba1c94763c291052e2952670c10f012a31323d4c1cf02aa03a40d7806106423a040878a1a848b) (q (ReplayFast.packedGroup 6 0xf9c1f8843708ae3d6a2e4c061039e01cc32d811f195a355c3d2870d035e036c0698ad90b9218c495280c90e5e20443df92b523fe3a1c91684a71d0a08ae1f383f1045610da95ad2a501b6034c03086e70ca62b740e58eab245a129c75383e707e210e422b8ea295bb036c06980611eee48b42538f6b07ce0fc456e52a597ee139495251ff86be196c0e78073195a1c340d7806101921cb43978731103e20443ff874b0f7e1e9c1d0831f256a071c8ff92c3821e062295accad0daa1b4c3678b9b1d260b0c939c29916c947fe03992731cd5172638681af0d161a5474b8e7b260a071c0e580c91e0a1cc43ff87e11596172256cc70d035e0574609831f15b23a5c98281c719d74f0c72d4ad9835e0d7c8ff86e719d62b643b6881f0e5a03245fb92a589c6072c1ff4e2da45a3dda56cc6cf050e0b9c56c4ceb8d9e2bae2bb8c968f4b32b438681af0cab4fac7508e811e9a071c32a8e630192043c396881f0e964c040d7865501921cbc40887bf274e50a232dc07301b6198c08f865b076a19ac7a7465b80e6036c331811f0da21b540ed83e115d632b46ab81cf0da61b3c716865b1d1e3c1c5ab82c3041a01cc65681cf27563a3c0d780d700c2096479e831f06620e6c73987a502aa043c40893068cb7073c0398cad0e1a06bc06d80d701a6018467592b104de196c12c943b283a00c410686312799196e0e78073195a1c340d7806119d6032439887ff0f4e1cac40e875503b60c7c1cf839b0c8e05741af8ef703c60cc432d4e2d839e01cc656870d035e01847408f4f19d6032471692b099d719243278cea95d7036c33182ef05d64a945758f4ea54b0bac17786cf159a0bac17780db0cc6073c0398cad15d64eaa716c26f0e5e3b1471688111736398c3a0831f250f05543f547358e6a3db426d8f7aa5073d340ea8e629dcb1cac0644b57876a0d7c5ab4e2d9d8a3ca41988b9a9aaf50fc1688ef880e7036c331807299af1c3473d820b0c95217626e84e1265d1c761af8c908cab13742708f45245a3d0a039c65503a601cc122c24505ba0b7c77142459de60b6c7a740738e3a19540e381d3048a073c0d780d300c21b3c0398ef31d1e3ad47a78f8925460254064872b103a1c5442e8f07052a083c76d8f5502c23e1a42ec1cf1d1e02540d7806125460324396881f0e96036c069835f0312063400780010af23dec91684a3094e3db425483f126d63d6c7138457258e4bd47c140738e3a19540e98245039e01cc7788f4d1d1a2174782835f19ae137c27183ff87fe3dda66bc85d1e0a082c0e78e8d012a06bc06d80d300c20324396872f103e20443b687bf051218c47bb922d094e3dac1f383f10be62b766ab8f5890bb073c7468095035e036c06b80d300c21b3c14a8031040a083c2538ed91eee099401d84df0c9603242f585f30e563dac40e8bb480e71c7432a81c703a606bc03086d50da2139456e83e100e6335c04a80c90e5e20443df885d1c5a3a547718ee91dbe1b9c7725269876a336a716d2691c5a09a413292faa4d31b4436a81d3038e0f8406986cf040a081c6bd829525f61b9c74b8eff1dcb0ed42bc8cda9c5b13940d78061012a032439887ff0fc21cbc40887650da21b540e981c707c2192c126831f24d21b9c7168ee51d5615e438c526989ca06bc7a285790c9a1662716c6e71dca0ed471687189dcb02542728cdb250e38b62bc8f1699af1b4436a865503a6071c1f084e5039e06bc06986cf1cf23a0473a8e7d1cf61b9c13483b5052a2634102928680e71b4436a865503a6071c56e83e109ca073c0d7809700e639e47408e751cfa082c13483b5250d2b76272871d039e06bc06d80d300c22b740888e7919ae1c3473d9401019218c491684a70e5e4de474283e707e2204474187bf1aad335e0e781af01b6035c06980610d9e0a5493d8c5f006208146ff8e77012600dc13280c90c961cac2f585f3103a3a145dac715273d2b76272871d035e018404a80c90e5e20443df807310ba1cc43ff87e10e56207438f865503a6034c3678bb50dce2b742bc8eff052249ec14b8a551c392ed604a80d30d9e3be4148927b052e29547094add835e1662565c6e70af2166255dcef91dfe1b9c2bc8d9290bb036c06980610d9e1224253803107ce0fc414a8efb1dba2b2c9e9407389ca1c740d78061012a032439788110eca1efc396881f0f921d2c395881d0e3e19540e381d301b6034c349868b10ba48b425184a70c1212a41f38abb07e213f49638add176a01cc9e54bb5812a3b94703803d014d01ce04a80610be64d4421c807308ae4dac70a4add80c23a547538ea3159717cc6ab4abb81a6036c32a81d3038e13940d78061012a0324396881f0e961f2442e84a707ce48b439788110f7e2aec74a8ead1d4e11749a34abb848a19540e386d10b7e034c06d81d309ca06bc030809501921cb440f874b0f92217425184a9245a1cac40e87d10e3e1b3c55d86e706be32ac65285ad279617cc7754abb9e8e3d0c2d6845d0a11217604a84e5035e21747a28579049318c4124485d8d9e1b9c1af85731935196636786591d41216e3188c968e3b19540e381d3048a073c36780e901d603840768e751d423acc75a8e9b1c023ab493d92c71d2e1966755835f0c6215e464b4655848a4a5a325d2b5049d092624d8247801e062a122c245039e1a5c34586cf03ae) (ReplayFast.packedGroup 6 0x39aa9e6c261039e01cc656870d035e3a9c73492df82aa4b7a9cdc00700e6073c0ec92bb04c2036ca2a8f2ea56701cc13092a5195a0e6c0e7870d035e01840e98e2906be0b5c064872d103e1d2c3b693e5031200341418289052e4acc7b58f89245a2c12959c1cf00e632b438681af00c2032439887ff0f4e098400380cf0af24a84373939b07394a9606d866328923daca2b8e2c9c533d0c7a6922d0af23d121cdd3d30af23c12130c1cf00e632b438681af00c24f9495282611d1e39ec9e682d9019109861cd93e500e632b436793d504c238a464b92b303ae3be47a793e70c623d12959d2b3260938a69ea826125660e6c0d780611c52075c9f591f71cc538a69ea92b3254a4f940e78073195a1c340d7806103b202f471480c905b24fe49fac10f1cb538a671493d5a5664f52130d2b307364a949f281cf00e632b438681af00c24fd413080c928364c12130d2b30736001c0e78073195a1c340d7872d103e1d2c0c5810f04c2398a9fad2b307364a949f281cf00e632b438681af00c2061c9fa80c927f2506e0eb94139df20b647a753f980e632b40e781af01b6034c03081d9017a0b6474b8e5b1e0a15e456e8eff0e86129c3ff83e707e21f0421b84571df54fd61cd81af0e5e20443a08e290b12075c9f5931395ba4a0a714c72f10221d04395881d0eaa4acc0038073039e06bc03086cf03b24aec74f8e291ccb05540f193130fd538a695992a500e6036c06b80d31ce215e473584a71c520fc473252b387364a949f281cf00e632b438681af00c204dc0e992831df23d3c16c80c90e5a207c3e493e725663d129f3c1cf00e632b438692a5035e01841cd93e51e9e3be416c80c901b6035c06984a71c520fc479f4ad995ba39822ccc6e70b310e6e03993e5039e32b438692a5035e018470a80c9279a2b641cd53d583964c129e6d2a527ca01cc0e780db01ae034c9c984a71c520fc4741439b8736073c0398cad0e1a4a940d7806127ca385406487310ffe1f8439788110e821cac40e875527aa3c1c7808e97279a338478286e70b5a16529eac1cf00e632b438692a5035e01849f28e1501921cb440f876d0e96001c067835f03120034141829705f94f361cd81cf00e632b438692a5035e01849f28e1501921cbc40887410e5620743e8875501b6034c7808e9708ba338478285790b5a3bfc284933d8952128a997c15102752b76030815502750e6e0e78073195a1c3495281af00c24f9470a80c90e621ffc3f0872f10221d04395881d0eaa2b749c9839b1e0e3bfc99e8e9719c24cba1cdd3e515ba4e4c0e78073195a1c3495281af00c23854064872d103e1db41af839b05060a5c9e6439ba7ca2b749c9835f039e01cc656870d254a06bc0308e1501921cc43ff87a7000e033c06b8205195a385412c831f10ca0e6a9e6c007274f033c17e539f84be0be418f83b307354e6e1d982f8a72701cc65681cf26bb04449a3d4011d1d126e318849a99c3073c0398cad1cf606bc03081d51cb605543f58ce1070e078a99ec1af03964cbe5658f049c2b0b5ca254adda54a4f940e78073195a1c340d780db01ae034c03084890946129c25b92c709522b747838efb05be38a40644add80624a940e78073195a1c340d780d700c20b5c0648add1c523a0c70a8037260e4dac0e38ea2a60f1624982c43326031a2c34a85569c531cbc40887bf07ce00c403084571c5210e256ec1cf00e632b438692a5035e018416b80c90e5e20443df80d72602072c7148adca603073c973c6d503514ad618f8258a54b4f940398cad039e06bc03084e309c23a3c78380bd1f123d3c0e581d506be3ad48fb8e72a547129c77f521da5763cea130d2bb1cc1001e03981cf035e036c03080071cfa098478681c903a6075c08f8e9b1cba3c84333945502aa043c2f58f1308c6138409d921d0879098600380db04c24ce43318f2484c301cc65680071dea073c73e835f01b61b3c1308f13245a3c5ca2a8f25253318c457551ff85ae0d7c0078011031e124c1444261839e01cc656870d000e3bd416b81af00c2032439788110f7e036c069846304c210e41f383ed2679098606d85eb0bda09828fbc15519c12e6e018825895b310cc3458695038e072c2ab400781b6198c003465b84ea118c32ac06126b91726385843c800f196c0e78073195a1c340d78061023e355c32a85c900e632b408f8d570cb6073c38681af00c21b5436886cf15b21e9406480070e5e39d474b83e110220d7c6378c6b0f7e18c495a47a589be4a92003c1cb0cb601cc08f8cad1aae172456c81cf0e1a06bc03080c90e561cc440e87ff0efe1e9c00386e7181e3c141af839b063e2e6c3d28ed8800f073c0398cad0e1a047c6ab81af00c2032439887ff0f4e071c2e4839d000e396c1af8e50800f073c0398cad0e1a047c6ab81af00c2032439887ff0f4e17241cf831f073a1cac40e877f0e2a071c32d8ad9000e50ec5cd803b04de0bd403c938702a2067c71a4007839e01cc656870d035e0d7c088827d173647dc0034ad9839e01cc656870d035e018475a8f072756072c7c492a301921cac398881d0ffe1dfc3d3839b25321e96137829905e917260398cad023e355c32d81cf0e1a06bc06d80d300c21e942e48e8f1d6a4eac0e381cb1ce63e2408792a301921cb4397881f10221d2c3df818f0af23dec91684a71eda))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc397874301920b3416a8f211de20f2419d8eb3250e39920c1c0070d9e0ec418f8f7f01da02540308501052a3bc4102820f1db2099401d807d0e2a207437c801303064f1aa1cc65909ee3dac22e83ed01aa134c076809500c206ec0e78f0505ae50c6064872f10221efc9fac439272717ac32f41cf80c21b3c28082951de2083c16d81cf1db14a9607580e11c194a6e07584e10be2196a039c0730191196633186590af21a2c34a84f709e64fd42ab4dfb87923c5a32cd3bb0cb13386367809f052a008c9c94659a7f2196416b92a50af206f4670809500c239947b8810f01da135c6fd46598af206f404a929b0cb202842798025094d4a969dd92a4a8533874163829b16ad4e4e36a86d30d9e027c148829501ba083c9c952a580d6338432c82d727f215e40de809500c23dc407684d701921cbc40887bf0eca4a9433385eb28523d7ca2a8ee9285709b49a8542989ae504e030845d08794a9604a85791ee203b40de806109ae032439788110f7e1cb440f874b09ee3d7c22e81890e93003c21b46598af206f404a929b25ea4f4c3a48658a5371b3c7b88eff09ae027c2808295091a081410792a499c306140c3941319c239c400386cf25363d341d883ad063e0ecc1288eb324d63ceaa10c02501b933869fc8ce0a5470a642c84ce199c215e4a098187000e1b3c7328f4507620eb418f83b304a23aac9358f3099c315e4367835f19c2008c00f802501b20a549515413830e0614a09929b1e9a506e9d78f3aa78f3dfc04a84d328363c1416a93c6a8373dfc269809503021b549e78f2124f60f240d4529b812a1b3c1af8f05013e140497a82951de23ddc102820f05b63b64132803b25364eec7bf529b80c203b4269864b019217ac3968667103e13dc37e929b1ed5504e0358ce10af24fd49fcc4f30cc54fd67a293af1e6133862bc8185012a1b3c1af8ce10736027c2808295040a083c97a8f5f254a13a4331539381f60b2a97ac6cf013e0a5401884f3094d4a960308f5f1ee23ba476784f701da135c16d8265252f199c2f5864a99c30d7c0c2865927761d262708579012a001c369848d014213cc25184a707e2133c383c0f701b9123603086cf1dfe3dc404f850101da123232cd3bb09c215e404a80070da61b3c32c80a109e6128c253803107ce0fc426780a30e0e1d2414a80b88e930254076845d25e91c1e36782d101ba0a5407c8ef48cb301843678eab1dfe3dc4074809f0a02123614a845d1dd2083c16d8ecf039f0324132803b00e71cbc9d2807c800f036c0e7800701c203b40398dff1d124b1c331939280e701cc0e581c7252d09e671192c71efd098671392c71f0502e67828e091e0215e49638efe80e7001c07580e900e63a6c05c92bb1d3d02e600380e901c238040768ead258e3aac0398cad1d2e4f9475a86310d9e3a8405c835f07d6325c751848d0982321205cc00701d2038470080ed1d5a4b1c7558073195a3a5c9f28eb50c6203ac74d80b9039e1c34750865906be3acc0ea8e53021e0984749820d056e09e2130c061007608243838288800f01cc0e780db04c2001c742922d28aa4e4a003c261039e01cc656870d035e036c0308749000e071c0e481cb26264a94064872d103e1d2c0c593f927e92d4e7398f4f021e29361af818e800f1d2413081cf00e632b438681af01b60184367800703ae075498993e5149a48b467093f90e96207c39680c923ee502c1af8c9b192e2d4c32b8eb4a7f3062c0c6810f06be398a670c0db00e609840eb9313039e32b438681af00c24b7c67080c8a7cf398c7358ad9a3fe126a003c073195a2b649f280db04c24c4c05e82d9000e4f3695d8ef695b34f94039800704c24a943a481cf195a1c340d7806101924f3495d81d3017a073c0398cad0e1a06bc03080c90e5a207c3e4874927ce4fe49168ad9001e043c24d8e6a95b33a7c0e78073195a1c340d7806101921cbc408874115b14fe61308f2ea7cf01cc9eaccad1ded4f36396881f0f921d2c38681af031a062c0078b0506be3d0c7a7922d09363d12582c7310ffe1f8477c8e971e0a3c1c37385950b563c0a3d2c6e716091d2613081cf00e632b438681af01b6035c06980610e92071c0e481cb1c524c4c1cd92a506be03243968731103e1ffc3a587a727ca1e9491692c3a586399673885791cd52e6e7c4857925411e96656839b06be3db47b585790dce3d7c1d084a7063e2e6a3a4c26100e606bc06d8e6503ae0754989874927362934916945528160d7c8fb8b530f4947de73984df1cd52d4e03091f6949b07540eb8261039e01cc656870d035e01847538e69149a043c0aa8b52a73732b477e945525bd4c4e98982d705b23d0ca2a8f4ea62732b477c8efd28aa38523a4ce6503aa075c13081cf00e632b438681af01b60184064872d103e1d2c3b68a4d245a515467093130312003408782890e9239ca989ce6519c21cbc408874103ae16240d7818706be4c4c7504ce18e5e20443a0872b103a1d540eb8073195a3be46708e96949b39a477e8f43021e29323d2c7a51d691c064088700a5bf4f4c26f8f06a5673854a094e6584c2073c0398cad0e1a06bc03086cf07364a9495981d9273602f416c80c90e561cbc40e88110eaa1d0496f8e711cca3aca96fc073195a09841cd81cf256607649cd80bd05b24a9438681af0af24f349168eab25be) (q (ReplayFast.packedGroup 6 0x2544a3d82d709c613548fc84f10cc547e6050818309e2001c251809503021b548fc948b1f054f2e05084a707e2009425186d32842514c06e4f5792a202840c184f1094e0fc491680070b3e128c25483e728f60b5c04a81bb00c20324395881d0fa21cbc40887bf1eae1c7c2d093cb1ece11bc2844f5780c210dc626c46108ae3d5a4a8d47b06be06ec0c1809500c25264a3489511ebe152c7358f75021e0564626474d8e8220443a6818892a3060ca3d9499000e13442cf835f0d9e137c269848b092232144a889550cc63e0c28980dca94b0ed463554698866136c26a94690e695266a3d82d70376060c04a806101921cbc4088741293215dc7af854b1cd6043c09d81591ee9528e030949f021e04ec0ac8f86a9434ddc736549f9eda152c7394573837602542b9549d89ea13e47b65499a8f60b5c04a81bb00c2032439788110f7e1cb440f835f0aee526ca4c8436a93711847ba54998e9602540078188a92f034417e5495a6fe4d9aa49c061291210dc21f84610bd6199c7c3548989d613e47c1548780c25222a3dc1bb03060254367947b014213c42538031290e0a5424481810daa4f4c26a8f0129234b1ca45d1e30351521e27880a1094e00c4367829509e2028425383e7091201849e9948b0f7e204439780c927f23852a3dc1bb0306001c9fd947b290e138c39a84d909be4b7c037854b1ee2027c28091f723c64e741908eab150e520c78b5487a8f60b7c0dd8183012a0184064872f10221efc3a09487195a3bfca46948f9dfa152c72d810f02760564781548d995a0fb4a45c061086e1184781548988ba10daa43d47b05be02540dd806101921cbc40887410306506c21d948725f215dc7af854b0ae639aa97cc0611dce152c72c810f02760564777413d80c24be478f8e5d02b204f2a43c2df012a06ec03080c90e5e20443b287bf0866519c774937f1e2e09a41278011087d519e04a806101921cbc40887bf07da2954a338436a90b027c395881d0e2a01843678295041e3adc01d826f00fa519e2308eee94ab0fb403080c90e5e20443df94668877027c04a80610192060c00386cf18be49ec1488295052e008c102843b14aa520e36884f50b3e037408394818206170252ac72b103a1c7c04a8ecb1c3200ec052443b812a0184064872b103a1c7c52a803b0876381603085f304ca192a52ac72b103a1c7c04a8a551c09506e16f809503760184064872f10221efc77f8edd28fe3bf42a5941aa8ff01849a6547b83064fec1c286970d163c1c7bd809f0a023bcca3d873509a612442a58f83068e39cc8f18c13021e0c84a3ec2511d6951ee783809f0a023bcc1c282450376025403080c90e5e20443df94771eda152c2b98e72a8ef0fb4a3b947988c23e1aa3bc061086d51d639788110eca1cac40e87151e0e027c2808ef3070a091400380610d9e0e3c13282071eaa0a54126814d004600b418f8321029639caa35c32111a551a69dd8f70a8970b4416d8edea83715cc72d521d80c21b3c7738efd1e26027c14a8269040a093a246d3bb091915ce087827986424ca20c1c1830ae651ac9168f6b289609e41ce8f4d28360e867c4921d05b2138c04a806104164f1c2f994790c950e7613c809503760d7c1ce427981c203b413c439d9f120b649168f6b09c6028403080c90e56207438f839d1e4219b47bf92c709ce4cf4711439da45a51dc7c48f6b09c60b6403080c90e5e20443df946900da1cc43ff87a70e5a207c3b6800728423dfc1ce86f90bd6096c12f8205063e0a2432983a0873b0b6405083e70022129c14480d10c8e0e72a34cf891ed6138c0308ef10be610f2a25c1830ae63e24a35922d1ed6138c05080951e0a140477882dd0be6512ca348f4d037651d2a25d44b28d551d605085011de251dc9168f6b28ea1954a3cc2691e4151de9168f6b08ae11747ac84a11efd51d69168f6b0142001c0e7942108ba3dfaa39c5ed194d51c67788f890d261a2c3678f6b28df1824a36c5f3194d51ae2b985771eed4876778921d023d4f1e00386cf278e0eb2a34c095000e0184367809f0a024b34778829507620eb414b82dd040a083c18f83b31db2099412687690ec21f9440e87330efe032417a81b11e420f2475954678be610fa99ec29b267951963229412a67b4cf4a235463a8420f247565461824a3b82a2fcf43075a0f14797545d800e1b3ca27cee3289e0eb2a2dc31f076150860509420a8b30fc4a29c0f9099d508627381072842129aa28c3b10676155aa27c3c51dc13d3e05e8f4e90cb01847798f6d1e4a3d6c134803d08ae01f21ceccad1c2a21941ce544b8142001c36780df01d6038407680b9052a008c06e84e71e3649ec7105447806e02a26fdc0e901d637ec755544587a63cc2a21c4e914815106068830099573dec349868b0d9e18249bf8caaa87b19b478b543b9ee21b4436785bf1d5616b46524bb580c21b3c04f8501052a3ba40118031040a083c16e8ecf0192099401d872b0c9620742f58bb526fd50e603092b704d23cc41e28f1683074fe49dd81830cc51966269806107da196237cc0610cb3117421c41838cb23ddc7bf80d509ee3dac1f6845d28723d340c18f050df2506ea0d931ca7eb4adc9c987088df31b3c00383b108ba19647bb83ed09a6018437c93f4a78f0f1479d46f9863e3ddc26980ed012a01843df87c11022) (ReplayFast.packedGroup 6 0x4ca2a40c2451ead519e2cf86d126cf0f242e04f57893e060c130809500c22b5e7a1854b1cc63d2c08781b902b24b7224fc183030e098404a80611eae127c56b86631e9e047c2718f0d1e964f34169846103620584064872b0e5e207440887150f7e01ec002843695af127c7ab8433030e09840c1809500c21a4c34586cf287a3d3c30484e31dde38043df88110e5e03240d88185294e4d9c8f18e950be609a456b53678d1610cc34986091dd617cc9b3543d830e198a9e6cf4723c63a8224fcf57030e098424f866328ce3d3a24fc45d09aa3d5c0c18007030e167c2d08261012a01843318f4f1c024f340c280c925de127a9e6c68b08661a4c30493cca7871f0c3f28769281e093a7abc4330306001c0c3859f04c20254030868b0d9e1a547ab93cb2786522c3318f4f0e6a517c16c94b501925204a1e8f44a96b060436781b127123a84a55c33b076152061f6806d000e0184368872f10221efc21f85eb04b600a4a5781070b81517e656868b0d9e1a5477c943d87620cec2a953c39eae001c0c393cb195a098404a86cf09aa198c7a7943d1e8a3bfc1e483b105b23aac18f833b03624f0c735543d84c201840c38183000e167c2d08f5708ba198c7a784d509fa025436886cf07da10dc3dd87bf103a20443e8872f0a1212bc247943d019206144aa9481295d50f665682d90ca2382450180f9295d3d5e0c382610306025400380610cc63d3c271943d28be3bbc3df88110e5e03240d88f5729163aaca318ea0a917478c1e48f469eaf09840c386631e9e138c04a8007287a517c03081831dde1efc408872f019206140d887bb103a1c7c0c086d5091252aca4c80a3006e029c247948b1ead3bbe271843300c23bbc1f383ed290e4dfca4d843ca90f0284253545f8d9e0b6416e8245075a3b7477583c5013e041ca2ed29f01b93bbe2718061086e10fc23085f31ddd50f613081870cc63d3c2718183000e167c2d0809500c21174a2e849f287a17cca2f8ee305b20f2406481b11d2950f603081870306001c2cf85a104c210cc3318f4f08ba517424f84e30d161a4c3048095287a4d9aa2fc4330d9e4dfc2f980a1094e3b740188294893f138c219872b0e5e207440887d10f7e142421b843d09520f9c24f937ea8bb11741308433030e198c7a784e30d161a4c3048183000e167c2d0809500c20fb421b87bb0f7e207440887d10e5e1424247843b287b061406482dd28b910ee367943c830f09840c184f509f23d3c0c3847f08764f463368f128877001c3678261030613d4a2f818784c2060c27c8f4f09ea13ac349868b030e3d1c21d8f1b023e3bac30485f304d24f4221dc0070d9e09840c184eb030e3d1c1d683c51e69061e130818309f23d3c0c3843b28cf047ca27c66d1e1910ee0c184f909d6061c1308f4f08760b6422e84f109ea134404a80610d261a2c367860926aa18c497780c9030a50f69b3864d195d4d560308f171dd24dfc1349354a5df1cbc40887bf050f1174030944e830f09840c184f1287a061c7a292bb1e61061e0c3943d04c2060c27c8f4f08760b6422e84d101a2036404a806107da18c4143825b040a0a24977876e850f17ac32c87bd05fa207c14b876d050d061ea1e818309e2098400386cf030e519c7a283b1075a0f2418f833b076651fe75582511cd5519e268809504c2060c27c8f4f08760b64030818528b7032439788110f7e1174a27c3ed086d50f61308183087613c400386cf287a513c7a283ad078a3cc2a27c18309f21a2c27a86930c1209847a780070d9e18c465385f3289d50f6130818309f23d3c21d82d909e2134404a800700c21b3c0c280c90e5e20443df876528ba082c2f9865904aa516c7a2443b830613e4130843b287a32b408f8ef8a87b060c27c843b04c23d3c27884f509a21a4c345860923f206149e6d3670be619b476f51f99c02519ca1e4e0185a60b7476f4c87a6be3bd221dc261087632b49e68ef8887709840c184f91e9e13c427a84eb09a2025403086930d1618248fc9495190610ec93d8ef91dba0f2416e947f27ae1c2a21dc2611c2610ec1e481b11c01320e36980a3095e132c3678c85190e194c64151f984c2134404a80070d9e06148fc8951087649ec77c83ad078a3bda21dc261030613e47a784d11c1210ec70351f984c2060c27c8f4f09e2134477f8ee908770b7421d4951806e0fb425780a70e4620443df948684c3060c00386970d161b3c1c2895101be03a407580e101da529ca4c835f295a026c130847f295e4e448fc91e31d563a9c74a854b0cc60d1c7298eb529670c84a58c631180947e623f83850b121a5c34586cf1ee24ddca508eeb068e0c843318c050c623e0a23fc4eb09ea3d8a130c18312a203a407080ed295a026c07594a729320d7c06f800700e21a4c34586cf086647e4a5786632956098430492c709463bac25e85f3189a11fc63c54af80da03728fcc18309e247e2a56ce2123c63802a55c4330d261a2c36786630c1252a48f18eab1d6a3a54318946ca9533dc47c186311ead529e74d91e31e355266a3791e31d2e49ec700546f9c4249ec78054539e0e49ec71351f992a203b40c184eb0aee3dc27abc4330d261a2c367946f1dd525464a88f5723f2514aa3dc4d928d3198c9505453830613c433184f1245a12240c086d5254213649c88f630146522a8fccf570306))) (q (ReplayFast.packedGroup 6 0x1c7ab85a99efe3c1408385a89eaf06ec7a8c1250b313b1e0dd809500c20324396881f0e96049498c4ad7824a1a4c345860926e64d2c3e8c5f30fa1091e0dd81cf024a025403086cf01aa091c12280c90e56207438f8ad71d9613a47bf8f830dce326c1af8f011d8e51ba56bc1bb012a018406487310ffe1f8409286930d1610cc30493670376025403080c90e5e20443b280d5024a1b3c3e285f3192a364c1af83950dce3c149a982548f8b510c7c142478376073c04a806109e613b427b8f711dd63d8c1f682db01921cbc40887bf272610fa0e7c509048e3b8c0e78125012a01843e28663048a3d3c56b8f038d261a2c2198bb58be618243e8cd930c8e363a3e2c125012a13d427c84f11e863d3c7a285f307da19649d787498f7a1ca640f87c8848f091c284c4d109aa13642699468848f06ec0e784fd024a025400380610da2091c2cf8663048a0324396872f103e20443a5876d0f921efc3a082870a12528c97c806f245a152c2b993e70b82506c08185a9813e0372284c0070cc602540dd806101921cbc40887bf050e1cb440f87c90eda1d2c395881d0fa21c542cf85a11dce3db47b3846f0a1212a42d48f5f0cab028425145a9824a025439484af0936386493d8efc850f018422e849e848f06ec0e7809500c213d427c84f1048a032439788110f7e091c77382871dd1091e04a81bb00c20324396881f0f921db4395881d0e3e13c427a80d5024a1b3c123845d293a3d7c3e28499092a18c40028f50848f02540dd806101921cb440f87c90eda1d2c395881d0e2a13e427a84f1024a091c7af87c50e521252123c09503760184064872f10221efc396881f0e960494123835f04c31d240c74247812a06ec03080c90e5e20443df9475283617cc62f86550cb2099476741cf824a02540308261039e135c2d48f4d1e8606f49168f450cc609147a780c90e5a207c3a587c9048e4eba26bc4d709a60ffa2d4c1cf04c20494331824526e602540dd806101921cb440f874b0376049404a926518e648b439887ff0fc21cb440f87c90376049404a94751eae1b9c2ca85a91e062ed42828494a6e71a4c3458f6b1eda182437393731b25511e03080c90e56207438a807d0006192a0e7c261024a025403080d509a2073c7a68f43037a48b427b8f45048a3d3c064872b0e5a207440f871f0f924ebc00294471df2520631884ad0931511e367927b0522384c14b84af01514ebe24d84951df212bc93d8e129eaf3ddc782849524f612bc71141cf84c201840928f5709a202540dd824501924d2c76587310ffe1f840e7846f037613442cc8f84a6cf3bc42cc8ef2839f49940e7534b8e5a207c3a581bb024a025498cd47518e70d7c0c641cfa45a1cc43ff87e10e5a207c3e481250d9e073ca3a835f088a31ca0e7c1bb09a2035409280950b32073c7bb849b1e094996396881f0e9606ec123c125012a091a8facd870c8e360a765c1250d9e3dac7738f6d0dce326c1af8efd18be3b2c1328b209eaf06ec26880d5012a1b3c27984f71ebe3b9c16d80c90e561cb440e881f0e3e1d2c3b687c90f8a125400291ff1ea33bf493d82911c320a5c05447c585b6034406a8095095212ac2578f511c3249ec02b8efd24ca02d2394c1bb012a018400291ff00fa3bf41328c5f1d95098604a806109aa11741308663048a1f147a681bd0e511f161308663048a117426a809500c206ec394c0c90e5e20443df849e8e3b3b7493d8e068b9313f436885bf024a1b3c7c48eb528ea16b438e449f886610dc21e83e707da521c9bf8f7a84c3117426a809500c209847a68ee3037a127c7a782450be6172224fc4d5024a025403084f31e8a0fb424f86fba726196224fc7bd0f7e207c40887c90e5e125406484af05aa1236709927b1df1098626a809500c206ec130824501921cbc40887bf0e5a207c3a581bb08ba1354092809500c2091c21b426189e606ec06a845d09aa025403086cf030e032416b82db091a3b741f6927b052210dc70382970f8a12bc3949446830f0184396872f103e20443a587bf086e060e0dd8125012a003c1f6818f06be1232092c0070d9e060c130812501be03a407580e101da4f34a5394ad07920eb404d8ead078a13aca2e4125830604940c3936727f6047a0c3c1251eae060c00381870b3e09840c086d5291647d408394b9295d04967ab849f0306001c0c3859f0b4216240c080710d9e52dc3219481297a380498c91e3275e48b42a59389269639bc09286fb17ee4ce48fb810f150e2b7418f873d075620741d993e98eaa07aa37dc643012a0184064872b103a1d5400380710d9e0eb49f483b30df607aca5353af8d161a542a993af1e5d4c6604a8eeb1e363d8ca508269245a06e47b884df26324f3c78054bda9023d5c0c18007030e09840c086d50d9e522ca338107075a0f1494f94bb81ba52e604d81a8a90352dc321849f04c23d0ca40922d281552de0c38261287b198c7a75367830609840c380070b3e3d5c24f85a100e23d0c7a38f4b279a152c8f192790362398c0878add26774ba439e4f57830e098499d86631e9e13649b3811f1e1a0b4c7ab5367830e060c003859f09fa1b449b38261030e127c99d86631e9e13649898f56a67713f424f8183000e061c2cf82610da250f47a784d92902519c70093d10a961704336809503022d1472e810f2676) (q (ReplayFast.packedGroup 6 0x16241cb81250d9e3ce41af8c9b0dce1f122e4c09509da3d1c7088f00872f073c0368095000e0e5c2e481bb037252d41e4810309ae398c06e854b013602847a18e1312a23d122e4c5c9039e001c36783b106760c7c95d83c9070a0e5c65687eb28793b1e2d689bc8b930e5c0e7806d024a0254003806126624c4c064872f10221d042e4866324f23d3c7a68f43245a520c7638f44a4f332b40368125000e1b3c42d94a3279647ec1af8c97128a18c4a418f5ea3f70184a47485b8d9e3dac7828f89245a0d7c42d8f768b9302540308397039e4cc498980c90e5a207c3e48cad024a49e42e491faa6630e5c0e78cad024a0254003806108ba198c95980c90e5a207c3e48a4d1df23d3c98c93cb1e89293639788110f7e1cb440f874b039e049404a800700c24f2c21b8f67001e29321cec125012a3e24782839d26323dda2e4c397039e32b403681250302001c36785c9020603744a289cf0dce4eaa2e4c7310ffe1f842c481cf195a049436785c90dce326c2ca835f0b5a3a5a93cc3970cc53cd625789a2872f073c65680070d9e0e5c1c283c907624aeca5a831f06763cd479787eb0179499673492871d4d1fae04a80611dee0b64064872f10221d0473087eb02aa3a7a797c4f71e5d3cd61cb81cf000e1b3c1d8833b063e0e141e494b5195a0254030845d1e6a02f498383a109e2499416c80c90e5e20443df874124f14c661f6849aa4f310dc00783ed027e39aa932c1cf25764f521d0c3a11e093cd634a8397039e001c36783b106761a2c21986f989f2155a1cbc6f9072e06ec26b84f51e850e5e37c81cf195a0e5c9598125012a0184064872d103e1f2479a91fb9df23d0c7a7922d29023d1279ac1cf195a0e5c959809500c2032439887ff0fc21be409286cf2696166479a835f1eaf325c3238c9a9e6b3c1427a8efc8df30e5c0e78125012a018422e86f9037606e426b8f4f1cc613c47a283ed275e1f2c40887bf1e691be60e78cad072e4acc092809500c203247ab872d103e1f2437c8f4d1e9e13c47a283ed275d1be60e78cad072e4acc04a806101921cc43ff87a70e5e20443df872d103e1db43a58f5701a201b409291f506be063c007800d0df20a0c2f58297273d47d66568f0509e23d9e39788110f7e32b4a468efe9eaf11741cb81cf012a0184064872f10221efc7ab93071e6b3cd47944f57812a0184064872d103e1d2c0928c731e731cc43ff87e1024a1664a3a4f3580da0cc412f85eb08790e5e0e78cad024a025403084f909ee135c1cb8f431dfa38461af82d701921cb440f874b0319135e0dd81bd1e990e5e04a806109ae03241cb8e1105ae3ca2708c1cf195a0e5c77b424789fa1b440ed85ad0b7e091a26bc39709e611740c38f28872f13cc27c80d1039e32b404a8061072e060c06491fb1d420b5c74b439789fa073c6568125012a018436881db0b7e060c06482470b5a3d3416b8f04848f1b3c6488d871b0609fc1cb8ef883074e4c39788110f7e1cb440f874b0cb21be40c18f44839f001c34b868b0d9e073c1d683b1078a0d0c12384d109ae198c05e944909c6137c9bb94210e6a152c7bb44d789a213f426a946709ad091e0e786cf000e0eb41e2929f024a091c7088f351dd6041ca10866301ba3ba405e809f138a18c476e4f35839e04941238e110cc602f43678007075a0f1494f8f391e5e3cd491681071e62037404f89c50c623bda79cce11048e073c3678007075a0f1494f81250d261a2c2198663017a18242f98f351386041c06e4e11848e073c00384fd28ce0e14a1e8e2d09fa0f2436885bf1c224f1a716c0070d9e0eb41e283c91d3d384609285ad23e9091e0e780070d9e0eb41e283c9048e06c474f4247848e073c05e86cf000e0eb41e28ee1000e073c36783ad078a0ecc1e4809500c20b74064872b103a3a7c3aa8f3903c5091e00381cf0d9e0eb41e284ed048e3cd2622d3310191091e0e783c909f2311427b86cf000e0eb41e282471e5d31160de81b11d65091e0e786cf000e0eb41e28ee1039e13cc3678007075a0f1404a824705aa4e4c79883ed0cb21b3c00383ad078a049404a87bd103e1f2424a84af1dee49ec7084247800e1b3c1d8831f00c2032439788110f7e1d949c986f9002209520e7c1cf048e3d1c0838125000e31143318f4f1c5a3d0c037922d1e073d1406e8ec7813e4e344e24e2d9e9e3c0c7714c45839e091c7a38ee3024a1a4c34584e909da3d0c30487a58fa23d3a123c1cf024a001c34b868b0376091c26887a50b3e198c2d08e2d1cde48b42a5834723ee1c64763939d06423112763c0711f06528c7c391e30e7a49e475a881d27d139be0c086d50e6a52447b14e2d800e10cc271873528423e0a3d2d3e128923e2427184df1c5a4dca123c1bb039e025403082470f4a198c12280c90e5e20443df8741093e3bbc97c8247039e1e940dd809500c2001c0928663048a032439788110f7e1d0424f8eef0e5620743aa859f0b42162403886970d1615cca5091e31d8e152c1a38e531cde1c640f54ec79d4e3d9c5dac16103c9127e03094a328f2127a3d2c1250d261a2c27584f509f2522423f8bb51dd5091e0e78125000e091c33187a51de23bac77986e7020e273456bc9cf01b91e960dd809500c2073c1238663048a032439887ff0fc204943678ad7245a3b1c7ab835f192e1e9464d4f5780de) (ReplayFast.packedGroup 6 0x93418f87188a074a8478393ab23fe38442818494895b19b47b64397839e0a1c0398125012a01847868f131e4a1eec0dd82df013e14040648edf0e5e20443a0813d072e3c8209ec54b02790e5e0dd809500c20b7c06487310ffe1f847a8428780e6001c367828707620e5c331832b1e5d0e5e0e782610cc6001c36783b1063e025403084f909ee3b9c7b58269059e06f49e780c9278a3bf2143c073039e049404a8061050e0e5c65686631aae13e427984f709ae3d7c7a18efd01921cb440f874b0eda1f248ff84ad092947d62a58e62872f01cc1438663039e025403084f909ee135c7738f4305b609a4064872f10221d949c98ee700c24d4490e4287839e0986a0a8f1280e7073c09286930d1610cc1308073023e1c14304866d0fa23b7a039c1cf04c204940398cad0f7647d41308073195a04940e7839680e7073c1308073012a01841228287019206eca278f4e850f1cbc40887bf050d47e6219868b0d2618247868edf1e4a3c847abc6e70be6364a130c0730cc5060e04a8061039e50fc064872f10221efc396881f0e9609dc0928cbd04c101ce0e7812500e632b40c1811f0f763d5c8fac1bb1e053d5e09281cf00e632b40c1811f072f1eec959845d012a0184064872b0e5a207440f87150e961db41cb8e1106be3c0e3368f4e9c23049404a8061031e0004006807d05d60a0a3ddc6cf197a3d5c79243979dea19b4783418380e6001c36784f90306135ca55931c830713e40398433000e1a2c367869528a213cc0e7809500c2060c2798073195a11741cb407388ba10cc27e81cf024a1a4c34580730c1221943dd81bb037a3d3c3368f0d1dbe3c8470885f309e2363c31893549c23018476f92fb1c2217cc13287088f77073c0398865012a001c03086cf01921eec39788110eca3c0c1d88705063e4f24a304f03839e01cc43287bb04ee025403080c908661a2c349860908ba04948fa91f91e063bc47718ef309e20d7c9779494a3f310cc34586930c121b3c76f8cbd1e4a17cc64a51f584ee073c43281251c023c0c77187eb1de53c0e04a806101921cb440f874b0e56207438a8125030209a4a23807d0be600047a793ab031d380678687eb1e4921961228e010e091eee36986d5039e035436784fd00e6321c1488295041e0b2c018809500c20324395872f103a204438a87bf0f7621948fc94771ef5219621984a5097a19b44324c87990e3c1a3ddcedf25f63c941038e0480e711740e7800700c21b3c27c8073018606f426b8ef11e420eb41d8826907660c7c1d093f51e090e8606a86cf052a0a441028297261901ce0e783a104ee01cc37dd3f105aa3b7a039c3a1000e1b3c03983b1063e0eb4279809500c2032439788110eca1beca1c8ee88df70254030945a87431b3c03984f301aa11740e7809500c20e8414a820f1e0647d41678ee91d6e00ec137807d0e2a20743dd86faa3eb073c0308edf1e2e4bec1f6803b04ca3d9e03e8f398e2a20743dd84369e070354367845d000e0eb41d983a105220a5c279806101921cbc40887bf0eca384432f92b10bd609a432c8ee89c23001c36783b1063e035476f92fb04ca4d021d0cef51dba0b3c1349393288d061e1af8ad080e713cc06a845d039e025403086cf1c220e8414a820f030e3b8c7868ec5059e09a401d8072830f11740e7809500c2512c0c34e1189e6073c04a8061030750fc0c180c8874313cc1cbc1cf012a018477a8ef905a2061e0c380c8839f049400381cf00da32b41cb84d1074238449cd86631e063d3c26f8951020e03744e7865713893c0ea248125000e1b3c42d835f1cde2514a414e118742134421984db12a25084331873492a34f2c7b843a189a2135426c84d3254251549e58f5e872f073c0038397074206eca5a83c92916135a1d0c397039e32b403680950302001c03086d50d9e0e844a883c9075a0ec41d9831f06763c0c33180bd1e720b64064872f10221d04708810729753ce674b92d91cb53c0e04a80610df21ca416c80c90e5e20443a08e1109d24992708c0611d5a4a1c736495187420e5c0e78cad00da049404a800700c211fc331931301921cbc408874115ae49e44a885c895af3d1c7a7810728423c0a4a8c6cf12a117267838ef91e021b9c0838ad688ff11fc2e486f90e5229343f5885a949b3d1c2748f428fd71b3c1af86e719351ca62e48f8309d23db237ccf0109d23bf22e4c4ed09ee3d8a1d0c1cf012a001c36784330b920e141d8831f0742198c05e87eb021e517c16c9328874317240e780070d9e0ec419d8397195a049404a80610df202f498383a109d613c47808f7105b21ca23f5c5c9039e001c36783b106760e5c6568125012a01847368e5b28420b64735872981924c64394872c8df310cc34586950df117261cb81cf195a049404a800700c2172433192b301921cb4397881f10221f243df87eb1c2229341ce93cb1ece526c1f693192925384604a8061039e32b41cb85c90cc64acc064806d024a001c3678f3912a30d7c64d89450dce03740838f828b930e5c0e78cad012a01842e487c5256603244a88f4709d63d324a8c72d103e1f241cb87c5039e32b4092809523ea0e7427584f129124c647b847c589f213b47bf45c9872e073c6568125012a001c03085c925660324396881f0f921f143f5cef91e8e3d3ca1093191e891f1604a80610192)))) (q (q (ReplayFast.packedGroup 6 0xd7c04d894101ba04f627c84f7148101ce09281cf027a01cc0c180bd023e09249ce8269074101ce09e81cf024a1b5436886cf07fe060ca248249093e01cc1af8c971936195c7c491e307c23ad4382c3b518cd01ce09e8183289201cca058f4f1e9a48b42718e6e8cb70a6c5ae43938e320e4a1ffc13d00e6073c09286d50d2e1a2c36881832892092424f850309c6137c96f809f0a020ffc8f18e6f07c22fdc916854b068e3d142ccc3b50725140e36a86d11e9e3c1c7c4809f0a02478c77983e11d6a09a41da8ae0893f04f4a2480731f063dfc27184df1cde48b47b84249a6723c920c1d3e1027b073c092813d0306092405e811f0a060e86590864716390e760308269074109260c18073000e1b3c1d8813d04920b341ce93bb063e0254775833b1cda126e08781b926510e7609e8249059a001c0c186cf07620c7c039809500c209a495b87690fca1ccc06481bd0f8a198a124c13d00e6060c9dd8187800e1b3c1d8831f075a0ecc0308f01013e140496682951dd60a5c1028269059e4c320c1c13d00e6073c092809500c21c140c18cad1aae0324396881f0e961f240c3839d093e126c7a78f43245a09247a2449b8e0a126a24fc39d030e01cc382809500c204f40e78183195a355c064872d103e1f24395881d0e3e049424f8f471e9e4c647a280a1258e139c99e8e12893f0e740398705012a018409e81cf030632b46ab8ad8873b061c0398705012a018409e81cf030632b46ab80c90e621ffc3f0872f10221d0477c8ef7073a3c1c09291fb0b32216a1cec183195a01cc7808ef9030e3c1c382809500c204f40e78d5701921cc43ff87e10e5a207c3e481250daa1b4424f871907260f848f1839c893f32b404a831f066233aa1cec5990739061e0398705012a018409e81cf030632b46ab80c90e5a207c3a58187093e3d1c276866728aa17ac32d8f42893f049424dc09518e5061e6568f0109da199ca2a85eb0cb63bf20c1c0730e0a04f4092809500c2061c12280c90e561cb4397881d103e204438a874b0eda1f243b28183093e1e947a38f431dc63d3c91682691e8a4d4424d85eb07d647a479f47a5824a01cc13b847f048a1c1404a86cf06be325c0c7800d05060a6c9c887a50ffb4e8477947a580e61c1404a812506be063c00081090d9e250464d800700c209a495b935100f20c7c326814d02962d4a24fc18300e61c1404a8061030e0914064872b103a1c5409e849f1e8e3d0c771826924da47a479f803d0ffa01f224fc18300e61c1404a8061030e091406487310ffe1f8439788110e8204943d28ef325f2127a3d2c18300e61c1404a8061030e091409e812504d21e944e7877f0bd62d143268b20968b04f4134809500c20324395881d0e2a3db470891e900fa3d6c2348f86939f060c0c3813d00e6073c09280070daa1b4478393d31dfa11fc244806f2836216c37389cf01ba04141f092691d2d1e967808f8326ea1dfe04f80c90e5620743bf86cf188a192c18f82050e320a4c14b82f4830701cc382809500c2061c12280c90e5e20443b2872d103e1d2c09e81830f4a0d7c7718f4f04d217cc9a847a5824a02540c641838d16061c34984330c1204940c187a51dc5060e03981870e0a02540308245019204f40c194851db9127e2cc8ef0830701cc0c38705048a060c34586930866182409287d1012a0184064872f10221d043df813d093e4a6c7c44183824a01cc0c38b450d161a4c21986090e0a0254030824501921cb440f87c9027a1b3c06a84eb09ce338414a818305213386783839d0be62aea5a2c68b0d2610cc3048eeb0fa23e0a56cc0c90e5a207c3a5812518e5061e03981870e0b06ec0d893cd09ad061e3828187039e50fc09e8125012a0184064872d103e1d2c56c8c731dc52b6639788110eca13b403082692821061e09e8073024a1b3c77581871e8d1c169dd87048f7712a428d4705827a01cc3678eeb1e023d1c16d809f052a0a440dd8183840a0a5c3dd413d80e6073c09280071e3604f40c18f25023e3b7c1cb8f13265a14262748ce1095a3bd21cbc11f1dbe3c9436a86930d161b4c36784330be618246c78c951636099497d82770c6209f478b8b8b258e0b1a0c1c13d070a01cc0e78f1b0c8613b4a1e413d839e049404a80611e1a06ec1cb8f2505be0324396872f0e62207c40887ff0e961db43e487410fc2060c789932d027a32b456c8ef4827b3c3479281bb024a3b7c09e85991e41060e0e78f0d0376025403083971e4a0b7c064872f10221efc03981250a1232b40c145099e4a3c6c8fc84eb1ddd0e5e03981cf27763c6a0c1cef50306118478f40738a1201ca143c35f06422ff20c3c269030d01ce0e78287072e047c382866d00e5140e134946080e701cc0e78287072e047c38293d110ca02540c080611dbe140c06481bd168a152c7904503800e0184367872f10221d942818ef5013e0a541d892fb040a0c7c132824c8a0748b478b8125095b18c41368b1c872f0e5c3368287095a32b4959809500c2049403983971e0606ec064872d103e1f243b6874b0e56207438a81810a0512b61cb828700e612b479781bb037247d426b4f2f872e19b41438245012a0184064872b103a1c541cb8ef304d2384403e846f1f0d384604a806101921cb440f874b024a00040c547bb812a0184064872f10221d9409282692562) (q (ReplayFast.packedGroup 6 0xb414a8f0084f31a2c219807500e6001c34a82df284209e216fc07301be01dc12280d50222001c34b868b0d9e0b7c3c08195068e00b40848115052a1f4407480e1074225443188eab033238721d0c68b0d2610cc3048f050f8a140216fc4d101aa01cc08886cf1d1e39e474394010132317c93d82951cee37fc10280e11c0901d606a807700e6001c36780750742037c56b8cad1c2a0b7c3c08195022a32b470a807301be03b4268806115b2025c064872b103a1c5433480ed00c239cc727803902a211c403d4ad98cd23c1a56bc07300ea0e8406f8077048a2b5a1d0c0d901aa01cc0888007293a520c27883a10c623d7a56bc0ed09a2035400380610d9e0b7c3c08195005a042408a82950fa2122491693d31dce39a472280970642054499547d189a201cc08880610fa2025c064872f10221d044e086311dd239ac4e78e46938301847398e4f139e3bca3e8c4d101aa018403883971dba396c04c832101924ccc9e042df81da134406a8073022201843678e851d1e48b4a008e8718be49ec14880991cee37fc14b80c9007612bc9b480a880eb036406a807700e6044400386cf05be1e040ca802d022a0a5470a87d104b617ac4e084f113ea117407684d101aa018403a83971cd6391c04b803902a230ea4e0c07713820b7a3e8c6cf01aa001c0ca802d052a0454084878100e6044434b868b068e270427887d113eb06fc7398e6b0ffb18c472d47d19c2a03b42688073022201843e887c5012e032439788110e821ff403085f31ce6393c4e7c321277d1f46219868b0d26182407684d101aa018403a8f7b1dd20e5c7358e470416025c3e849c18f024c124a8ceb50332389a3e8c32102a22e3462d47c59e0e17cc76e45019e0e3b7472d86e70642316a16fc0ed09a201cc08880611d1e0b7c2808cad0e1a500427880df01921cbc40887bf28c914060398e8f05be117407684d1022239e42f98501280213c4256450180e6018462f927b1cee37fc1329360895b01cc7478e790be610cc34586930c120b7c07684d100c2037c74686e713ea032439788110f7e504a03bc073000e1b5436793bb0e6601dc7408f47013a065401081150a0201cc44a8e810d9e02740038195022a38fc0a8940500c2134427984f71e8a3d0c1f684ac80ef01dc33145a98da6027404d80a11bfe132c79a8e8680ef4eec039868b0d2a13e427b85a900ee09e613c8e888b5301cc27c80df09ee134406c80d527761ccc00380610d9e0e84742809705ae1e040ca80c91cd2042408a872f1c8a20440a88741027216a41908ee680ef01cc27c84f709e61a2c34a80771d0e09e63c0855680ef09e4656807309f2037c26880d901aa4eec399800700c21b3c03b8781032a00b4084811504b617ac32c80750f820b5c3ff8e5b1c6a1d0c997407784f232b403984f901be13449dd87331cf60b5c03b427980e613e406f84f309a203549dd8733000e1b3c3e28ee9072e3a1c16d809704f11f1603984f901be134406a80070d9e1f140ca802d052a1f4416b894185b63b723e8c3ed013211749dd873300c24bca3e2c07309f2037c26893bb0e6639e416d80768f4b02740ca8021022a140628080dc8e6701cc07480e101da3ab471081991d1117269978e488b5301cc00380610d9e3a143c081951cd200b408481151c8a0544284d2b5027109e63c081951cd6042413c450181f2040c0d6449380e639ec3c08e5b0d9e02740038195022a38d40a880390222018427984f7072e0e8424984ad88ba3ce403d449fa5ee1c521ffc073000e1b3c7408ef9024b027409243a180e6001c3678e85024a3bf21cbc073000e1b3c7438eff024b4d0c0ca40df837e070c73887811d1901de9c9807580c20264385865880e7001c092807301be03a407580ed00ea01dc9528e9b1e36026c9638dfb030602f408f83971dbe1424789418389da49aca2e407780ea01cc0748e2c80eb01cc07680eb01d204940c183ff00ea529c7008f2080eb0ffc003812500e603ac07080ed03060e84a10849f1e9e3d143188b1d012a049403980bb07fe060c24f8f4f01da001c03a806d15ae293407580e1074250847a293190f9620443df83ed00c201dc21b449f87fe0d7c003812500e603ac07080ed03060e8406f80750d9e2514a5784e909d6290203ac3ff000e049403980eb01c203b40c183a100ea384c7a78ee3258e12b47a241cf9dc63d3c349868b0c123d0c2f98d8e80eb0ffc13b8007024a01cc07580e101da060c1d080e90d9e0d7c64b8075086648b40e787eb0c62216c8f18eaa839f1b3c09283ff06be060c0e78ef280eb1b3c09283ff06be060c349868b0c1232545688183024a1b3c64b8c9b0ca63bcc03980e91d6a1a5c34580750496291c79e8bfd02d60d1a1ffc12500e603ac076818301d20ffc95294a71e1a3c9477a809b1e42140437387331dbd0ffe003812500e603ac07080ed03060e840749499091a0ffc0368cad1e0a510c2e443ff80e6038438e80e901da52640c19453000e04941ff849f26e601bc2d486e70e6709b4590449f8d261a2c21985f30c1227046c986e70b510ffe003812500e603ac07080ed03060e84349868b09d218243e88eca87431b3c78d8f471f0651bc1af87eb192e3dfc3188f7109e225420c1d3bb0305073e1368ad0830701cc07680e101d6037c09280070d9e3c6c7a38e2128de) (ReplayFast.packedGroup 6 0x2b5ca028f0d25821c5c40f8721007a07040d98f4d1d424f340cc8e13095e029a01ec07500163c3403988951d021b3c04e8007032a045471f815115ae4b0438a881d0e7a0424030813a801701d4039800704a648b40058cad0f4a4fe401e81b501be13c42cf88230f0239f47478e750b664c9201ed22d014201cc003868b0d9e1a5401e85031d0900f691680a1000e1a2c3678695045612b401e459780c21cbc40887410cda1724736403d80e6018401e422b80e601843c0803d9cfa1c3474780eb09c6032439788110f7e00f41159486807b01cc7478e7d09ce4c92005c253245a01d40398061001602dc06280df09e2521c41183e707e21e047418e7d1d0a39e4626803d04d23d9a005c0752896094c91680a1091201cc00386cf00164cb47428ee701d61e040ca8269022a234a005c07504a648b405080070d161b3c34a800b0a071e04256c195005e129c27885568017512c251848900e601847478e7d1cf24de427180eb04d212b4a4383f11d06115ca2387090016093a256c07309ce13c42568e88894748b4039800700c213cc97a9487005e0fc493b8e831cfa3a1473c8e7b007a115c075826900fa1c5440e87612821094e03981110946094c65682790f0227d42518253195a09e4367809d000e065408a810900ea2b5c3c0807302222d1470a8a5500c201c436a86d10a064a847358e471dfe054404b859701921344a3d94490cae3dc47bb91e307c22fdc1da817914ad165e03092da8a07128c1298cad04f21b3c04e8007032a0454084807515ae1e040398111168a385403080710daa1b4404c87fd0a06032426e84df0922134c7278f891f0605448f183e11d6a05e41da8a528a0701cc0888cad0ffa018439788110e82140c3188b8c8a071cbc408874100c2326a129ca55094601d403982450b2e1e0412981bf036a037c72e8e731ca6478c993425380ea128c52a82450b2e1b3c04e8007032a045456b878104a62b6499642538946091403a8a550b2e1e0434b868b068e01cc088876704ee094c12484dd09be124426985031f05094e389829701321b3c04e8007032a04540848ad70f020184064872b0e5e2074408871f0e2a1d044e0892304a6513472c8e33014a0544703807905664fba129c09900c2032439788110eca1cac40e871f052e01cc08882692562191438c864b04a6123c0018207064202a472a82b31bf9248e0308e5d1c72273c76f47678d9e02740038195022a04243c089510ecd165e0398e8f04f239f47438e851cf2026426f8597037e037c2a58e508b2f09a4075807302220184064872b0e5e1cc440e88110ffe1c543b287e10b2e394419086451889165e13480eb00e6152c74686e70b2e044c71589232581165e037809f00e601842cb8f5500f239dc01a803d041e00cc1f78e828b2f01cc003854b1d1a01bc030814d02960c7c12685971d16000c2b3807c94ab128c03a80730222295465682790f022b5c4fa8e1516a530ee1da81e296a709e4367809d000e065408a81090f0210cc39a8073022201845a9809901921cbc40887410ffa30ec3188c9ba65e393a61dc061171b4cbc71a47fd8ffa39ca5a9c0611dfe39ac723809702a24b725a2cf171dea18c47924a5580ea128c1228a550d161e04219938294ab10cc39a80731d1e39f47438e7914aa06d406f941f1ce9295604c80731cfa03ac52a4a8d951e2a341c68aa0963b0c8409f48d39cd2234c7224ad99dd239ac723826911a70c840a888d295af03a4075933f2549128e25186628fa34f0c21b47a5a87e355c77a44a380ea13e425187810d161a5437cc4f70aad128e03984f901be13b439984f709a2018473e8e871d123a14168809928b501de1f692f280eb01cc088800700c21b3c03b80751d0222547a7809d032a501401781151c7e0544251809705b218c47a2922d094e3d0c26884e709e21ccc7a38f4d08ba070461d44a387fe01d603b80070da601d43d28cad05be1be413c84fd0142128c2539459295d1e9603a8073000e1b3c3d287d1014248b42538e85005e06523e8c7a500ee091403a800705be1f423b3c0611ce63c1c77981bf064227043a187ff0ece09b495b49518d9e02740038195022a04243c080730222018404c84df0c623b7471a8e5b02a20c8409c87430ffe1cc406480e901c23a5c0cc8e088fa301cc088800700c23a147478e791d0e09e4037809909be027c62f927b290639dc6ff80df040e099407086450c951e9603b824500ea01cc00380610d9e1e9424480a1094e00c401783e724ee3a3c73c937909c610fc3e187e50ed20a540398061285639ea3d2c43300ee091434586950f4a1e042a947a588661cd403980611d1e39e474382790be60fb462f843f1cee1f0c10382650fca1da412742df8daa1b3c3d2427980e64d7203ac07700e601d416f80df04f232b470a80d900ee32b437c87810d9e03540038195005a042426886970d16096418f83410fa250843998e6d1e02025c99447d181a201cc08891fd06020ecc39487d10c6251fa3e8d47d1ce51ca672d82511d2d1be60398111000e3a247479421280109e6039807505be037c06a80770222001c367824504f21ca42808781032a00b40848115052a1be431887d1245a50847b147d18fa21ccc2748f5e8a033a242748e8485bf03540398111000e1b3c275948909e23a247b881950c62))) (q (ReplayFast.packedGroup 6 0x1a2c34986090af211fc13c81cf0c623d3a13cc6cf06be1fac64a85f11de5098600386930d161b3c6e88ddf1bd637e41af8631192e47b42a5860928da379a115c74b0af2001c6398dde827b04f433142239ee203c475541e39e8e03c47504187800e372c0788dee818303040038dd300d604469b193f681873bfc78384df1dba0194397873110221ffc3df87e10186044478240c39dfe3c1c26f80c31cf5031e78386930d163bf430487c51575030677f80c11e0e137c76e8065000e374c07f8e7b00d602fc38686d51d2e031c06480e31c12012c0c1c1a7023f059404340c79e0e137c76e80650e5e20443df80c70223152c77e83ed0f8a10fa063cf0709be3c142bc8b0481872b2c77c40c1800e374c03580c102d2198c77f93bb1e02134c76e8065000e374c05f870d09f213dc06180c901ce3824062c04b1741030e77f8efd07da39ec782857909a6001c6e9870d0e5a207c3e48495095612bc77d8e0900a22e82060d3bb1e02001c6e980ff1cf63bfc03586d11d2e04f49fd80dd0b7e3c142bc8ec6817f02fc16b82d51dc502fe4a08ef880eb3cc4039c5791e7500f62bc800b8b5a164a003c6cf000e002c03a803d075a0ec41d9831f067601cc05f83c92712030427882de817f01cc01e8187001501ce005803d000e1b3c1d8832b075a32b436a86d100e602fc1f2819925fe030c2c8925b270d030e01e800b017e047c0038073013a01b436783ad0da21b541d8832b07ca07ec06e84f9067601d472e81c11e4102fe039800b007a001c36783b106760c7c1d683b3195a0f2416f8183018213e405e4073801600f400386cf07620cec6568508807b002c00386cf017e028401e8781032a00bc25384f1075a0ec49c083b3063e030201ec0bf014200f403a80b70186002c03980070d9e39e473e80c51cf60eb41d8829507660c7c018839d094d031601e80731cfa39e413480bf245a3a142448075018a02dc061800b02220184349868b27f202f43049379262a2a6c9a892ff0e124b1c22e8e88817f001c36780bf013a065401682950d9e02fc04e8007032a00640168781007a002c0398111018e02f45a2818303324bfc2c88239270d060e03a807302224f5c31893de818f002c00387810d9e0eb41d8938107660c7c9fd80c18d9e0274003819502121e0403a80c104a2070475940c19ca606dc73840bf807a01d405b80c3001601cc00380610d9e39e473e8269017e027c9668295052e0eb41d88205259d02fe13480731d0e01d400580070d9e09e473d83b1063e03043b486630cbe1f9427684f70bd61f0c74486591d0901d60058075018e02fc0c18187a7f2047a0c1c00b00ea031c05f80070d9e0ec419d831f075a0ecc65680a10792060c0ca822b05be0424279872905b202f20c1c00700ea002c0638503017d031e005800701d203b41ff946315ad02fe03a80a1000e1b3c01e80bf032a00bc25384d109e621940f140bf80ea00f4916800b00e60184349868b1cf23a1473e8269059e128c05e860909c617cc66b8891279d01d600580730222001c3678075195a0eb41d883b3063e0cec05f87331bf60ffc04e819515ae04241e493bb0e5218c405e40bf801601d400386cf07620cec19583ad195a01b436a86d1072e031c284809d2762088c08f83e5033207ec0fb92ff01ba060c2cb80bf059a164471a818709260b8c0a88a12817f02fc03981111c723bd470682611e3600e40a8827b08ba22622cbce5d059a396a111c6cf0a12027400381950212002c9d883b1063e0eb41d98073022201c436a86d107920b7c56482230e5206b416c827f04f602f45238a23277613e405985bf148a2184524450984f2198c345869509f21be21cbc00b00ea001c36783b106560eb403680610daa1b44284809d032a4ec4084822b07ca07ec06e84d10b2e032404b8099072d165e00580070d9e0ec4195831f00c21cbc40887410b2e248409c45978016001c36783b1065601cca17422b8d9e02740038195021200b400583b106760c7c1d683b3195a01b403083c905be2b2439480d109a2025c97180c90456394a284c00b00ea001c281c6cf07620cac0398e7e80eb002c34b868b00ea0ffc3c08ad7095b19d4a1183c506850ffe07580e9001601cc3cc8e7480eb002c00386970d161b3c03a83ad07620ecc18f83ff013a1e040ca9381068600b408483c5052a1bec39443ff8d9e002c00383ad00e639e416794191cf901d603a800b00e604441ff864901790ffe9f0807580ea078e367809d000e0654084802d0f02002c03083ad07624e0414a83b3063e2b24394809701921cac397881d10221d543a081e30272394a03ac03d00160e140398e7d1d0e39e403a84d109be50f203ac26900e63a1c04c800b000e018436780c9279e1cbc73d88110eca4dec1d8403d801601cc00386970d161b3c1d683b1078a50b41a1400b80e6001c03086cf00ea002c7408f0d112a02743c0819515ae00b40178109022a00f47a284a709a213cc27384f107fe0a549598f4f1e9a025c0e08597019100f6039800b112a3a04367809d000e065408a8e3f02a20424010802d00ea2b5c0888099007a3b8c6568ef90f4a18c47a78253095a07049fd8f4c895b018411580c884a7134426d94551e8508ae030872f10221d04284403d813201cc00588951d021b3c04e8007032a045471f815100ea) (q (ReplayFast.packedGroup 6 0x43c0e786311df2123462f8ec500820ffa0e7c0db0cc6001c6ef86d5039e15e47a68f290396069c0b99288871f036c3318f4f0daa04dc0e392830af2073c31886571df109e634580c101b6198c34986090d2e09e47748f7b26fe140c06d86631ef61b540e381d51eee1b9c655835f0cae3bfa13cc0c101b6198c34586d50d2e09e41a385090396196432b838e8927099c325438f8d161a4c30486cf071e124c7738edd06be18c4a3946598d161a4c30486d50d9e3bcc7398f6d064217c460193ab0caf49ec0d44509a60209e634580c101b6198c06986d50d2e1b4436781c703aa1be413c80c7052a0e6419f83df00e60e4a281c3471cd60c849878c568a030d7c94c4493864214241af8e5a871f1b3c249835f296109ee0038dd306be140a09ec0f12651031e0638f048183001c36986cf0182027c93d82950036008c09e827b1d023a1c6e38e791d1e37fc07f80dd071e10cca4186570e3a140474684cb095e1b9c2f78d52871f030404f86cf052a008c003827b1b8e03fc06e813d1d1e39e47438e8124f61a5c349868b0da6182474285f3071e0d1c72883210cb2316c26586e709d63a321c7c27b000e371c36780c1013e0a541cc8e7e84f704f436780c1013e0a54011800704f6377c7a780ff01ba0e3c219866914990e3e060827704f6123462f8ec500823b8c032813d28163d3c7a280950d9e027c14a82051e860fb42f9838f1cc6043c1ffc0130dfa207c3de9348871f1a2c0038ddf01821b3c04f8295005a008c93d86d50d2e1c2213dc095027a1b3c060809f052a008c148829724f6317c0dd838f0cae0ffc13d45978da6132c2cb87190e520c843348eea8e53196432293848e333bcc19087188e3b03fc223808a8e333e0ca298b9b095e30aa13dc00704f637aa32bc10709d203721ffc0c1013e1b3c14a8023071e006c07f80dd088a022a13dc0071bf2137c6e8806504f50e6607f8398871f06ec04a813d048a1b3c060809f052a008c93d86970d161cd41ff83470e521c041c78ee91cd63dc470e80e70ae50e3e369927b0996027c62f86cf05220a5c14a8023012a06ec38c868b0d26182439a9357040a09dc1c787330e7a1c747758eb7095e039c0208ee126d6195c74a473d8da6132c1908e6d1bfa39a42578c830be60e546a94733a4f609dc32c873d0e3a1ccc77546598cb2310a39ec5f31ec63864399c4af1862194c61a465998ae123c617438f812a39cc7c19453071e3db408786588e5302540dd868b0d2a0ffc2ab47198e6a4d5c0038deb04f61c0437c43ff8d1604f439a93570d9e030404f8295005a008c148829724f6317c36a869714821c041ff870981fe0e6419f814b02ca06aa380c1070df713ac06e46f98d161a4c30480071ba237e46f391ed1eae37d233ac0e7265119661f68041095e039c05480130e021c8a2cbc6d309961b3c7328e6d1bfa12bc6408d43072a30aa1ffc00704f637aa1ccc02300364eb213dc0071ba237bc6e78dbd05b6010425780e7027f497405440c18d261a2c36780c1027e0e740dd81b909ae3d147718ef91e9e398c2a586310c123d0c0e785f3030a329a09fc13f1d024fec06f413fa7f6135a060c70d000e1b4406083ff073a0e642cb806f027e377c7a28f4f01fe18c4794865704f611fc2cf86590b8111fe0038ddf086601bc714847f0cb311e49b1808a84f713d413d465781fe19260ba9363010d04fe34b868b068e02fc367835f027e3ba47358f7b00ca082c087832118123014329874504a904fe1af86970d160d1c367813f0aee325c3fe863106423bca2e4c5a910b60e4c3f583d31e7916a62bc8e6506423bc209fc35f0d9e241460287fd021e1d3409f45978182208a284c6cf064239a473987fd28d9140e00386cf1ba23714a598df887330ffc1ce86970d1603041a380bf000e374c77c8eff1dba396c783806901fe0c8426f84930866129c2b9839923c611e474b80e31c1213ee025808a873313d42cf80071ba61b4478085c101ce38240fc819f0731129e782839b09471b9c62444938d261a2c77e86090f8a15dc62143ff8d2e1a2c0608347000e1b4c9dd84a302ba3a047438dc71cf23944744806901fe0c841ff84f701ba026c24985a889474eec34b868b01820d1c36886d309460ffc037843309ee199c25394830b3e026c22484cb0b82076c27d8f45279a384c7a584af08da264227dc6cf06be242c4b0894512aa24f41c8848f288a24ea253d3bb0d2e1a2c1a386d3050e03fc06e809b0996129c7a28e291e8e3cd470944a78d9e0d7c485894512aa24f4732848f06423ba2143c6970d160d1c00386cf1ba237146ef91ed050d128e9dd86970d160d1c00386d31ba63be477f8edd1cb601a407f832107fe13dc06e809b124e2464249c4cb091e24521ffc68b0d2a4ff2060c0c1027a0ffc1ce447f9e9a3a8436885bf1e8e16b46c142df9f121b4416f43ff84c201ac088826101fe01ac0c1c6d526c6060a13cc35f0d9e09e43188caf0dce51c213cc68b0d2618247b68f890af209e216fc5bf05be3e0a1ced34702b90b8e318843a84f709ec21984e905c63d147bb8f7b06be1b9ca1d42e38da216fc1718f4d072f15dc42d42e38af211fc16f8ea11e9e16b43188d8285bf1b3c1af87eb192216b475a427b89f613f413d8f451eee3dec1af86e7195509ee13d8f4d1f120d7c318947084f7) (ReplayFast.packedGroup 6 0xbb41788f3b256e1be41c882c316c905a6034835f020a478c0dd86cf18d61ea424785a918ca05a49c58088891701a408291e30daa1a2c368869507ba05d496942e9a3c63e1434186cf0d2a136c248848b1ed6321423c84c1243e3d6429f8e4d0a6a3232115c0950e39063e1af91e30182512c0dd8095000e1b3c6e8828723da37d4032820b0cae1374115816b103e1cb43b187a30192063c1c98c67063e0bc495b418f80d60d7c0dd80950d9e0ecc3d4831f029604240c7874f0ffe1dc414182e915a11c0e1af80c1289606ec04a86d50da61b3c163865b0e060a6c0728b5d115e2d8c2bc84911de2032410593fe8cb7001c36791ed0cb636f242dc35f020a478c00386d50da61b3c34a8dd71e4201a42bc8657128a05d437c82c31d7a2d7414e8e0d009602d40cf808923be499c71c8f0f1e3e14d46444799a3c63c142bc87990cad1f1602592068f33001c6e98767a6c6481a3b0c1cf09da0304a2581bb012a1b5436886cf07c21d8476e8edf1d2a0d7c1da80ef126a31ac63384910af20324778872b0b3e20742d0875503d11d860e793fb01711d3639880c88173019436886d501820f84a2581bb012a1b3c0ec806925ce012c05c835f0e9a1c142bc8eb3076a03bc635849101921cc43ff87a70f5216a42468f3a8e0b012c03486d10daa0f8434b868b0e091d3602580690d2e1a2c79087458af21c1632b8705072502e602580a300d21b4436a83e109fa1a5c3458ef51d2e02e42ccc5990cae1c161a3848d82da2e820ecc0070d9e374c6eb8dcb23da0d7c38241cf818207642468edd06be073c3a2804b240e3b823a2cedf1dba3bac36a86d30d9e0b1c2658e07095e0a6c5ad47358e6a3bc20e7c48d1dba0d7c0608edf0daa1b4436783e11d2a0ed46338579039e3bc2246c0c103b212349fd87188e7b134c9cc465d8c0a1972394c48f16b51c66032944b0376142438c835f0e6a3dfc26987288e6b142402585790e67481c32b4729812a3c8407980c90e5a207c38ec74b033e0e5c7264719809601a478287098af2195c2e4c1751741142636a86d30d9e0b1c265850906be1c0c2e48f1b1efe0a6c2bc8b5c8e071b5436982c70d9e3834711857916ba4e1c32b86f9809e481a32bc6d50d2e1a2c368833f07ba0e4a2e4c6cf095e2d6c640829b0af23c82284c6d50da60b1c34b868b0d9e3bd47048f051e0215e42578b7b1902350c9c38395009e481c19f8c2a891b03040ec944b0daa1b441f092e7039e063603281bb012a10cc1af820b09f61cb440f874b0eda0a0c14b848d2586063227dc4a71e363ab47bf80ef2865129e26980c901e603c474d448d809603d404d868b0da61a5405a9365098e11dc2a644338da216fc77a8e971e0a3c041ffc3b5073315e42d68cd283b3512c0dd8095000e37446f78dd31bae019407984d306be082c064872d103e1d2c3b68283053636f40ec819f1b820e5e086818883b30d7c36883ff039f13e459d40c18d161b3c34a80c101a606bc0e78e811d0e39e404c806505b64f941ce8e8f18be49ec148829509be39dc6ff8297003601040ec813f01c6303c73a858904f7071c2a841d9800e371c25884af1d06479c74441cf818206bc06980070d261a2c3678095039e09ec6ef8ee300ca35ec28482451e9e502c0ec8ef9091a317c14a8ec5006218048f085ef04ce3d1c073864a83b309ec284940b1e9e09140608ee31af63d140038ddf039e06bc06780d70d2e1a2c3188397068e07649f5839908f213ec03280071bbe025470980e301921cb440f876d01160a14027829d1d890e66060827b039e3b8c7a285091e9e18c41cb86970d160d1c0ec81cb281609146bd8065000e377c04a81af01b6033c06b80d30d261b4c0f180c90e5a207c3b68285052e4b9c02580b5098e18041f78477089d07660038ddf03b23ca40ba83d306a10e5e06781c703aa11fa13dc1cf0182034c00386970d261a2c367850904f637ac7748f7b072e0d1c735832107323bfc14a80310c0247843348f7087333dec367835f1812191c60243978a1209ec7bd80071bd6073c06080d30d9e071c0ea8f770dce0e5c1af8eff052a0e6479843979eee001c6f5943b09fa3cc40b6870284f7030436a84330396195c060843303961a5c3458397068e142412281cf019e035c13d84a70b2f11e427d92e68a0718c4a0344a784f61a4c34586010a060d7c17186930d16180436986cf1de639cc1908c0304f2131c30a847717f110ce34b868b072e0d1c28481cf0866030406986930d9e0764253827724f60a540188597094618048f044a3800e37446e28df923da37d419084a28b2f10cc349868b0c02165a253c4a706be172437c44a79e0e3b7472d8321094d0e5e28481cf0182033c0e381d5072e4dc41cd46f98d9e30145fe863117350e6e00386d51bf247b46fa87eb0cae374a1cbc0c103aa071c28481cf0866033c06986d50da21b3c37c8149072e0a541cc83df06010e5e1cd839705bf15e43f582de8df31b442df80071bf247b46fa8def1b96196637385ad1b0d14269f280c08a07072c7808e971dba396c26980f10ae50e6e36885bf0d9e3c0474b839b1e0a16b461f8d87072a32421ffc6d10b7e001c36791ed1bea37bc6e5838f8b5a324213cc6cf180a2ff42478bfa839f025406080db26ae198c39a82791e8a3b8c7a78f431af60fb42f9838f1cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e36880c10daa0f7405c8073000e031c1ff8dd1094701a413081de87ff0ffc12481df0f8a001c8f68df50dce2c8492993b889230a7c07292b087ff09241d9944b037602540038df91f1201a40ba86f928920e640628e2687333b6c072829f0565092604f80070d9e375c07e81750df20924143c01b009627fc1494249800e4c246eb40c78da2030436a83dd017201cc00381cf0492031c0618dd11dba3bc439a870302d21faa063c1ef0171030e06080730172073c12484df0d2e1a2c06180c7068e1f14251426180961722063c0b909be030c07b809b00e60304367806b01ba031c130835f0c621c640b48c96818f001c6e980c709d21c62061c065018202e40e78073289606ec04a82870e06382407280c30191092600386d50da61b3c6fc8f0727563e2437c857905863b6c14c8b5c839f001c6eb8edf1dea216c38c40b980e60304a2586d50d2e1a2c36883e10172073c7748f171ef63aac03283b501de0ffc7bb81d5068e39aca0e83210c8e305a0e7c0b90da21b5406083e10d2e1a2c0e781d5068e0922159cef31db6019413192b0849315dc1c941cf8da21b5406083e100e6001c1cc8dd71dbe3a6c1248f251e4201940e742918d9e319c63585790c623e2205cc0c100e6512c0dd8095000e02e46f58ee91e2e3dec7558065076a03bc15983ff1eee4b9c05182910b3e4a9c3ad87ff0e621bfc064429189a20a421ffceab03760254a2480c90e5620743aa81e90b563dd2159cf171d560ed47bd86d10daa0f843678eff06be31ac3238c6e81731b440608073000e02e41ff839925ce0acc6e58eb500d2012c07a8e9f0922167c2e082e9000e372c02580690d161a542468552892313ac9d942b3a89606ec04a83b501de0acc779939d0922167c953875b0ffe1cc4064806326ae152c72c44919de613ac9d442b381de0ed40dd809500ca124426f80c90e5620743aa92a90523019404f86cf09d60a4414b82b30cda4ac41318ed28923019407783b503760254245859f254e1d643ad88110ffe1d0439880c909b6527c0878b1c8917019404f86cf29120a4414b82b3255a098c76d43998da21b5406083e100e64b9c2458491076a0e64779939d1de215e44b681ce8923012c03486d10daa0f8434b868b0e8a3aca1ccc0f500961b4436a83e1092206ec04a80ef00ca512c26f80c90e5e20443df86d10daa0f840e7806909fe0ba426f8065073113fe26f8065269a3daa248c04b00d21a5c3458f890af21662245c0071bf2372c8f68df5076a10363738cda87331b4436a83e10b7e0e649d98eb487330ed41cc81cf0cda3dfa1cccf8307323e221ffc6d10daa0f84a2581bb012a001c6eb8edf1d360924792806900ca073c79083ff009603d4206859f0b820ba434586950aa6001c6eb804b00d21234785440d80ca001c6eb806909d613d478d8f13094e0fb42f9872f10221efc045845108710ffe03281bb012a383407180c90e5e20443df85731cba152c9a741df813e1b5436986cf25fa0a420e7d44b0376025434b868b0af21b9c32b839319b60d1c0b68a7903c2077c2ca80c9284e1f8205cc6d10daa03041f08073031e02e40c6806925ce026c07a80dd09d613d41ff835f0cde073a1ffd35f1e0d073ea548f62831b001c3678df91ba6372c318835f294902e606080730da21b541f081cf03b24b9c05c92e703b2512c0c682df1de1063e3678b45197a2baa039c0c1000e1b5436986cf031e027c14882950036008c10782cb07fe4f940398deb0b923cc2039c6d30daa03040c7809f0d9e0a4414a820f05960ffc07b80230036512c0dd809527c2037427684f909ee4d5c245840d0b9201cc32b440d8d9e027c14a820f000e37448f6840d27724e4c3bf448b800e375c3848f2087ff063c367809f052a083c14882970182512c0dd809507fe3ba478b8ecf1d56019413183b501de4f8a1ffc0c1031e4f9436986d5013e1b3c1488295041e0b2c102802d00460a5ca2581bb012a001c9f083ff09f2037407a848b1bad0ffe36886d507c2512c0dd809505e2122c07a80dd09da13dc2df935709223bac74a83ff1de1124604a81bb289613ec39788110eca1b4436a83e10d2e1a2c2488347072615e42d48ed904c60932248c0950376512c27d872f10221d949c98255049e0c7c131814b02da3b02245c0071ba2372c9c793b900ca0ed495842f1800e1b443678dd71d363c8407a857901ba13b42df8f1b0b5a334c648838d1b0d063e9f2818e850f03041788703050e216c28442f18daa1b4c16386970d160d1c0038dd31dea3b747828e5b0af20c8432b8b4d0df24e1a174c479011502e605c8ef10af21c120e7c6d10daa03041f08edd017210ca0c7c0c1289606ec04a8007031e37ac7748eff00ca082c1af81cf05d2012c9038f3085db05d479842e99dfe3c5c0038deb0daa1b4c36782c71c3a0a6c0728b5d05062d943b6881f0e5a03242c78f7723c63dc426584d516b63d7c27f84b316b211dc7a941cf9dfe0d7c0038deb00d23c5c36a86d107c23aac1da81cf01ea012c11584f90b3e170404586930d1611e432e422b8d9e319c63786d11eee16342de8c68839f3bfc78b86d50da61b3ca14418f8182073c3b091e30f32216c381818f00961ccc0b4c04b10b60d7c8f1944b0376025436a86d30d9e15e477880650456207c39687630f460ba4064848b02d2) (q (ReplayFast.packedGroup 6 0x3147a1806701921cc43ff87e11e8e198c27c803d1e99030636886d500e60f840058cad0d9e030478b8eab1dfe0ed41af8c6f18d608ac9fd86471ef5030636886d500e60f84005806d01820634080936305d2002c03986d10daa0f84060810d031a091c9b1827901824d8c03686d50d161a545d081a702ca154a143c20d047d09e636a8cad0da60b1c1af86830d261a2c8f385ff0bc209e417186d50da60b1c3678f251d6a4e1c5ab4279841a08f2123c1010da21b541f08cad0f4a01b47838597195a3bd474b83b504f23c1427580ef09be06ec386868b0d2a3bf403380c90e5620743aa92a7048e167a13cc5790819076626984df1f05063600580730da21b541f080c1195a04349b1818d00da1a5c34582790116021c0ec854b0892097c599834084f31b4406780d11675076665686d10daa0f84643806d0d161a54043855302da05141418f3c831b10cc16f835f1e423acc1da8290821b4eec00580c500e61b4436a83e1018206ec65687a50e1a01b433180d501a2036c27c92e708660434178804b09f61cb4397881f10221d2c3b687bf23fe197c65680c5021a01b42f5818d08a2022a0c6c169087219bc7b140c1995a001c6eb81d927f60632039c0c10016001c0398dde818303040038deb00e6002a130d2c91d69091e0ea85528183002c060824700e703fc656806d0daa1a2c36886d30d2a0c0417e83df00e60b2402592bf01160d240b6825f049311242a94247995a001c3678df90a02374a060d3fb018105a626d84d31ec505760038dd3030e37bc6f382d709a6019c1f6845b26b503060058cad0e1a001c345869509ae03046ef8f451df23d3407f857902ba3d3c318847f0a9905767a684dd1d4232b49dd80c51e8e078c7a182470b5a019c06487310ffe1f842c940c1801632b400380c11bd63ddc77f80ff06be05747bd86e728760c0400580071bd61b5436883df049206a2060c00b02d20e6c07f830101fe135c656870d0daa1b4436983df00e60304124824d85920bf2124c0ff00da1a4c345804b257e022c1a484790bfe097a060c24d04923acc07884d3018109367bf82df1e01030636885bf1c2a1b3c06082491f123c141af86310412253c9da828884931b442df857905be3c1c32c8e9682d3002c0aec0c51481043636885bf0d9e019c77e8f6b1ec63a9c1af85ad128d031627b945481831b3c75c8ed91d260d7c2bc838e80e701b4027923106924a3a005c0c1001601cc0628e7d23c619bc74440c580e6002c743809901823a0473c944b018a39fc73e80071b8e1b5436986cf0df205a473b8e7b0586098c14c8a8c818b3a0406f8e7d00ca3a3442e80071b8e01a436a86d107660f7437c8e7704c612441308dfe80e7002c73c80651d0e02640608e81289639f40ae86cf1cea06d41da80ef00e60e74747809f09be09ac95882970c8a0a4c102864a80e719bc9dd8e88801703040398f451e1a002c0ed810d1e9e031433693cc821b076c7718f0d000e377c06293cd1e96043476286f91e51043627c84d3059e019404a820704c604340dc8e630a963d0c1f684590fa10436131820701e6134c1678065252d03167718f4d0af2031479440c780a2477a062cf0d000e377c37c8ec504c605a47868ec50daa1b4c77c82c305322a52005c07301823d1400580c39e9e19ac786400b9dc64fec00540b980d2013c045400ba7763a840d880951e1a03bc03282cf1e9a137406487310ffe1f842bc800b1e8d01ce06080730172030c8f180c51e2e287c7bd40c580e6030405c80c323c6031c06282492636030403980b90186478c063810d0189073e8f181ce84930924785418f84f20e3461a40c5818201cc05c80c323c6031406386970d16063c126833f1dee0a0e367835f0a0509368f180c70ece073a063d44b037602547928ef31f06019426980f301921cb440f874b0eda031c79e800702d237e2063c1bb012a3c1c9d5820b05060a6c713819f072e393a062c6d123c6512c0dd80950daa0f7406380c5021b092425181ce818b02540dd944b0da21b541ee80c723c604349d491e3039e1be40ba806909be0ecc0dd8095018a01943368e211da6098c24841cf800e4c7a086c1cb000e1a4c34586cf1bae2d1465e806901fa255406e843b09ea1822063c3b323c6072c0038df91e4a3bcc7c186f909a603cc76d83990566389c14c8f0703fe122c2cf40c3817201cc0608007018637ac7bd8f770dce031c0b48f30818f001c6f583ff0df23cc2061c0c7017201cc0608007049a030c0868df51e7605a607e8069013e1b3c0ba86f9050e021a086c4df03761a5c34585790dce195c1c989cd068e071c0b58111012a001c0ef80f70406067c2d08dc10b2a04343f3818b0f561d4a061c0c100e602e40e780c7049a1a5c34586cf09fe030c7788f050e320d7c31887030522325c609850902d1030e06080730172031c12686970d1615e43f5865707263b740618509838e0d1a27fc0071ba647b43f58df4839f3c840e785790492195a126d44b0376001c34b868b1bf23c947798f8901fa0194a2485790cae0e4c0ba86f9063e0d1c76d81c7040e098c101824d0b421da43f287e30b25031e05c80730182512c0dd8095000e1b5436883b307ba031c6f58ee91e2e3ddc03486f900ca512476782630922098470e43ff9d9e3c5c36a86d30d9e3bfc161835f24e5) (ReplayFast.packedGroup 6 0x1a5401e8259005a030493b403d806a00f407f80c300da021c03ac349060101ce0178430807b00d4656806d0016001c6f58dd3007a37e403a8107017e37d437383010c62137c16b80070f0237140318dcb036a02641a48073151203240a780e31b8206746de40bf813a07443804075800e32b46e9863109be0b5c3c08dc500c6372c0da809900da37bc0c380c90e5a207c3b687c900e628e414b82850022082424b8dcf095e2b9c6de40738e621ffc3d3872d103e1bf416b80070f0237140318dcb036a026418f809d0d9e0ecc1cf86e71bea0744a418195165a379c08481151b9e0fb46e08209008a004a01ec0071b9606d404c8cad00da027436780c5277605742f5866704b6036c0168194806b002c04e86cf006a07140ca802d007a1b3c14a403d8d9e002c04e8035038a065400c802102061e0434b868b068e001c05f803d00ea377a01ec6cf013a07140ca8109003200840168103033206040f387810d061a4c34586d300e604440458087029a07dc0b280df007a478c8f384790bc21334300818f047e06344ff8ecf1ef638749bf829d16a100f601e86d30996063477f8f7b1cd63dc470e8097037e04e426c80e7266d037e367809d032a0424010818103ce1e0436993bb01ba132c26884f901be05a477f8e6b1ee2387404b867482d305a41c9416582ca3982088c0071bb501ce08183d3240a0e4c00386d31ba237ac6e28dd30642123c31881111bf24eec2654035801600d47a280071bbe030c07f80690daa021c039927b035a05cc7944073800e377c061806901fe021c04c8ea1030222540d98781007a1a5c345834703ce02fc77c86311e9e4eec7a381e309a6032439788110e823ca40a681b3000e377c0b99436806b002c3c086970d160d1c01a80c301fe01a436a808700e649ec0d69425060101ce00587810d2e1a2c1a3810d048a1b54368807307be00d40e7c0ff0601030e02681f280e700d407f807302e6030c0e781f38daa47920e7c0690f021a2c34a808b08f2154a0c7c3a11df906361c987fd091e063408840c3806a01cc0b9818103ce073c0c780c283b31b1c1a9418f80e605340b98781007a028c0c78ee927be3bfc1118f7b1d9e082c04b86ff0bde124a0c7c03d01321ff40ec81bf03e618c472782610216063a0f9c1bf1dba3a5c7838f011d720c8407885ef04ce31120e7c03500e605cc07f93d90185063e01e80990ffa0764064872f10221d0409c818d86423b743188ef282d3123c088416586423b82088c18f181904365b6865e81871b540d640c183a21542039c0ff00d21b5404392bf009a06b201ec06300ca396201ac18103ce1e0404e80070d9e37446f58dcb1b8a019416d8099036a0c8401a8df909be18c46e9871318be49ec14a82971b9e36f401680e3008204fc93b848f03a231243738df4806b026403280070d9e4eec6f7818709a6032439788110eca4e4c12a820504160a546e9400b801632b401e8e87073a0314742806709b60fb403980c11cfa3a0473f80071b8e03f46568e7b05ae1c3403681750df2021c73b8019006a012c028829902d237fc7418e5101ca12c40df813e818332b43868e811cea06d40628e8500ce39ec16b8e7d01de032439788110f7e0ed436886d507c201b4060820d2622096a060ce7d195a39ec36a86d31cee0b0c14c8271151d01ce01e8e87001632b41ce80c51d0a0fb426d8e811cf60b5c0038dc70e1a01b407f93bb1d12116c0398e7502ca012c04381751cfd01ce03381b501e250c201ec0731e5201cc005803d000e377c07e806d0c9101d604381751e5101ce061803d001601b434b868b021a01cc0608111068201d40f98f3c80eb1a5c345834107264fec03a4073807a043407e800b00e601b436a86d10c920f720b4c06d038e0cc40a5410d81860d7c039803d001632b400386d50da61b3c6eb818d021a073c5688c6705ce2d746ed82c3041a05a20e7c00727f647b2086c00b0daa1b4408683dc831b001c6eb8df9039e13fa086ccad021a03dc04d80071bae01b436a86d30d9e05a41068dcf05860a645ae81ef241e47b20b4c0c500da1a2c34a825906624ff2086c0071bae37ac36a86d30d9e0b1c6de865b0536478c5b18b5d09961ca2061c03d001632b40368ef7000e374c060c0fd0c9101ce01e800b195a01b436a86970d161b4c08180c100e6030c08681690592012c9fb808702ea0d0479e818d03e70a0c798418d801601b401e8cad01861a5c34586d5021a1b4c0b482c900964fdc081808702ea0d0412f808b013607cca578447104505a608182fc8187040c0618300821b1be408640c1807a040c005806d000e03046f5816500960bb404340c18016031401e806d00e603040b2804b27ee208a0b2c103195a1b54369816507a61be416482f882cb040c65686d50da60934086c06d0d2e1a2c027928f27ee0d02060c35f018a4eec0b480071bce03041f680c5000e379c9dd8def08b6019c1af82d7020632b438686830d261b4c36780c305f22b9c14b8dcf0bc608243ae876f10221efc21c85eb0cce13e48f68ad10c22324a061c00707a6376a060c007277637bc08186d30d9e36f426584af127a32048f681cb09f252ba039c00b007a32b40038dd326c6001c6568dd3020601b404381751ded00f60058cad0e1a01cc0608f4501864eec1298ea103623c340778cad0f4a))) (q (ReplayFast.packedGroup 6 0xe9406e46c783ae1c02341c1d7241d19fe29292668ceb0c1c1b0466d863e0ea215fc31724b21ebc1db42bd857e0af437145c98b921c5232ec31f06a5196e018842c8cb348d411c465782e64c222c7c58f0e6d192e01182388c930fbc1bb45e987fe1e1a2f3c04f261117960e985e38226052a162c03f01490b0616286e1058117862ac81e48b93110c28145af81f6130405a45a98e46166699a93a28b2f128c1dc459587ea0fcc34f44c580aa0afc26280b48b1f110c9d1416f81fa05bc02693088ae70e0c27f43e382aa0f8a2a7c6bf068d0d1635f833e867b0cf43488344827f024c09f454183664c8229fc54f0aa114f604b875c8a7701bc5cc45098d42489201ec1b30079140e0d98adc8a0306cc54344ff80b208e203ec06100f901e6030807880ff018403f407b80c201ea040c0610101062604a81888153024c0544285812e0a120c5c095031510e60338438814b024c05244978132125a21bc067086d10fe033843e887b019c21e425580ca0952127c065049d04e60318138892b026424a449981321262053c093014d02ae04980aa8513025c14444fb8d424842043c06b010d136640c880c89af20643cb44d190321fba258c8210eed12b6408873a894f207477244a5903a1f1a251c7b70f69124e3db87a089231edc3c8448d8f6e1df2245c7e90fa911fe40387f8889f201c3f843ff904a0ffa223c8250fe510ee3ff875a8027207c0094433903e1d7a206c80f0cfd0ffe404867e80271bf4009416981d201840b443e3821e018c9684165836205921eec0f500964c221edc6b524c10e8635b9262873f027c91d439d8d421b321cdc6a124110e66350920a816b026c05a43978d46178a12cc06d04b10e4e05084a484bb01b412e425b80da096a12fc06d04bd0a5604f8294851f027c147428d813e0a32149c09f05250dc63678370871f1a9429e437780de113a0a5c06b029502260348088811f01a404743738d4617821b7c6a30bd10bc635185e485db1a8c2f342e98d4a1502171c6a50a750b7e352853e811701a404542b38d421b2a148c6a10d910a0e367837684f31b3c1b942618d9e0dba01ac4890069094e0039344849b059c9764247800e37e2122c0071be508ae0038dea8447001c6f34205800e378a0f9c0071bad079e0038dd283c7001c6e841d9800e373a0e3c0071b9506560038dc4831f001c6de418d800e371a0c3c0071bbd060e31d86e282d32fd403c4163838e01ac0b192c482cb02541cb415d8982146a09ec78d0277201c3bd411f81d64b02084c2d101de0ed417a40df809601ac24640c98dea0dfc8eb40c581de30ea03ac3e30db60f6a01ac00b0d2e1a2c01a8781095900d600586cf253a01d401a80ff00161a2c34b8343253e0f240c140c3809e48c2043c04d023d01d6088803580161b3c1e287ad0759002e03a8f31001601d4794400b80161e0403a8087038a1a5c3458341006a1b3c04e819500422c4201ac00b03021a5c345878100ea0d040f386d1006a1b541ee808703321b4c34a816502d2132c8f18550810f002c03a8111010e315493b40878f0204540bd80868183024c072829f0082029203ac0350016027400386cf00ea07140ca802100324f6c6f58ddf0132065c0cc8781000e375c6e293bd1b7a37041688063037e00fc06080a50e42207c396873d019237bc26e91e31be90306003829705361c4c6e94075806a002c0c08007030e32b43d280c1112a377c7a28ea11e1a018c0d98075013203bc71f810b029e3d2c06181d1018a4b72061c00b030222547508e3f029e00d478680ef1e8a02640038ddf018606cc0318cad0f4a01b404e86d5035a063407a8f470116479c23c845101be3cfc7a180c907d64bc2060c0350016001c0608deb1e2e3aac03a80ef076a1e047358e470216001c6f58087029a018c75593df1435030601a8187195a1b4436a83e10016063c03a8c550181031626e94568183002c01a86d10daa0f8465687a5031e021c0a680c5037e018c061806d013a1b3c0ca81ad021203d4045845101be030409d87430ffe1cc43e0815d23ce11e47518ea707d610da06fc06d09a20372060c00b006a1b4436a83e1195a1e940c78087029a03140df806301320304036800b01861b540d680f501161b3c04e8195021200b40318099006a32b43d2878103021a2c34a8e3901be2d140f3831f007a1d0c2a987ff08f21cc40ae40df80da037412c84ed063e04f478d40c5813200d465687a50da21b541f0800b0f02394c72e83b503b2037c26d91f7018a39a20ecccad00ce25f473480c50ff9063e3c080071bae4e3c6e28dcb037e0ed40c78dc10216053c00387811b8a018c50d418f800e374c6eb86d50da6067408a8dbd058e49dc14d8b6903a215c46fa418d81de026439e85af25d21caa0c3c00b006a1e0434b868b068e1b4436a83e10d0607620aec099094e032478d80ef1d59037e3c08e531cba06d4060c0ef076a4b82043c0c300d21b54a1a4075822a05cc9449276807b042c0a78138806b00d4036800b0f02027434b868b0d9e00f40e28195005a09648fe8340807b00d4005803d1e8a3ca40c080071bbe030c03680ff010e32b477c807503ce0964318802d1e9e4f9493b403d806a32b4036800b0f021b5434b868b0da21b4c01e83df068228e494782c9017f03e4180403d806a01b400587810d16) (q (ReplayFast.packedGroup 6 0x188431689eb133a18f42e58373083a106c4dc8587135d214642888f2923b107424148f391e615dc4a448f38afa2512428c57710a223cc4ee857d139523ce0c388f3123a26cc2bf89bc923b061c4a788f38de60e8244cc02904b121464a38851113123c61ca82bc913315dc48e83090aee0e0404d809d0356048447987dd0f0e4e544eb827d06c20e544f04851813602744938899013602741c081ab024215f442888f1128247724a7c5830afa26c24a3c8c30afa15dc4634941902a49643ee493f8632124440d86c4927b1a8c49ac63d0dc5248e04d809f058e0b0431e88609243113c3c64917813602740d545778702026c04e857691f31494124c6bb0491061e0c3892091df23bc113822f111923be434822911e922ae06980a10762002a2bbc1ff0351061e0b580cb0142005c01486a10de60d3c9848259070221741e983c703fe002c49a857711ca21a40c382391156245c11488f511f209f437188f301aa032c04f863b11de147428282eb22d1245e04f8922830f0f1c1e98381013e245c0c3457781420e0442e83c7001607fc1e986f30d421b8c2bb8917118615f44634917802e00a448b863d047d15de00b8029052e08e42bb893c9247248c49f835f22223fac1349122927f446c8508321221515de050809f0afa252444482271246275c2bb827d223924f644189bd0b0a268c31d8621137d24d648e89278afa2462491c09b013e027482a90cb05364332490c381013602740d481f706ad245e1c0809b013e027416083d30351245631088a0920b0c0416048d38e6a0b22457c2c7112b032c180473989b61ce2432c5cb0d3d218600b8029047d216e92188288f2b147c265416b90b6009c069814b026e026c04e816b10ca225445787950db62182457c02701a6052c04d809d075222661c081f703511e563ca83811c95225604d809d0dc2218643081a88f2b0284005878b112a1e541c188af11323c9c37148af813602740fc81a88f2b22543c588af0f2a25ac2ad855f12ea258c0fc85c10a2225c42c089648f2b1ab4184809b013e02741c3889122d641ac19281db0f2a135c0d292590f6204841db8319053622aa457c78b122e156c2af891d122607e42e085111232160448a48999132156c4b58387122d22664ba83871239225604f809d21ce45bc1af919a91231ab418483872499219601380d3029605ac42d88650db60e0c1c083a9112105ae04d809d02d6059c0d24891813e480c496898911b20e1c8b5827d13f9219604d809d10ba21860b181aa90bb026c04e81a890b7009c069814b0136027442d816702c621744ad92030db606a242ec85b02c6026c04e81a910b6239448586ad060a048409b8381063224ec3c38793103a0c9242dc02701a6052c3c5893f013602740d281f90b062522412c0cb05f920863798290903f16344a2481d8722258240cc21504b5204610d821d0d3d203e34f821d244d20361c187a89013040c1e982f8900f026426e84a68fff03940778f8c8ffb014c07c82af01691fe635786ea8ed7040c0e580dc8bcf03f42f34743809e022216cc06b05b11cce2e285da8e3f1ccc21b458b8de2129635b849986a20a4216cc06f0aa9004614d801085130b34167905e830b016409a4011814a2ee42c5400989be18c416c80e7095e029c38f876b094a125c24c800900221d0c0c282888dfb038401b85b30dfa1462031c06325b91fce02e80328413082414e858a8fe3174435e869e815f0bdc1bf863f015e0b1a271c4e30bda10e21fbc4ef07ed1fbe31a87eb870a09dc13047e985761f9e07c80b48fcb48fc3d842bd84fa191c8ba418785860b1c37c8199057a06340f3835f030d1f8e1d1830b04c11f8605981ac8fab1f5455b862117d51f56315861d15611f461f286c70b811f2637986e28f8f191c37547c58de213ea3dfc2e30d320dca3dbc0fb0a390fde1fb83768f6b0c6c3d5c67b0bb51ea607d80b48f4f015c25e83f108551e96930868d072d1e8e0ed85bc8f430e341b247998126025c1524797828a1e4635f855686831afc1a0477f860a0e44192477d8d320e5c1b9805d07e610aa3bdc525071d1dde0fc85ba8ee3108c176476f8f3a48fc3ee476d8d7e05141a046378c8e18da3b4c1ff07bd1d9e20082e28ecb1afc0a285508ec7173c01941838d46060a33bc67706311d8609982de8ebf173c2e680328cef19dc362475d86f61b8a3adc1fd03e203723aac12f071d0a9617782a48ea71074171474f860e0d9a31cc099012e18e23a5c8170fed18e62e286388e8b0db4a0447438132137c253470781361c1a3a0c01904711cf632a948707e2133a0e1c059047d06fe0df81b90e7906fe0df9095038243aa0dfc1bf0376070c84c473d837a06ec85c473b84ea1ce61f684630872127c03e46fb8396041437d47358d4608fa399c49f00f51cc6398918d08d2461a398c45708c24622397c63f09991cb60b3814a8e571a7c90b80330b9a09020b4c3b5036a05a209cc1bf064204e2259c0e7008612cc0544729820e0bf2390c0b3035117ee01d807c8beb17d42fd869e8e3b025c16b8e3080ff118c2f8807f0e72093a38cc3c50e190f461ec83d10dc51c4e29282e28e1b041c180470980d6074c06e4705879a1b8a381c1d502951bfe07f8657809a195a365c3ad075e0df436546fd8952029a366c1070a351b2e18592268d93) (ReplayFast.packedGroup 6 0x1166037806b0d321a342ab44338c9a0e443fc42ff88c21154814404980920ad62c482d8855b035c37a83ae827f01bc09f82998532118422e91a485334684237919e846701bc0348463245507ae235847323750126024846303d5082616a820883d701240378b5916a22a6c024829903d6001c22880d700de01b403585b308b2468485f915b22123d940748155036611ac13691bb05ea1b8c119918d059e1404a35831f235a0f041d7423380de008c1e682b5225a00ec037806d22b609b406680790e2a1c5c985843305fe081c14b82ad046645dc307846785aa2e9215ac2b509fd1166239804885eb03640668ba0859b0bbc4b3429983d6001c22880d9019a01bc8e38f6908d211bc8de91c50b7a06845dc41eb80de1bd40f58299059a16c4386918e859b01bc522918b08de463214cc6f508ba118414c85b1148a464214ccac9239107ae231806f00da0a640f5915d0b622baa14cd1a1234611bc2d8919e83d70a6437886f500de11cc0f5865d0a010a66037806b217e430423785b1217907ae8e385b5221101260378069009248aa09fc06f00d240ac8188459205d01260378069009240ac22f90308093114406c80cd0a362a6c5a882d903d604fc0244289875240d209fc06f00d237c46f284551bc1012614484a90b6616c43928451019a01bc035806900be008c17a904b1f863f847f990430366012414c86e3097218fc261905105fa0a3c7d084db204a0b3407188b7027d0a660348ff300da402414c902504c60e0443882ef0706218a17ac06f00d2117c233903e85330f3438642898e4a00540118a4909fe1cd41c191f083d72a6c5a882d90e4a114425f8bf523e207ac011857283d72d145a88a9b05b212a425b84c1097e11445fa81eb019a0a24180806f00d20a62144ca9b05b212fc2288bf50e4a47c41be82e1168a2d4454d82d9095212dc26084bf08a22fd40f58725116247c20f5c5b30b621c944e0828905ea07aa392c06f00d6208a17ac0230fa613fa144c06f00d20a248f883cd0533408422f9024851301a45c681f283d70ecc17081eb06fe0b2a0f5c29900d21ffc037806b00be008c149883105120b3417a8fed1f623fcc7ea8fef036607ac26d92d685eb01b40358069008202a4392872708761e1417a826320123f5c7d981eb82ae06cc0f542cd80da01a416782cd1ff10a2603487ff00de01b4035805f1f3a3e347c78f9f1f223e2c14481b304c6136c958429980d2008c14b8293116e3e3c14c8f92916f0a6c14f8fe491630364034802307060a4c33188b1126e3e547f3829d201d22c606b83ad00d222c446788db116e0e34323903c926f01a41778937131625fc13e864720352fd601280150d4a1a8c2174bb98dc62e8625f851a97374a8c0f34b99819a0bf25c6c0d900da01a4012948716db00d411544b981b2033425c851a96cb009400a842f0c7610aa5b1c81524b2491a5adc32123552bae037806d22b62bac8ac4b5988e211cc8e14b5196a201bc0348fab16b2423c237909096b301a40378b511f56424c2288b1d212211a484685b3004a00543bd842b16b213040d24b5188c62d425acc0d901ae0334010927506fa05740d64b578f8a2a6a5a9c6f124c12d4622f80691f592d162d08a9a9677172c1cb4b338d321a342a94b2d8d762b5a303d2590639125624a843e8c07181c3468602963b11443e54b1180de01ac84e815120f91d2631f80b3099d12563a48494960b035c0108a1b24e91e263c488149237141c48d4935926a08fa15fc305057d2bae037806d00d2116423790028bd317a418b4add8d6e2b5a56cc06d00d601a456c8fb302be41d256cc06d00d205640a98fa495af01bc0358acb8a4a154a564c70d23252aee331860695370b6406c80d70b3d2a3681881571f712a26010801502692a1e06b80cd0702080a3aec6cf0eb9295e32686e894ab0e449288a53876e2936251882c94930054011863b0c7e09023f0c3830fc1291e1358fe6948b03341804a4186f20f82464c227045a232251cd11304da3fc2511c26904ca448250fc06f00da234e2e586048f970364066851e8f831b7c469407b8e361f0422e8437000a01ea3dcc37b06e11d4617181348957012c07a80888817134c255849508161ee43e54189a4320dda008c21704b100361af829b0ea20624000800d00211d463a893230ee61c9429e80030149286e1be86e280230b3400843fd8a560ff434f425585aa09524ffc05b090a10b24fac0f5011527862dc82d90a1d273e1c181a9035a045493a47e386f21f8a4e6c06b00d208040bc49c18d9e0de437147d78a4a1afc34f47d38dea488a3dac04d011919e635c9260880f101c3da85370cf219f42ed892106311ed63e987d7089e12443da49b38d7e15424d8c63325561ba24bec6e112eb06a40d38053016925b62e5837292d71afc2a649658c8a171c3194963870618fc05982c6929f1044210803280e70064039494787220ee2440c1871102251c410894f12a327cc30b88a0928f22044a3894f8c56184c44949479102251c35b88a0928f185c4f988f38de613ea440c8f3030e035406988810d6a0ec44a7892d14120e544a389fc929f0354315886b114a0e5444d89478cc6191c8ce49418b96249e224860491032144493861d0c5618a444688790c7a172c1b9841d083622042c3887c924f061c41088511142)))) (q (q (ReplayFast.packedGroup 6 0xca439640478d7617fa022c095021e06e4975403d87d21354259872326b210da009c06b08a2004c01e804708c2117486187cb00d601b401e80130092011c23090ab08a201a40ca845d2186115c85d8045215a09a409082b5218a16cc0bc909f02b620d2023c06b00d2117c7e1403f82421dea01ec079002608cc024803d002600fc0b28a9a807f054c22a810b02421144037806b00d205e42aa8725153616c402f8fdd03664e8c39f8747266a4df49578759007e011a02fcbf5014e0bd458281210349011e22a845101b201b40349001008e215c2f986652089011e06c80cd00d217ac21f851b000a0fb425480f3208212ec7cd403f817610d442b8b2d0bc2213a01ec0490216004c090806b00d2029405b8fe102f206cc01e84d5086a136c829885727464144596873f0942213c9be9043080a011c42680f309763e8201ec0a500d20124090806b016e05e44178fe100da402401f8013007a0c7c190903900be01a4024812100d605e4829850710a60ab42e0405f836601b4034900902161c6481282cf01de018a01ec82f036601a4036900902161144066805f007a1cfc073932b01e2038c07790531f424094053904307d2011c09c9017023f0abc17e40e780da01a480482cf05b640942359038816f004c0f58232814b01a4009804908a2035c066814d029e3f84052904308a6414c05b8165040502de0ff87ca814b01a4024814f1fc205346f8806d2012091401f812108a2035c06680a520a602dc1018a8707ae0f1c81c83210dc61144036806b16ca0e3c48d868f0d3a0d1a05bc4510092048401f8069029e3f846f88245016e0f5c1e7811f0dc502de228801300d20124090814f1fc2029482980e7016e047e3bd8b64816f01a46f88245016e1b8a073c4d500da01a4804810b01ae017c01181a303360e0c1be8fa11fa60a4c04980e70372405c16a871d093619b481c403f809201a401f811f02a2054c818411f802601ac0348fb908c242d201fc13f00d201e4009803f05fe40c201fc45101b2033428f811f09520124034807908a2029c7cb803f00d63ee408581651fb606cc2d480f2823f01240908451004a005412840a781b203340ae407988c6004a022c2f517ea0364066870d0a3e1f4c17e4013808a01bc03c801308a20a64052c1650f9501e6009804500de029403c8473231901e622880a717ea004c0248045023e01bc034822308a20364066801500f22d640938519101a47ca08fc24308a201bc5ac82cd094211cc0a880eb01b20334037806d00be456c8df82cf023e1c5438b937d0dfa07048e342cd88e641ca128c77b085507060e08806848701bc0358473217d029e009804500de029c0f5cb1d02cb16cc16c412788a201bc5ac82f503d5029e053846f08d246e2053d1bb08ca470a052c3d3148901e65ac84c103d5004e022804900de059487f825121f2004c5cc82bb00de3a9403482230971004e037806b213a042c03690f502422c4401c845100be009400a905b0126038403c8723014a029c14b84a907aa43c47aa82070e2e004c1218403024e441c297842a80f301bc82d80e100da43d40908b1100724e94136807884a30124022816500de048403690f504d22c44034806b02f220d20b2c16504a20114024815b00de01b4035836922b242f48c5810b05990da6238804484a301142388165008a0124037806d00d6467c8ac90bd021629141d983c516b60942166c5c9023d059606b806f00d605940d981b1036a42c484b90b7059a0f041b483ac859b05940d9806b00de06dc8608e67009201a4111812108a22c748f885010359059622880d9019a147c022804902ca1d6416693a502b601bc036806b088642a408585988887056c090845101b2033408f851b019a01bc3f084c105fa1cc2166c049024206b4022804902b603a401c8759274a1d5c9be845101b2033416687bb014d0f5600a864a859b1b7c370806f00d2088c036906d20c6047c1ea906882cb1684022804902b603a40f2404580de01a4024902b008a412a09cc0970416004a079c0e3014d02de2da82d8808b1144022852f004a005403780690a6a40fc21584a916ca15640358fbd02a6042c09080b71f3a00fc09c80f31fa206ac0dc838327461cfc9be80a701ca197209cc06900de3e740908fdf035a038c0b240f380d201bc6f2822303361b8c15a806f00d241342da8a9a816f1144012801508562d94036806f00d2400c0358fbd1bca088c3d384c1208e412404c84d30972408416780f300c606cc0dc8fdf03323f42022c06900de01ac7de8153024202dc7ce80451fa20664166404588a201a4037806b1f7a054c08581b927461cfc12180b71f3a04840938047008a40fc7f68139059b05e43bd884e82730334262806900de37941118025002a068c37183d715ce40843bd82cd085602cc45e40b780d201bc0358fbd021602dc7e881b90b1e183a05bc03f00d201bc0358fbd021601b480180d7004249d40938737095a110c3918139274640d405b81b306da02947ef9013052e0a6c32ec8092041183e01f812682cb01a4037806b1f7a06cc085806d2006035c02f81e50eb21d5c99a9303007a04e418f903507820ea41ae836902ca3f422b9c69905bd140606c80cd0986146a27fc06f00da1aec30243d587aa1c32054c29f015112e652283d587aa1c12235c3c51489) (q (ReplayFast.packedGroup 6 0x148433f91ee8e8f1e2c53241898e261d1c4d2857d0b0a108c6a089a1134606224d2c713083a108c3a389658afa16143148cf08ff3171c32987ef0ff11f0637983da84a31afc12847478e8e26f44dd8713083a342431481891b091d8652986ea8e8f1c4c20584230b0229144d289a70311183e1138316831310a420e84170d461b3c2928ae70ef604b40c486b700660c4434f41898b9e172c0c444c586e61f041b7440b8816108c20e85810c5233ca205ca7d0b0218ac580423383ae4902012c7270b461314393840b0466183c2be8647004a0d2c66486f30c0e1614698434b986e0bbc3a387c8804b48b435186cf06160d2c35c8cc9168a357c01283fd87fa0e4a119c4c50e4e102c119860f8afa3592119c4c50e4e102c244857d1ac608cc2e5862919fe14d41c98031003a0fc411c82f08a6b18ec29a46078d4618ec1a7440b86fa1b3c6b7864716c618ec307840b0d82181c177876118721f5e2d4839114a51d8631d837d0d9e1b0420586071ade48b40128b451ad1009635c830b0c760094916837d0d461b3c050848912ca1d843fd8385091a098423483fd04ee1f5c8e64b639ab61604699460f8c1e35b2393c025152e1c9a5adcc3f0b0230b25acd21704712d462c08b7c968b4fe425c4b1d8c8e18cc33986ea87770bbc1be87790f6247341548277014609840d6838503b60eea393c393006200743934b11844e1e12269cd6109a635ca262c4c5105720ac2c1857d1ac120ae4158d6a81cf1b3c019831101cd2bae37989c08f57108c17144c58f5648b457585250afa1312575c7ab15d52c161f88392898b13146ca44d38b1a134a575cda5245a2b9e29284c4959318743148d1e8f571eac564857d0c3a362215fc2ef045e0afa564c7ab152e20523d5c7ab154318746ce47ab9b061eac54bc42314fb29f4547c423150f18ec1b94a7d8d320b8a40ac5850afa34fa3d5c5811a8d12b65ca8d9d045e12b41c79267025e345c2b58a7c895b12b43628121102a0b7c3f6925908021eaa53dc12f05d112b66d284ad17c9246e367891a94af16142be8d3a949308bc1168a96948b29142c0857d1a9129166c285851a81286e6238cd9072236624fac6bd0ba61a7a4cdcd8b0afa367a4c9c22f045a2a7a4c5cbc90b022f624bfc28f244d259e4b3857d0b0a350a4b3cd4b0b02361a49bc9371986160466949378afa161466049218b0235fa48dc30b05b122c691f84d1063622c42ed48eb80b610b246dc121248d233e20081210f9522f61138b228f971f2c39948b78d76039a458c40102420b7a455c6bd01cd21c602e805905bd21966af85811a691d86329876125561fe2431c6a10d9e0c2c35c869e90a71a44302480d986e15f461c45a3970215f45c142338d52356c6af880d0ec2168c119484d86160a0a41ac391057d20363b092ab101920c611682be905f08bc1168a8e8f571eac18b482b8afe160c6c1482384b21812406c6530d5e1ba2404c57f0b0e160c69c48078496445a1a5c30b0fc60e8c35c834b014a0cfa3ffc22d15411f5e110876386de0e5c21387628f97248418e47c994a616a23e0c69b24651eee18586bd068514ce35f886487ff171418286b10f0a1e343c3844f07fe14cc399473b8e76473a3d3c7e50639080610085bc8f1308bc3c2c305062d1d862e386530c651d6627980dc8eaf0de418583a306e11d3e0fc81348a330e4428c474b88fa014424245978b2e20b23a3cc370722359239fc01313291cee18287888e6f172c398c6bb0d3d1cb63ee8319060a3002256c4ad0d891c9e05091b705c60e3c1f8812d00651c76a4384e7099d1c16689856b14f51bf630e861f1a5519d621287608cdb004c4cd465d805a0a5229ec0db0a79192e017801d0269183e3158b0a8c0f334466485e10afa332a2f9c41b0e9103660918318804b009406c45e18d421bc437145c98a5600ca2d8c1450aa916a635883910dd507b60f680dc81b30364a434599a49219d22c7c21d041e0e5a29ec2950062521a29ac41b12d9146638792468a030ff4a4344b98b9612e2269c6af14ad131635b854c89731ad42ff44b3a47e0c72256c6071029126e019831308df14b434f446b8d32155a234c52d028e1e42232d24708c31f941df44578b1a46ba221c01d047d10d617b82ca88171a843e444058e9e4924a0644038a2216e21f5cb63239d0fa631b864708fe20ac37543e3884e0f5611b82ec879f19343fc43c1884e133a1cfc01311d50e66009899286d32ec4375400d85a200321a7c6cf14350bfe26d873a80ff09b403f407981d201e217ac6dd0f8101ee076807a85b70fac205424381d22ed2054c69b0485010602080a885b31a943eb42d583f216f2166c2d70a79018e0e88062856b074ca5542af87224942003c0072429012e02589f4855b0d3c1cc42998d9e22aa12ac095012e1d3a128c30b067d090e1b8828306f60e7a119c74b0d89088e34d860483d71a741a141c183ae167a0d1c20b04a9042e30f810a8337187c30a86291b5905960b28d290c8a34b20b2c64d0c8e34920aec6bd0b9617fa09fc6130c562bda09cd22b08c62d62093c10b1a4218ac57a410b8c5a18a459740f38c16187c30e8d2681e334843098d1c81cf1a7c2ca80bb8ba600ca05bc3b1075e029e1bc9226814b085414740798372055499d83e280c713c42cf405f803a0fc43a840498226) (ReplayFast.packedGroup 6 0x102e0218025043a274c4e886a10d9e35fc2058c4b06161c742bf8d670a4a19fc38986751a2622ac30a8d9a88170874021802519ba2e4c1778d9d1b420d2e1c886470f910876021821d0c422c9a10ec21d00862024205834b1315087647986cf06fa1adc02186a10ffe1e2c292871315ba259433a838f082604b45c883130e4e064434f821d124a09840a5832d05651ffe3f7857f0ffd20565c3857f17051ffe3108b0a8fdf188458b45e9860a17a238ec37d005a1c723f6cb010b022c5a06cc30501b1010e4798042877f08bc1df47b38a4622c23d3c181034d141e3269130877f1ffc5a44043804a010c1df8a56898b0b9c52943bf8afa010c2c28815134a20245bd834b845e0b6a021c043004a0d2c3c58c388697010c0128c310afa36345c48a731b12191c17781e1077e1ecc3888c390ce219fc2838d0a85b71c4c467877a808715f402182db0b062e0216dc67f0c3e2dca021c7ef0d6e010c3c585831ac219cc1a5404394f21fbc1be89650b060bbc0218bdd14ea358411781e10ef60efc09087a680871adc367837d0d42191c02185250e261dec0968add0266104c5c8831300660644408892504c2093415940438b8a0bbc5e8822f098a1ebc3d987ed09621fd43888733055218cc30f867100860b6a53cc57d14f2160c6644a798cfe187c65b47ef94f21e2c3f74a7998ae15f453c4b918d6e1a841be85250e262b740998c35101d29e66cb8b9114f2171417781e117c208bc1df87af0fda176c2c184010e26359262bc57d19b5315620085da8b47160c2d14c4d855e31269258784988b191c1779194901f1b3c407897e98770d341484c398b0615f46ae4a0d8452283261bc675186b104c1894c318afa3352617c0fd035930b69278c178fca0c625eac58317a9304e20c8a7a981f00b409a4925924a1542606c37300ba08e2362d1d50d89159e2b38d0497a707845134bb98c562af25ccc10504062df606d851c96cf0bbc1758ade96c70bcc5b34b1585de0bac57049bb89e21952377c52b0d3d1166273865483132f4c2c1857d17a1009622c802503121bba262ca6d098a2f62406c2f3152913161778b808623015c0d5402583120094262831110110d2e5c08cc90c8e0d2a012c189004a202232cc94f06e5109e32385a8804b2fdc31d8025084e106c32c47ef8afa160c6b244278afa109a339c34d0565109e0c4858319fe18546af431188b21ad450f85cb06fa18ec5fb8427072e06441d78310898b116435a8a1f0b9606241be830b10c62a9c3f784c5032619ca401c6d924c12006052832b04c11fbe1be830b154e287c2e5863b17ee0e5c1b984150e4e083458a46e9875e0dc2210c42105e100960128b62898b0c2c3748bb8804b009454d84278c760df4262841b084e1e545be47eb85ce2952012c45903120094377c6f30c0e2022012c189004a2022339c6730dd31b6427d46738b9625b41cb877d129e11241068604804b00942bf809d17ee26ec5cc863b06e6106c684862d162d00961be8189170635ac6658d6f004a0bbc32386e91002474c2d4880d06161fac33946e9831218ec6064673900620043fa91d30dd21bbc33987ee8fd70c2c0c48d6b06fa18ec6b786471ab615c43f58c0d8ce213f4263841b1a0218b458547eb900620043fa91d30c6e1fac58e4c098c8e1ac43744c058b962fea493c6bb124d300e3c28227163d3006224848497fb172c1784bfb8892011a5ecc1e1077d2f4e5ec8bd28a9f05142a742518fc602941d1825088b311645b1c189101320245b14bc98c52341a5b1cb630b0a15f46984bb9977248cc1cb45338d4614ca5d0ccef0b0a34025ccc5cf0b9a1c9a5bec37d177218ec1b98397082a48d4393455d8aba2e5253ec55b0abe158c52e465986e60dbc2e78238878348b42a640b18c7602c41e044d38d621baa22cc63b06fa11645dc8bf70cb20e5a22ccbc90c762fdc22c837316fa1f8c20d839725222c5426989a714fa2f12269c63b17ee11641b9841b0312134c5da8b130c5a3412269c63b17922fdc22c837316fa1f8c1cb837d06224a4458a83850836134c2c1862b0c262c92269c397044206242698b158d76505a355c601089a198a269c6ab17422c5426988271052496440b83170d8a0c145cc4b15962a186c6bb44d38f8e134a5fbc63b003a02c421385208abb15742b08d1897eb35bc2b28d06862348bc11c831104c10096031802488b3064c0c8809d0b9e173490c84590e4d2f662bf8bd897931bdc3034bc782c647aa5dcc69b0b9e25fa5dac5830afe36125b2cb651ad92e9617383b6974335a430c8d009733159460d4b9594fe298c2ac8a708467034c11947958136028406580d50f2921260098848971b027400f89a296fb163c1474b658afa358a5a2c09d01a60ebc4d14aa7813a00a44bf46ab8d521ab43558c5a8b8f171c322863494fb18a430a8bf088b3167c22c49bda57a0f824d3c6290c562a9a4d2c5850afa2f1a4d1c37104f2027c18949658196034c101885c8e4f0df418980330e3b064c4bf431386220c4c01940f7834e06ac07b82028a431c74266440b96a22e1a0c4c7270312148438989a30816291420e89648817062438989a3083a102c6c286291a11102e39381890a421c4c4d1840b1489268e21484170a4a1adc54d838f025a2684019921901a6167a4d0c6a30d9e0c442e7869e8a43))) (q (ReplayFast.packedGroup 6 0x1bb61c686ed17620d923d9c26f04c63ff23a5c6bf0a5a0c3c34f471da36e00cc096838e8ab3156438e8bf48e7f1afc92f47338166132a395c38d06d20d922accd2f1afa15646d4471d8abe156c68d4705a282288c80e4623862a16522dfc05b026916ee1c8838d180d16660a487908a63135c4144117822e046434f41f581a2036c10141ed83ea07b2283c3bb228209b480e45018396069a26cc34d067d130ea06838d0b3112ce62485a8893b01ac06b83ad0679113e05681a888331d6c06e80ad139d0eee13582751ff9039e07385010fee187401280e70a020eec25984d88777009437a84fa81cf039c1dd86a506fa0c2c55380250d9e1dec29286bf101e2b5c20c43bb8c3a039c35f83bb089e188c5a98024889f1afc0128b531af10eee30e80e70d7e00941dd844f0afe1eca227cb5317090eee22780e70d7e0c2c0128b530775113e07386bf004a2d4c3fc42bf89961cf424e921281cf1874073873f0986171415f8bab16de2d1c5aa8391060a1ac43e3882724b2202c18c85230a6204841c78b84857f130c2e280250b7e08cc455822f057e141c2dd83050d62113a2ddc61f184d0ffe35d860081cf00941be86cf07fe1a9407386f50dc619041ff850101cd141e30f8d2e8a031b3c01286a506fa1bd437181ff0b82132625f8712898f154c381854c893312143a59308883306440cb819d0a0108ce20c851124ce0ba429382330db2133c263819f0931039e30e80e68933484c2dd42338b8216e40cf92130991039e1ff86a5004a0df4367823309320c2c553871d0ef6149435f82d902660b8c4078ad70b2a039c2ea8191032e0674395865f102214041c98705174e2fcc6dc8db5045e141a382c7ff0e0a1ccc1178581171d14060218500893308cc1ff84990ef6149409082e30802130c38282bf0f961604399470597be16045e7449989861a941be86cf09322a9c38e877b0a4a1e2c33f812102660b8c1aa866d1156100445b87cb0cbe08bc8d48647175512661be869d05c6499c33a84130cda2d14189423387fe009437882330d3a1a441858755093108ce382802506fa1b3c2f086410de20ffc35282330ef61c4c0cb84bf0b81248653b858114d5130e62e8ce91b720e4426148ab8c3e2f12261c8ab174d08ce012837d0d9e1ba411981f1098522c60fc85c08fff447c897863122611cce3998b7e8c67171431947f786161c7401286f503fe0df43f183a307be0d2414789bd0e9f006c09a81ac8ae31624157456f8892120a1ffc61d07fd134635e86008987130c0d443ff87fe134410e830b0e9e1364259802489b335e45eb8c3d1ac635f42e286b10c8e13642ba856f1361136632384d90fee20a4319857118111d3e18585bf8e9e1ffc2bf82be89871b8c26185be857f33645c78c4714360afa3ffc57f17bd1d3e5c28d7917ae30f46688d630b8a10346be44d1804a1bc4348926087ff0ffc268821c8e6708a458344d1804a0df436786410bc10ffe39f83fe880f048c20343ff87fe009426884b38afe12ca268c02509a2144430f8d0489a311f401244b388fa14444d2447d8dea49121ffc7f90c461fe493e87f907771ffc2bf87f9004a36645ef822f07fe311c35f861f1a1e14441778bdf045e0eec05182a90ef2134430587331b22100423e43bb97be0094367874f0a0207e40cb8a770776048c25945018b7617042cd86d90dae1404265474f8e3a00941be897f035206ac00d874e8fff15fc66c47f98c422c4a2f4c6b1072217a2206c22f0d621e246268305092215bc20647b38c422a5239fc7c500491c1601286798de219e2311c57f1b2918663d485c08bd3191c17787608a27293437544ad8d6a2d4a10ec21d0afe0c0e2c08d36843b358c2c38d408087144c28680dc804b0094021821d095a367c18185e90ffe1e2c33f87048607087401284ad13a2274c0218d9f0bd2186434e830306162f8c62586ad127e048416f87ff0d3a30da30cc5e90d4a087401284ad0086367c4e889d30d9e1c746bf85811a8a149433f86751a2618643b38d9a8bd3087401284ad0f92359a256c21d008600942568a570cfe049a256c21d004a30e210ec8b1043a010c6d280251541087630e8043116208745f38921172e0c2c62784ad1b51176e20982e2895b1ac41178d850b8a0c14227c44f0f6615bc604444f8b8a17a210ec921043a22c40218025089e360c6d285250b02351c25686a91b4d113e3fc89211162113c5938b86889f1fe42e2821d15ba1aa431289211162113c306862313b22c5c2c08b010a4a1a941be8aa70d9e19fc33a873f0bb63452593c62316ea19fc5a84add92421fe4458862312ce19fc68d49d996b619fc60f47f9843a22c40218b97045e276449086a50e3a0df455386cf0a4a29e452287f7105219d46d487f91b461d9e35d869f0177174405d421d91620874458804317cd1c9e2c18b088bb71fc44fa8726889f08bc2f48523045e0c1418b878d089e1d9c2ed48b18c3a15f44584a7989a248fc18e8317024219ec62a82de916322c40218a450cfe269630f8d0e8f67209c41487b31015262e3108b1e92431874458c043176a22c226cc3050d62136231ac6470c6911f6224847c919f12c43d748b180862d92023c69b008d22ae5f98ce9057e3172205c60d0c4a2c9210ec625155d010e479821d0086009420587ff924235123e4c57f1afd) (q (ReplayFast.packedGroup 6 0x292607680eb1e31127e24f843c93c32abc5f18229168522f652488bd172522c623b8552910b127c21b42cf83fe16f2127c6d70ab60372103c207059e093a25ec4bd0861157e2ce85bc84f71a0434381cb04f5156e2cd89e088171a8c6538beb197a157c2ad85630816187450b440b8dae330445881210dbe245c351888515e62c8c655840a9983048434086871982154c0358cc302421b7c48b86a30d4232ac5f04cc38d46187457a4cc18d461b7c36b8cc103f216f40d6854b02f211e40254cc195e62c8c224840a997b2fac35186a117c21a846538ab70246287444e88a10d4632ac0858afa9957048434286810dbe1a1c22485530a9a17fc0a18caa97d718845f54cb1950a048c5f84beb8d461a840858ca702421a8c34286810dbe1a84343862b17d6279c69089eb02462a0c65785530a9a075465685ff195713e46558cb103da06b2658c0fb01ea1212657c449195b1a8c3508be0995701ac09086df122e0372653c6a30d421a9465386210c5635c2653c6a30d421a94586861d16250d9e183827d06cd326e35291da992f0a2c1ba465b8036196a64ac4490bfd323631e9284987718f41cb4c31986200ca3b5c4f90ed52b9e2c48ae68497092c61d4003a2b2457c8a2800320c5321e36a86d305860762642c52519071afc0a285529903296c1f8800a8ecb14943b24c738ef6016c1714c6f872a0c241b04c6d8c760dba635d1970be24522633c0e100f92936526827104ce4502526d12104d6443a4a3ca4d128d31962dc81050b79318663091570bda4582630c5f10bde47025f0cb4f17c22cbc3058b3498bb2cbc55b822f153d2ebe113822917d52d3e315861d0c262caa59fcb3f175e089c5a74b3f845a08a459f4b59809e2d625f0c6210c2e36b2546c89901b91e0e13a808083d307a421d87828ee72a340b0815521691c0e381816102aa42b2381c7031f6d14e629c816118b91c0e0ab90248a733fcc0ab8fb08667097c12d8333042d0cd690b81c2856b1bd40ed877b0b7a170429c877301461a9415a8c6103aa044c02d81670e060cd45f04c618dea16f40ea806b07021bd42e085bd07ca15dc38042b58d9e1b54250800b056a09345b683e497c32f8462fc38103512f86035809d25720de43f183a3061620442ca899494a741342bc904690b70fb426d84388fbf033c06d851a8f9f1bd42e0436386120d8a0adc15b17c23e9a25dc05d0066105c25d47cd812e025482c47b78bba12ea311c031005e188a3b9c1db0dea4a042e046fb809e08fc11c863d06e5164e37885c0842b085412c404d809a04d225ac4b50551141e1e782f314a512ee02e8240892f174422586048783164c0c593030fbd0d3e8db82e285a7484c1e0429b80ba2a82142c4bb0f6d01c60388506838b1ac442d925081570df41b8868904f2027c1a7863f2481019e37d84e90a9900260e2809d020a1f32002c4db00ce02640dc8eb126fa02aa001c63105a6137c2578009053600140018497050a1dcc3e745ab813e026c1608866886f136c1f68436836f16ac0db824287870f2c1e186e282b7056c0aa9076989f313c3d74c5d82aa429262dd14f0642466a62bc0eb00f931561be8370989f1e6c54e48558c1a215261dc30906452e5e39291d88ee301b4035871f8d361a341a145038c7a15cc176445d81661cba1f1c63f07c50b5631d87708083039402042c58de20b52071c0e3058901ee31e8b9680bf1ae43788c3a801f0fec02f400182aa01ec22e921b0a06003c000871e88c311843ee4c4b85ee0372624c04d0111305e60b8a2282a3422c8188151216910d614a82c8815b02b421a4c3780a20232266c09b0142133261ac1470aa60ddc2a84c318ff21ffa60ac1450eca303634e83408e1f0c1c1c6870e980f1a444924b8d86fa027404f80d30d962e325fac5cd082e0dca006c0e500192f860ad814f1f6d2f7635f855287930f240054bd1870207fc0d64bb583ae0eb25d0cba10b06161c6794ba78d7a1812294c52924e92e6e1c9800a825f245c0978964972f173c11a8396972b04640d5458f8b1e0a525c8c1c524e92e0e0d681a9022a061252bca5719d92656019819313451bbe35f86ee87330e64009855b132922de13e82a28f4716243d183b88b23149445b418f83e616440c74b658b0e2aa233ac5250ce911be35d846e96b7027404f922693b30e344ec4acd871a2e92550c0a1159907660f9800b154207625a8c0cb05f1153e19f854f06b528ae3718a2b03512d1602e83728b234b342c8829b03cd2c9e34d821118192b760e6811b02951d060168740952b1c940d481ad013a2a5408a93b100b6002c566c3f100652a9e553907f1f5a055483d4aa7954e3f0c0ad909e954f053c0a88fe095434b2c5cd4a95806200b493a92d501b6296ea43800a8e1f1c3c18b437789ea0dda3bfc6b10efd295e658838718c1288e1c683b893b32e943f2940c898709f426145bb8d7a1fe434f45678b76159a4e8c38d17f126f611384048e0b1c147f48a23221d26c6113940c934b075c2aa48ab819e0eb2407c3290aa5116e22d847120551ffe35f846e8ff30c343fc449d80da12722d7c0570b5d1ece3c5835a8e0b1ecc38247f9861e00ca3fbc391072a2b323e5c01310ed1b163628a5b0ad23402362c5630ab62972354c6a90d89140628080f68acf31b41ca8c148abb15745ca85671ad9) (ReplayFast.packedGroup 6 0x2172054c00500520964069809f013a088c05b4005814e028404d8091013e02741d88137059a20cc49689fd13120dec054816b12b60af41c38fcf20223e6481b901f1f7609fc13e80e509b606e408780050e9a123c991818a8153027c04e827901521b84125437b931224b404f8029013a27cc12e837b12b60df413c437b857a0e1c2f88ffe859b029c09b83b1059a0dec11e897a86f700a42e586b510450b360538137059a0dec11ec0d50cce00a412e823d194d0dee06a866713ee247c4f78647072240f2166c0d50cc612e215ec09f013a404c1668fd0847b17c411e424ba5222cea09bc37b0496102427d80d501a6026c04f80290db21b6c37882c70b3e198c25c825d057a24cc46f8a03070e0bbc09b42bd871a0af446388cd08ae230a15ec38d013e0bbc15e918513ae16344e244098496102406a80d30136027c4aa840d0db21b6c37882c70b3e25244b08663116a207c622440d881221bc30b92610d6a2532125c4090762092c49d4409813e027413c89150dc21b6c204424b8762243c12588bb1306035404f898f0cc623c2204c017005208e43d2424b921e0c2404d809f0c7a0b0416388e904421b6c43a831724c21e1c4c786a70d6a1e4c1ca824b12f50dee1d8837b13110ec604d809f13ca214431e837f058d0dee450892d0d460ecc1d8895b070e0dea1d8c01f01a603540658a8d0532027c04e8283122a0d4c34e869116b229321bdc3b3003e034c06a80cb151a09044f9835318d50906065801f01a6035454686630c0504de13e9162814f029c1208136856b0dec1634137826e0a22111c691044502a604f809d050602a4429413781aa034c00f80cb0136005c04e8a8d026e0ec49038657034904de5a982b5026d0ec635a839d026d0906053828903471ae406580170ce64c2209bc1370c16274c2be89be826f27542be89c2814f068c09b80d30482029c4f989f7129a495c1d6897b071a005c014825b112608fc7ff82671fd5029e12081a3026e029c2f883b10c222284069802924ae0eb412d88a510de16ac7ff43b181a600a44f589ed1296495c1d68977071a096c7ff4241834604dc0538017013e00a404e830b06ea09041d885f10812232c477825b1fc5102605385f1002e00a412081370c2200a412d886910ce08bc7f143b1802e00a404f809d06160dd412087e30196278c47b88cd045e096c44982f90677291c7f141a3826e029c069823d0be2278c4f9891f13ee27bc2e281a3067623cc1d7433b91ee24544f288cd12f610344e141a381a60ec40d1423d81aa199411e424d86be24ec40e890a847b00a412e80a1200a027c126900d0bda27ba0d1c16b0052097406a809f0cce068c11e824d0be2247c4fb8395129909367fc8631201908f680886312079068e014825d014240dc7df900518c20c8448f413781a6027c04e823d026e1a4435e80b6826f09340d18137041211ac2ff42b581aa2aea0d1c1a3049b093406a80d30b3e0a7435d8acb13d6102419d424d847a029c06a80d3013600ac00b809f013a15142cf829d0b4227ac204833b0a5e0b8c3bd842d049a27fc22891e3086e3e847f082b50d9510de050856d0fb24bdc21b902c8813187c4ce851109090cee4dc89eb014e00ac00b8431135e120c204899d08be410a0d1c23d0142027c04e81a31f9640547da90190af20cea0d1c467047a034c04f809d034610fc05b869d0d22153221fc0a1065a40b20d1c23d014e068c19dc0d3004e0cec1d7814b055a272a19dc0d50d7a0cec55d41a387da136c2f580d3013e00a404e86bb087e1f0c93781a3016e1a6c41141a3863e0cec0d18fc90af2402a233c5eb014e028404e8faf1f8a3efc2bc84e107da12547e280a11f7e02747d7857901363e2c2578fc11396035406584a9095a147211ec23d05110a7606a80d30f8a167a11ec23d0d6a035444c8aba847b1ad406a80d30196026c00b809f0052027492b884d053a0a4436c86db0de2198c2cf8301058e08f423390112032406c3738902853b027404f884d24ae034c065801700520d3411f829d120616ac4a5886f108a239449d822d095a252410181e11fa916ae00b8029047e027c04e838d12ee23a42d588749207005c014823f013e02744f68961114a240c2d5c22d14a50a7600b8029047e027c04d8f9920223fac14e85ab1fd6032c1388301203d16ae06583010b55294e7e3835f1fc9279604f809d1135245604f809d06f609e244dc37904f1119e04d809f0582119c31089e5119609f44a54467913616ac13e886e851324544f540a7989e029c14442cd86be40d2144c9fd013e404c05090470c62413c104c0d50cc5029e04e8fd1013e404c050904701aa034c35a80a705221bc4331859f209e294c65540a78136032c00b809f0052029c92b823f1fda241404d8f9d013e404c14e8b5110ce09c481040a78d6a17ac04f8029013a0964302869b0412029c0c3420980520964801801717d6027c809826704124dbc2334209813e404c105809d1fa2026c7ce80d3053a0824166835d0511313e627860b0c2e2232655c6311389329e82785ef2005313e44980170052096c801826717d708fc7f647638c761d8a2b9c4230ae60b521eac63d08520f52289c38d0a26288a5c9c38d189e288a5a1c6890dbe1b7404f809b16b60b1c42842f58d121b7c014809f002e026c5ad82f510a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec292854c8ba317445e146038c7e1d722e8c62d156917263158ab484071dec292820305c516e6632851b0b71171e323864d1b6916b66db86451b7116ae276851e8b531aec2a945a3812e4eda101c5b9178e16f2081c103040515b62a98113098d059e3508aea829714943bd82e300b610b401783f507e20fbc2a6855303aa059c9ee814b0092002c16c456b8b42168a2b3c34d24050ec6035806f0761000626a800083cb06cc0f244f1883631b225ec4f10979159637a89c08abb0d247254545870e0e5465f416984de05a2029c1a900a6069a289c27d0b8d138608c85c88337066c305861515e9066e57b861f165503c60cd80f081931a0434580c884cb13842898fd904ca43ca289c26f04c63f5a270d0ef1faa09a4876424b809e0232120c24b201a09cc88b423d847a090427085ad1471138688a826d1fe908f611e827304ce402c2d6900689bb1d5c3f183a3023620641a344cd8d720aca210c5cb08410c9e2e8844b0bfd07a61938257117e32043ff81e8897b0fc4a4344b98b0e34f21bcc0a100da1d620a9c37907bd05460a8815320f2057c7dc415382b2054c7d444af8dea0e043b4449580da10221a0c773068111ae150813d062d0bb631e82ec88cf1a3c3a9445784fa31ba21fc1290fc110e61be86cf086f1a94371440d8c7e1cca079c38107c103c607980f0823f03e408f4409841a07a21d8cb3309fd0ea601d807d910a01f21c5c46309c50e2608393f285071ee4052828286f7204414a41d383a626921bac06901fe03720f4c5950fe503b6076807c821304241da81b503d10d762ae86c514fa15ac2b28a6e8683440c7ed815921350cee2b38a5685f330441ca8c6885af1fe41a042cd829226ca15ec08705030a0479b42b58d460a1a156c6a106b6383a14ec0570d461a941f884bc85131a841ad8e3a8503102c71d427f8816390a13cc6850d02325212ec6a106b63762126c24d04da099c7f4424da21e09cc7fe424b84ce09b47fb4241a1da09b47ea423d84e6099c7eb41a5871a0e445ff4071834a01c419d41bf872227420dccaa5105e2b8a0d2c27104e6099c7fd405180a2022a0d1c0ff011d061e2928730826f11d41b940b78c7602da072c09b013a317a05bc4230999000e05b80030c3a18ac314888d10f218ec11e40b7800602dc3158882816f000c2c0862b10f902464a382ae8007024400140a7883a1c4a048c09109f61bcc35b80a701531b6c4b240a7a4c20acc36d8917013602740b881a881231f1400140778b02272a022c63f23b5000e4a880030892267431688a0803f0c1c60b40038006032c02280a7016e007c1808922803f01dc00f80a701960be4139827500c2028404d8091002e027c014809d047202a48909127219a449482e911904b60cc419584db07da118c07085eb2146448c21c81b905ae1c2a05bc6db09f501de00f86b916a6220c2be8888803f01dc05380b7024221ac43a801f01a603540658a8d10d20c1418c878723a61e4c45285a9246e190c2f78603112502de4358875003e034c06a80cb151a026c0158017013a06940ed8869060a22945c686b10fee21bc1dc85130f62190c26b8603246e17bc44940a98196005c01480a880ef007c06980d501962a34053801700520ebc03b891501530be411c807080ef0a74053801f01a603540658a8d04da02a41d780a1013e027403b90cf227644dc2bc894512e20e1c48c4077814e007c06980d501962a3413680a902d602741d781bf00c2028404d8091016e435c86a905721a6137423180e105ae01da05bc0a701a60ebc13a826d003e03540658a8d049a0c048a140a981a60ebc04f809d227a454c12690d8814f495c44080d324ae027c04e89e506f202dc34880e480e309b413a82732219011606a80d3003e032c04f809d00e215dc1c0804512b600941048375151a088c4a8404580e215dc4ee88a10052011412d86210c5a27ac4ce85350b0a26ba022c003114209b44fe8071008a22844a886bd0c42234c4f5404586ba018406a80d3003e032c050809b013e0274546816b030e453483090d1229644d485380e1006e136c1f6828104fe0112038c0031142029c00f80d301aa032c03840a7931222844fe800304ea09b403080cb0142026c048809f00520274054884d12b6029c17c88d904fa44cc8b3916520ca458c12d846309b60fb4070838b071217ac9ad40a781960c041c180a68153034c04f809d0d95029e04d809f058e18f41444071951a0d4c1808070800b1a8c31e87d2800702a409b8005014e254435c8b530346495c06a86610006062e31d8240800700a412d80d501961474001889312f627544d482f30a0a408a001c00303164032120c795047b106c266420986162d6a001c09f04120284630809b013a17bc2f6800321a9082610485ef0bda44e2104d1790be244fa0c5c5f1209d04de054800501960c0492b895081530014053820902b900161208005104a0014054809f013a04dc440891506ea0f1411e8691104227ca09bc895000902a6065801726120c041568950800b029c00280a9026e062c12580d30196005c98483af0052005c11c825d01aa0ab4333892d13fa23fc46c8a0913e622841138653100d04de00281370315092e04d809f0c7a0ad20c5c0d311020ea209bc0a9000a034c04f809d075e02dc11e83790d2227cc072c821078e) (q (ReplayFast.packedGroup 6 0x2b62227c01306fe1c9400a80230e6a24d215cc3cf00261bd4392806d00d20054011844f08ca0dfc371863d05722112232c0cd00da01a400a802305fa08e4382444f80da01ac344868106850ae60368069057209321e7c17f0c5624a21ddc06d00d242047d1826921050c6e06682fd00da01ac0348015004620f411c831b02b6099218dc2eb114d05fe0bf831f063616241ab820100250c6e18d88270c56281460489f88637004c18f817f06ae27341c081210dea1c9492c862b11f60c1418d8b11045a235449e89e682ff05fc1e783bb0c260ec442b43cf82fe217c1ddc01300d601a40ff834086432d4c347838e80272a6c3e2801282a318f464d401380260d6c0a841a1a2aa17c48d8401382a20c841a683cf0026068444e888b0c1a223a0d0c023002a004c11f80cd00da01a4180807080df184c44740138342004c1dd887f00de01a4241841b0b0e21ea0d0c62b03420544190834d00260eec4da84f10b0e26aa0d0c321002a008c11c844f0d320682227c63d064218ac0a8834d00260dcc20d89ab0b02271a1e7c3210d7a287c0a88321069a0f3c4f3862b11150f3e310815106420d3430e889c80270544190834d0cda004c43b83cf0c3626621e7c0130d7a287c3128996877701bc034891c873f0e0c059863f05950e661c1863d0bc10c865ab835302a10686037806b17b905461cc850902a20684190885f109e2cb4053885510ad0c860bf8a9a8343054428481a1024201bc03587bf10be2ccc27f861310ad05fe035806902fd06860a8806f00d62ccc2978069153606840bfc1f902fd0686037806d0042005409a9089210a13fc2f8885682a3142422780d700d601a419088fb140a0d040a88773024206840cb801f12ae0e7c2cb86e8873f01b4035833d0f760e141e789f0864301ac03483bb0682035c036806b08ca0c7c1d7832118b642d2190c0d708ca0c7c1d7806b00d205440cb81a103b6113c037806d15961a44374839f02b2409c1908ffc88cb035c035806902a2065c0d0812103b6113c037846511c224bc00f89070dd21a743e644658ee2246c24e43bb829a01ac0348464873f01ac44890af072225721ccc3bb00d601bc1cc86bf15950e661cc884900d601a40a88a890733113c28483bb0f96076c035806d067a0e14336806910ce05f4090839f03f20e6433b4867877601bc64247cb80d601a43e543bb80d601a41dd87cb82fe0d0442443bb80262444227806b00d2076c1dd884902a204841cf924724b21ebc1dc8391133d119654481508777004c48881db00d601a40be8121089e01b4034839f08ca0eec3e5484d8d6a0a42422c23f0e09113e54d806f00d62ccc22787c51309113e27f861312f107ee0fd844e8623016c18847d98d361a4434b869d002218123dfc06900d605f237ec41d24c21b643df46fb8d461b3c4d0849a841b173c10683968bf322f44f0442f95921bf46d841278fb2042c093862115f51026217842b0c762cea16bc069009e083415a82870116096412580cb01a2201435e86fb0bf210241f787f9006605040f485f725160b5a37dc20d009e0a1c12c808b01960ad40348695050e083412c814504951a5635f855316661a5434e85f78dde30c2204c04f047e172c37d4287900a0a1c10684090bee1bea204c4092522013c434880488132014143820d0bf21bea143c04f100a0834426804f050e201423b8069041a000c94888450d7a219c15a874b0811219e34992710bfd21362e5823e908b0c3c4224287841a096c027820d00d2000c433884d08ee21a4143894f0bee0ad43a586950b5121a6106815d047d213623b8867041a01a4426486780060834027806904b208fc0a0894e90a72a7c1778ae8909b47442d44119823214cc11f4845929e08fa143c04f050d20ce04f920e9063033c06d851e8fa31f4490643bf877e2ae4114822d16912096083851e8b5b171c2d645978d221a740378552879f165c1e7432f8dea0f9419780f290471a4434d8600904302cc31f8520903f0884a06481d8f561a6416a481785e620c2403c52505c632143b283ef06ed1ffe292877b190a04ac1f782e2858306fc63f40fd90220b0205cc0fd01711fde1a9817a8ae3166c2de45198a32491c0ed87870b7a474c2b842cd8b3a0b323f9c3ad18291f6630e81268fa30ddc599465980f6196233bc3b90f5e1ec492c88170ced1f3634885528f8747a459947b98d221a2434b869d06f504c61ca9250825704ac098803289bb0c3c26e41878d4a061a3c1c6cf190d1d760758782815b0e0405641bb8d9e1d72073c5d701cd00360dd800c81db11c407642018dea0802167c6f5059d13361a684cc864f1aec193418fa5fe063a3dbc2130f6d139e01b8c66892f1aec24b428589ce0a123acc02b0eb1100e37884028f4f024c3e647a58a4a31ca2c8c1cd2571114e3528590807b114c01e479586fa26523b4c37f08691d7636a8a9485ff03ac17f41d98d9e07623acc01717191d4e18689f487f30fbc1fc82de8e67016492a40ed807609cc07641eb8d1e07aa398c133025a02ea385c14b0741199e30180248ba3135c19145c98e1617245f286670ba11c2e5e685c90b0a2f92154c13b055115761c0855c8d8b107c16f46738b964fec2ff46678cfe2f522e4c5c917e6199c2568bee8ccf185c55a46578dea0e043e884ae8ca704843d346118892) (ReplayFast.packedGroup 6 0x1af43518003023214945fa842309fe00cc0a383930016213c4d9411980a216742e58c3b046e18f41b9807b0d461b0400181190fa20d7424b8245082a1cc208cc0510b3a172c61d82370c7a0dcc03d86a30006051430d844b089a00cc1d885a902320cac0bb40518b3a172c35e86a3000604dc3a0928500a214940ae85df00ba12ec27f820d0b610576351800306e61b4c3b84051826e16742e586bd00a2234c12b823900ba0572028c44d026e16742e586bd0d46000c028815d03d205de33183fe80a3014409b824b0d820d7412292850e8216742e586bd0d46000c0bb85df00ba2c9c27f84950a8e07aa0bbc59d0b960576543815c826f16742e58003072e2ff43698137082e061c1868140826f16742e58177072d01462ce8051026e177c38980510b3a05de31d815d8c522e820a0c5cb08521f4a09bc59d17fa1af409b83f307de19cc3cb41378b3a01445fe86d30b961a8c001874b026e10241d8844e826f16745fe842900a218ec40440518b3a172c59d837300ba014411c85cb0d7a083401184f711a501462ce8b3b0b960dcc351805100064a1402e83b1085616a40e0876480a3167459d87410006167435185cb06e62cec02e8415076216a41c281450d8204dc37b84230802088435e8033134e083401188d30c8604342fa85230dc6050409081ed02f201441be88aa82831b0418e87870f1e474c24581410d861bac2ac41418d5214dc5e4413780062cec2e5837300ba0ec41a4873f047102be2ce85cb0d8221042d5863d06e64a040578535026e1474914815c815f172c61d82370c7a0dcc03d88410d46000c4188517104a147c2608423082a04141d88033015e0d7412285f6815f1af405786f70c060eb42d440af828202bc1a481df022e05da2d5c59d108216ac29a851d245211240ae484189d213b40ae45ab8a2e18ec59d85cb150e017411c8023245216aa346c019085221045fa86a300060dcc34c86930d1a1dc242ac5250599121e20e8a7a8107000c1b9848701061342427c1d7124905f635e8239041a250208cc1410d7a0d0c16b817d02220462424c6bf186921161d882d89083000c1b78397107b10a4268477d8d361df23e8c24b186e0dba3becb27072d02e60be80b902f51db62e687d08e7f083439f45a9828a1af43b681e9068d125e35e842b0efa125c193844b0b52153241cc40f077520ce0f783de8fff160c2c38b008ff331cc01947e5940224da3e9c6a5029e13fa143c28709011f364ff84808f971a7419c8556884b0e0c164412b8a4e053c095842505d11efe34c8539071d1eee095838e8f5315fc2c18c908b5317f42d4814927d91e56352838f18e61ed408884fe8ee71e9421687128ee3165c16f476b83ae03722cec61d0b3916c608680228b3b1b045f086c1024e1afc00184490b3a1c4c3d28acb081e051c01980bb0ebd16763158b190afe2c322cdc003089216c42ce859b01ba056c0428c0082a70e8c0a94767a81a1f945004763869214ba3afc257174d1d6e09680328e8f19ac1db4733874e0372398c3b10bed1cbe3158b0c8a1f14ac28747259a2e161467c471d91b61dea29fc53f1a351c1e1ab852e8a7f15a43a343f78aaa14fc22583f68e070e0c39047018b0a307a37dcc750b0a31c2079c6f503fe03ca297c1ff0aee14bc1674545983615fc60e42c18582302c160854518c50b061608387037e30a2364c811052501b603681aa8d8f1f7c3d4927518bd1a562be8cf08d1f161467a46838c4610b233bc5811a1119b640880788cb32ef42c28bba80f30e0c03c465781fe0222009c0131065186e00986948bef004c2fb460d80261bea2ddc0130ffd165e00987328257004c09545938026196229cc0130e6114be009865683d3004c0f444e18026138205dc0130175143e00987668537004c14d438980260e22127c013049d13fe00985ba89a3004c3af449b8026126a25dc01309750d3e009834e893b004c625400980260022033c01300cd1196009876a88a7004c3ca41ed802607b2227c01308a510660098aa0879f004c36443bb80261c72021c01300850ec600987f886db004c20c431380260c4a197c01313450c6e009876285fb004c4a742bb80261c1a15cc0130eb509a6009868284cb004c363417f80261c0206ec01301b9056e009850e8067004c019414f802646da06bc1f90b2503362bf8af080f318fc05982c880e315fc685406f851602cc03783f307f61cba037c01306fa1e54019836d172901b65c881ac80d718ec267406986560852016c02d05162e42011c25709a1004e54d87c50046004c1d8806e8047004c44e40218dea0e049b640158b120b3a009ca9b00261bd42d080cd00da01ac0348015004605fc1e782b9069201c417e8239004220e441e82eb044e07fc07990a31fce09941c283a300f24e5c4204021879e004c15c834900e200840908023002a08e406682fd002607fc23240218046005411c80cd05fa004c010838103fe0cbc56b8135063601b4034801303fe099437a80cd002a2f441dd814f016a232431d8b9680e30f3c00982b90dea1c94036806b00d2113c06b87d30d121a041a383c500e1053e036806b00d2056c0a78e5704d2370a0a7c155029e36fa06bc013079e0ae406b849d07a60ac415d87e3139d127600986f5089e01b4034807088cb01b4034826500d61c0c29c8aa704c6))) (q (ReplayFast.packedGroup 6 0xe0c3f0859b0351139e42c84e687e712fc1f9459b822a16fa2c9c64b0b7e14822b9d3e507124fe420644438062110a293c7dd0ca62a72233c7850b9110e629385da878b119c37e4137a45a0f2400584f503821b4436a86cf176a0f14001813682831aec0a0406f813e01ba158c6f508720e8c15887e282a70d240a944e58c3a18ac54c410f89ca043a2b5c5cb18750d7634c835d05bd15a62bb815b08f9158e29284171092156621484170921155e23780330d3a112c2ab45478d460e5c34986e282f705140bd4503961615fc58b423987aa08e2176c2ed06ba140a07fc0ff05950aa6154878c850f1aec143453f8d7e1a7c2a9832d00150a3e14783c504c114de0678b7c8a47148c42944f1813e026c0658904857700a401585d48087010c27882bb0b81030e1ee80c3058d0ac615880f28a470bcc291452f8546233c5d2452d919e0a82295cb130c4235c2282c5050fd9148e1758b6e8a1f056c2e045058afa161457f44f18086132a270c0cb011112e601984e10226154217cc3f50ba90696432857f097105e627881a505f1043e0878178891f34ac67d848f1a1d13de2f785ed22a113c66528ce3070e3142267c6b10dd61744414421fa396087a208c411233512ee31484ba89372b742f283708883103c22084828857191421543738da6002c640849a8367112c1b941b18d7602ec3044195836206cc0c68781032912f691684c7005e0b4a24bc497167111be237850f0065087e67d85051a31004e10f80130c1112ee30f8a828937133c32a44998846145a24bcb07091e2c7a248c4d11089122e3f880bb09fd0e7e1bd807885370e7c4b18749081a083c04f805d07e20a6c229865c890f14442f94421813e026c45742c9813e026c164406b80d630e43e4412b82561eaa1f5c22d0f090f062e5818686ff2a041cf408f811e12ac3da8c2e85ab15cc16a835d826604b426843558e9210642064229905e06e41148b408637172c3b643198d221f2a0fdc37f03f500060748000856f016418d40238ba6008a02cc5cd00b10a1e367849a801f00bc00741bd8d6e1c2a033c0d500cd05e60de83c082d300ec0b4410981de04220bbc05b086104fe005922d097a155a066c02f0896033208ccc890afa322a041c52f00ab1e2c1ab40218c2618ac0108051158e014401080af0c56015405385351582161c55f4055804218ac30e80511589008602a878b015e0154010805102fa2d3a035cc391acd0156010862b0c3a1cbc2bf8b188043124405780550a6a18ac01087ff1616161457e4055815e184c3158021164a04fc08c841d090e2a5c1aa82b6804302bc028806b058202bc0358083015e01ac29a85cb0c560144360835700aa00840bb822118760bec0bc8a9316ce45f20bcc587141e0a1c55441778e762d941ae406b8c56184c057806b014e05e2035c13f050e05dc0358587160501563158613015e015418c817885e31b6436d82c28107122c35d84490ce61dda035c511083613c431d806b01661d0404142b787d61cec090822105be1a641784055980a112424592290931008629a838103fe008402a8b3b08421fa40d68c5f022a04d202acb8300aa0adc3f34491814e02ba245d3bb180910ae3238dae882342bc0ac902680231a74348801110450ffe0c9803286e71a243ec43558ad2161453443198ac62862160c78b02fb1aec22485250ada1dea0a1c1430491033629584c6815f02bc0be80cd0d82000c093863d00f61a345fa83ba82fb0c6431486c100a2049c06686a500061aec292844f0f160eac16083551e521b240be916a8633033436081270812000c18c844f08210c6631480cd00a20dcc3608127081219641828725004a1e2c215853f0ef6048418c878709224e5440d83ff08ae11a21b9c62906e511a65b8858116e5116e2928a78886f18fc21b444f8b961aec29287a50e26105c306442b807e0faa208c1ff0dea1dec3d29245025a1b1a204c5cb151d100622d902f08c6467a066c629080218a431580cc880318ac57743ff98ea2fe48ee8a4287e713040dd81ea86e701445dc435d95561cec56042fd831e3202143c6ad060a048c2b1893e84cb07fc012424b8d82049a11cc417077508361c1893c83db15ac40a4059882a2a1a02ac05500b206b20a0c5250d46000c2e587530e9605020aec03309a21bba09fc62b027d05060ae8417028105762e58bfd06e632340ae41eb8dea4762028c1eb00a1053e0a787ba83d7167435180030d7e029c29287a5015e1eac17185cb082e13fc582800b03d61e54195941683d7000c2dd876527f6008a0f4c00b0792063a0bec6290c562a4457c827d159d0146315805082f3184c587413787be16f413285c080a301443098b0f0afe2c6a028c59d0d7a172c0bc81e902fa177c02881370add05f60f481790b3a172c35e800302fa164c224852d028e154a0bec96d00ba05f2028c1e90b3601420f4c629019a2bba0bcc59d00062cec5fe86d302f2108420883b10b961af43518003089217dc12b88d282f3167459d863b0c522bbc2c38aec827f184c55940518b3a014405780a7027d05de3098a18827f014408cc62b0c262c942c18b0e815f18a409f40518b3a02bc08c8050826f013c98482d72452180208cc5cb0d7a000c22488d304ae046417e867308d1046614382f080a301442ce85cb187608dc31e837300f6) (q (ReplayFast.packedGroup 6 0x142435085490a86152c23a8477180213d405080a9083a02e41cb83510d360704199834681731a842ee8184815313ec37980a90a1215242a5847707de13d405c819506a20ec40e083468173028427d86f301521b44350854908ea11dc60083ef181e00cc91e81168143150c1c7802e80cf13441cb40598b6e16cc3898525097e019c2dc402f8a06016414b8025105600bc050818881631ebc56640a188ae0162037c6b3072219343b0406d8d721362035c1cb020501660f68809003201ac3108502805f1ea408c402d85de20d200ec3b10689006600c87e107061c8408a809d056e00643f083830e42045404e80590469006600c80b3070618f401687490ce6105400e81ab06fe08d40c9865d1502258a00ec01d0c7a00b43a484150ce604a4050402d80b200740fc818b00f6182400e805901660e0c31e81290356046c0c984351042106c05c801d03f2062c00c80b3070618f40b881ab06fe08d40c9870d0b1e258a00ec0b3070618f435180bd005a00c4017801d082a0d5422e91f307f61b3c036402d817a02cc1c1863d0d4600b428691f31026296a016c0b30c7a132c05e80b10ce6032c27784f3090e07f4044874903e21a8c00c802d02021774a20896303be0a6c32e8399075e01bc1ad84ff0272059430d410180320dfa016c0b30c7a132c058867301961d242118383046a48642c98079005a06aa065c63d0e7901b63a8806c817b00640fa80cb00b202f2065c40d020a060205ec01903ea521a050c019046a0dfa00cc0a101660e0c31e807b00b2182405e810100320bb43b4836f0a8e114c1e5859a8143028406580d50aee0602080c0590706182408087e1022a1c82080c0bd0d4618f40f785e702ba258c1e883d907a612742b9868b0d26091c1e4829109de17fc080415d8166016411b807b0c7a0aac0ae4181881a117420d851e82bb1a8c0ef858f0786114a05ec1f7087d02d605a8d51017a05746ba40bd952e19fc07840b58b023642029c20b1b5a02d465486cf0d46014c31e822a816b36dc05e8c59072a014c05a863d0d46171c32f8f4f045505762bf8d90816b36b46da85c5017a31641848db70b5a1ac41ca86eb104e1fd440586330aea3642029cbf102ba2e8c0c681810f0e4e540ae86f5174636d405a8053195106060c08dad017a1e2462c418d9aa217dc0ae80bd010505765d180bd18b236d40128ca91b6e16b43588368817b02f40ae8da3031a16c460985831ae9063659a862d1a4d05763b180bd9b2208140c681e717c22fc46da815d174618f405e415d82ba32a43ee924900a502f635281eb0cbe16b405e82471c9e3cf437f80f283cf0484658877b1ae9057635f8bf10fc6079c145830b0746057412d833e82bb2cd40ae822d1b5a079c31e86a30d9e08ae0f5818d9b2215f46d1415d82ba13743f181e705160d24542822b0639057659a87e303ce0a2c26e82771b6a0c2c36789f30f1a11fc310818d1b5a170c0ae83e31b2216046a8422b93e604840918d750a4a246c16f85f505f1079e6da87e304ee2e8c59a8bf105d6089c15187790eea48fc223860f0cf6063631a8db683070e34297418197e21bd46da860719520c1c029879d247e183c59a4053860e09f41b3836103020e1402940b58c0e039c6d6405381e612bc0ff8381034e1bfc09081a901f2028c02982e10dea08ac5d180b5030636b411782a90639060e30381831952063493d835f03cd08ae0ff838103521bd40598be1041a002c4dd82ce8417188459a42058afe35d20f1c4eb0ed5071e3058a34832b1a9427d86b70a4a11043bd86d1042e17443ad4101804216b2032cc5d00ca2ebc4c98b4680cb2cbc5d78b9c8097008424b4035803a012c0888259021a0964080801d009600bc018806516da00d41024065803a012c12c81e3048e0b7403281010d9e00c40f98253001608ac1d58295078e137c0f38783038e4e3c1058631250a065414b85a284a7007401780310912081620c8253040a1154122425980620962080c01d009600c4349868b04b20434123860102c9012e367804b01160344080929306e506ce01581b308dd0576351815c86471ac4191853124a11a36182839118591386173813c88af0bac09e436988ae0e541b4413d844e22dc09e89b0898b0e442628426892b183457182eb16d509b624a8b3a802f005c2704235846e08d4019426b86a21ae41ad4229845209d413691428453407c1358ffe809b06b40d48115009906e611481b9176e089c5b54675804a4b2a339c09b0142132a2bcd0330af23f32332c2f30ecd19561d5800a8c4f2a5c33f8d9f1a32189c594465388921aec2b64185822e0612297c2e70a5d190e27686648c3745fc33791a68c274c2416b928b067d183617982ef153110fe02c843f0c1301ec0198237056d180e214836e8bef161c6ba42ed88460bb22adc55b01b904ae09585cf151d17d641e835c8413348c2c68d0a81a719346d9405f80be035406985670db6167c10487f28a07140c2be87268be71a74186834e8b5316a4505822d144117be0a481cb181a1e421f2c6d90dc20f921a7c5d1069d176e099831105bd174609986c48b930e041d388328b63368c2c28d508b5710e433a83ba8b5308bc50642298bae08a22cec6bd0ef6112409985390c0a095c1a7409f813e026c163434f90720d3a293c82724b21e6c293459b8166) (ReplayFast.packedGroup 6 0x11c2078517190a016405e8443011a1c1420081f8817b1afc29287a5061a0c3c05b803307de154c19483390616011c2078517190a016422181a3080209340fc40b7801a0e0c42e4059801a0c3c34b83830c7a15640728420808f0e0c292863f02ba02dc4308434801b1e94006400f8446011c9fd8318801b0c3c186830b0d2e1afc1c185250d4a02f421b8003006603dc3bd87130b76003c2f98197033e487c2ac83ef0dc606f402c814b0aa615342008339066e005407881b1052a1194006861d091d03de186800301ee040c2dd81ed0c7a1a5c1c180bd086e04bc0de835a825f02f41d080f702060c3400185bb03da07d431e866301e20c3418783270065040e34b80bd193503de07b925700060c340f6812681ef1a5c0a880bd8706149436c80f70e261bd42da896b07de02f207bc6d9070603dc1d8809f07b204ba07bc525071e1a9436c869701ee0f4418586bf070614940cf837b058d03de186802b0b760a6c36c830f06161a6c34b83830d4a0a8c07b819f020605240e581c9067a082440240f7861a00ac2dd829b0db20c2c1c1852507f203dc11581990207040c13542a3861a00ac2dd86d906160e0c29282a285370c3c186838307ae04bc14d8032854710d40cf819907f203da14dc30d005607b418786970d7e1c4c209855902950a4600a828f8c4207e207bc5010b3203da07fc4ab01fe0222145c965006509de25d811a801b45b48cc917b20de0034872426b8f720b1a009c6bb0892006c00992290361098e71d8e3d0dc5096e1e78370848b1ed40b7824524cd05be1ee816f009909161ee816f251214a40d44195986e0652047c08f0489096613483e084a30c2c0fe825084a707e41758b6283570c14626839114aa098c19141958f6a0ba20b3c6f124c209ac901413d827a0a1c525413d846e04f431680b9023504f6527862b046d046e530823702ce28940ca8253147a04f4528811b14c904f611b8621002a094c51e819502ce289417582590d421bcc0d58227027a2c44521878d138204ec388863b0ce212d452c42538356096492b8a51046e059c51284e11486096c3e28a5c82cf0964145925702ce06563238a6482cf06540b38a64832b09dc0d582371096209c92c861714be06542b5881f1485059e51e828b04ee18f412c825302ce290a13bc277046d0a2e11b828b0c2e297a145c23704ee294453281ab0ad6088411b82f310961d9c0ca8a42850f188411b42778c42005212dc5a1004909660108a6284a70e5426942478b4200ba11bc259048e08dc507424784b6094c1238a170466187c0fc425b942a15f45094247848e094c12d87c51439096e053862903f109660108a1c84a728442bf8a12848f00bc50a8a970b0a283a11bc5850f8a285211ac28b06020bc208dc6b1023503160da80c482f70d340bd422b839217ba02fc34d00bd082e2e9875e84131aec2ab40138ba6004a102c41d0ac507f61e6828e836707fc1d182b101e61ca43e741958d9e172c351863d00f60654143846f061606ca0fcc1f915e615f457841f98f8a06fa01ac035173506fe0108afa82570df45ad83ff12fd01c600a8071037e244c0958544837f30642c3878b183501c655e80710c56309a038cabd00e207e40df863b0d4627045fc80191696115c61241bf957a01c40fc8c2918160d444268c230a0e181c0df41f98de2307c2c18a97183501c660c87c50e01005600a81f9184100560fe8cbb063e092c69086f300e2162400a82090406344a00ac02f03fa32ec00a8071849634840fe8cbb177e348c1c082051a2607fc038820b18ee0e542938130841711f437986a10aca13240de407180e2340a102c31f177e348c2d0820b18ee04c44139259040a1cb2105c5a103fa32ec1258d210de61a84333868e83fb07e46918c2115ea0bcc1a58d1e83f307e402887c51a4107e6689857d1a1507de557862117c600845f3862d01722ef20f6c525069d079ea2086cc83ab2b4c06581ed15a631a417980cb17fe07540fb8c9e82f32b4c0f381791939079e0fc81fd0172328a0bcc0cb0c4a328c0f387c102f1032e0288ca303f2082c0658c9c841718845694205807e00ba0fec62b15a507e6569862d18e907de0378ca483db32740bccbff18d205e440b8bb283ab2ffc63485cb194a328421384c5104e2d7c92c81d51875079e3058c9e83ab08843c28bb28093075402481ff03de167a0eac4af0b3e075447c404981ca1a9438985250ef61e2c12486531902016c09681490092122a0efccf918e22dc422b8bba838f188c47541ab838e06ac51d41c78d6e077c292883f038e28d41e28a2d03ce185451b41e78d4a0e6c2e5926124721b443798429082e13fc1a841ab8c3a28d40d581df945e15fc51841c78bae077c51984ad038e28da0efc57d146106ae31480a7145906565a28396830709f40c1418d8d5e1d820c5c3a51481062635f854e830b1a8c39b4181967e2a8c545822f158905c61df8b31173e089c5f6416580ca3afa08bc5a9022d057621c87f882531d14163411b85ce0e443b041198f1600ba08bca29146a089c50b41158042041617d852304760194890835b0faa04543c581050a550456291862115d22cf43b38adb0f1614ac2c380e7160d04162bf8d8a82030cec87e40cb8d6e1bf401740bd88420ec205cc6b70dfa02a63e2802e814313ec36886d90de6)))) (q (q (ReplayFast.packedGroup 6 0x23cc4fd88fd000a0e1404c8097008e27a431c87fb092609544ac83a3140e24ac35883e8808f011c00c89c90b0226b2023c8d713f6227c47e8093012e089c0238775054d011e04c8097088e18dc503400591fa011c03c89590d9e021c002889f0c4227a2043c04701e60b840ff86f5012a0264049809711ae227c11382a108d61dd433e87db13921ca4946857a80f309543cf847f00eb025c50380990c6e27ea023c04711e615f44e440538ede0952023c8f313b500ae005802e805333ec2c08d0e801b1b3c32a400b8a4a0e3c006838300961e2c02385250bb6017c013800700160d6401083ab0676409c8cd802908e6046a014c3ab0676466c813841102c2058c014400b8a4a0b8c02580270016105c093400b800e0034440852505c6002c096802700961a940158597073e071c002803380422912015c00b009600ac00280c90ee500ae2928383008e176c0968007001a220401982e30096014c0b187030055014e2928383008e176c0968007001a220401982e3009601d48f583f700a501d62928383008e176c0968007001a220401981fb05c6012c909920100a71034015c07b0cb5003629282e3025a009c1c180470bb61e2c025800700ea07ec015832f001a17941d28577180e2d6a015c52505c61e2c2ed805f025a00ac20b83ef098e1a4435d849b04b61554275805280eb0e0c3ac800d07de131c3488c5503a61ba202fd21f011203d40d4400b8f16012c003852505321a2c2b684bd00164a542f28c490aa204dc134927f03e5011e3c580070a4a1a9404e8add0ef604cc096819d032e01d435b87130aa606ec1f7805f0066165c36c804680eb1dec0ce812d026602743c5804b000e14943528079010e1aec05d80750cae04440c3808d062a0844408839f084a18f4341871280eb0e0c003877b033a065c03c809d026604b404380bb00ea0084045809b0d9e0cec794409b813a1dec099812d01761aec0ce80070a4a1a940c3808d062a084407e408d813a04cc35d878b019a0c4a045d3b107560dac0c3407580ea0f9409440878e26012c078878b000e2b7404e804b063601ec11c40798f16001c1ab405382720054125860b00a5017e1c18437009624f40de4059a16640bc0ac91a48097001c3c5817d004e010e389841d17c100c698b82ca80530eac08040278f16001c00ec8f3002f1adc1a882b2802700a4013828a801b00cc1898c96800f1494006800f000e1e2c009867f0e26103c00b8393001600c435f8805003a15441a1855309ea075c8f4859f08fa0d6a00ec05d0d7e0072018c05d0d7e092400ec14700f20cb43094013803a022c00980178d4a1afc0038525242e0074438823e8027001c3c58013001a007400b803103861dea00bc52510e21a4c3528713002e296ca43853f00b1005e34986bf01a21d0c088860506560cc409f40138a4a112c22682e314b6149400388710da61e2c00e8383085a004c00b8673013e1c6408840138a4a001c438801d085a296c916801303821494367878b0d7e0e0c1c78551028e091403c40138a4a1b4436982cd0085001e3c58007003a003c5f04007800e1c4c20785250ba21dec096800d049218440a4804b0066095c009404b89e21dec29286bf011a017c00e800d05b20aec00381ed04321c4c02583470aa626cc3e183a7088a11f42cf404b8d4a023435f80070cfe00341fe852500be007416c82bb03da20443f18219001e05242c881fb010e012c22280dc809719fc010804a811b001c33f86bf0706149436986d105920e3c1718b05001604b405683a70ab62494043807880bf001c33f800d0a4a1a9412484490c22051c0468693071e26ec29f800b00be4a2c043408d800e14941248147001a1a940468c730915023600385250492052430880d50ad2167a003c77b011a001c31f801d0a4a003436986a50fe21dca046c01d0117003c078404b8cbe02d42d68c610482012a003c7a501160e0c07f871307060b2400e800d0d7e14942a989b307de162427a8377085a02343688a5b000e07040eb8042811b14e416c408b87060b2400e800d0d7e149435281470e26016c07f80790b2a10b4336803280f3017c1f882d280bf04449ee800a808f2044212401d803a029c34983d500321b3c31e800d0706149435282e3082e2c14005804700b214fc196844d136604dc0e081d7013e0db202cc1112516022a023c00b0a4a1a94403804702224a2c044404780161a4c02c400f801a14943528713001e108c20b841d008e1b4434983a107b62c1400580598a7e0cb429d4047801e007631e8713001a0e0c29282d9030a17741648204801f23cc00686bf0a4a1a9400781450ace017c1a683430da2085c2dd400f8d7e003c3689260801f1afc40183830d4a003c29286bf0ef60cd43898c73001a165447984f10776204403c88eb05b2086409085e10dc60b0c21282e101f21bfc3868a81090a08d4050801d03ee032c3ee92590f5e1f944b3401d847a1412007c00d0d7e1a94389859505b21dec2928c73070604b4479839d07420a2c4b286d90426204410c801d084a1c7c0ce81490d95003638987a5061a0c3c006809b00660fbc35f8525001e154c1948508801f1e94186830f001a026c01986970ab2103c1f7800f01e10036006830b0a4a011c16689ce808f1afc29287a5061a0c3c05b803307de154c19483390616) (q (ReplayFast.packedGroup 6 0x2a04017850f013900f63d686a106a61a8c11d8ebf037206041d7817107223c9a000ca81195a1a8c35081150e1a02fc0e78297024e17ac35086a50d0e11442248c8306b609741568e9d1e663cb426a803d000210f47958e5f0f7a051c9be85bf01c60a2204ec6a10d46049a04cc6d704f6157a038c6a5005d00a632280d2803710ac6d5401580ca38ba007c09d001e01c4017809f1782006c35080150a4a1d4c47685ab0cb100560388029005e006c3688567000e094c17d819503e5003e00d88f3015201c404f8015013231e4017801b001e009204cc0ab005e0a4420485850d2900560fc80a1044200bc038809f0132006c1168227002a2cec0078b76814307e40558665014102ae04f8d15005e0264147801512da108c33b8cf280e300a403880a9997215f465b407180e2346c050c57d00f101c603880a103f20e4404c82f3112e0d2c3d792590c42005459d822108cd01c614780708143027c68a809f0afa343204fc61703f1026614880990c76196404ec7c50035026614780150c7600a404c8cb30b0232da04cc6e10da60a3c00a863b0db224f423481f90dc2006c369828f002a02642c2809f0c761b6449e8029044e027401680710ace059a04cc09f0dc21b64369828f002a24f400d863b19f22dc44c882ef069601c40fc81df0c2e33dc04c884c813f0a3c00a863b19fa160403c409d96ea1c9465c8183004a1bea014c8f3003706fc3158029013e027400d8104813b343c2bf8a971a09006e00d8d190afa343a00dcbc5003631f4695809d16f2027e09380190051027622b81be80372f1400d8c27013a0e1469786b1013e046c69587c7104e496492380d902421dec682409d813a027e3c58d050afe343a04ec4af06ae006e0ff86f50d9e0e043f183a30eae054c07981930366047c0d68135003609441068126813713dc0d0407180e22eb204cc5cb0d7a02643558ba68133172c431830b0d9e1a8c35e832b0506200408e86e104da25b204bc097196a02a43148cd0812f026466880b9012d02663158ade812f333404b861d19a1025e04b8ccf095a00ba04bc60b199900160da82d1018a10ec002874c812b00142534093800a1502046c66f1e6502265b48bd3170d021e58a880d16d101e60448d99010e344403c80b91b1902263158b20810f18b459040798c422c8203ac391166101b630b8b1e80d72c243108d5c80c70e041d281910316069c0d480ab0ffa226a013c921004e29dc2bf857d14e229fc1198276804f009c5358a770afe2a5c53840278b0229da002c021000a1dd4223802700e90016013806311ae00143cc898680c7009c4e480270afe002c4db4027800a1f14013405385de01ba023c1230d19009e013802500d6011c0298027012a025c031806d069a01e43d0838d0f361ebc1db8a23010e0b9c46281e11075021e443924f106d01e604a809701422372036c095013243943179199071a01e2031c0470d72014c0138099012e05e44598063070a01b48b6828d01360cfa036c093012e0d3409e88e310da078417382270a5a2ea2031c095013201b487490e5075a07241a68063219101b63178099012641c48cc8199069a4414031c1e10279011e02980270132024c1d58063008e22cc4af8909072241c41778c7b2301011e0138063012a024c04b806d11ba24c41c3804706c501b60138063012a025c3d0879f02761e64462857d1181018e4b9857d12dd014e04a808d0b1202dc029806312722434a018bb10261018e013808d0b1202dc02980630192021a031c095012e02244594053816e02342c48027012a01ac03188b311522e4c02981db024202f2035c027117224e404a80970199018e05b8095012e018c0ea87a10f3602c44434063816e009c031828d00d61ebc06482ef076e2f641c2884300da026e10d829280d7024c04b84b10549018e01380ad004e025404b80631172033449c4063811a018c0138095012e027c04d88b300d60eac484839121bd01ae04a809721ba0d3409e886d03c20b9c863806b21b5026e04a8097071a2ed486f408d804e026c0138079012e023405d809d0126419c0cc90f7019624e40f0884301a20eac484839122e503461a69170819b239c202822710e5032e04b80bb011a02740499067033a421c0cc80cb0ef625a406683ab121a0e548b940cd82f6239c09188468197009c05d809d0126025c0469067033a066487b80bd01930e3406540bd812a025c46288b9116623740f086ed10761ac40bd88ac8177009c04a8097017602f406488b911661e843cf847f0132025c31b88d08193009c05d80bd0132024c04b80c912720a943ba91d3088e2c744a940c9804e026c01380bb017a025404b83650f361ebc3cf847f0191032e04a809706ca1e7c09d80930549032604c80970b4e0ee431b8980817b02540498097131a23744af804706c902ee05b86e5004e1b9c04d858d017622e41c688b2817702ec439838d10d902ee4a18095012e1cac4de88e6816f009c056c8dd12be025404b80a1920226f445140798126025c4c688dd12be01e4480408d811a027601386750139027e013809a813b025404b87a721c60a1487080270b4a026e04a8093012e25cc4ef81d5118a011c3d04027804e00ba046c53d0249022e0cf8618811322b435886ec810f24e4484895f0fd621b203cc255008f1e7c09d82a4800b) (ReplayFast.packedGroup 6 0x19e401c403d95fe161c5844039804200f4020804d043a00e46c5860b016a187c0be800e807b000401e86cf009a08745228039009207ac1588640809300e40278114808301343c5821c807b013401e8bdf19320c1c026821d1a82161452280391b16272c5c7822f0082003c03c83170f0e49648e98793272a1ebc0288c47163e182c56680b519b21bd40ff82cf08fa15c402485150e65014635883950262500c375810f064900e601c804f809a00f6005821c80732e3c01e8039193100f65c7804d139601e46ca8647009e00f402a8cd905de063402880b480ab0e8c02b403d809e01e46ca8c470d621f1c4139259007a2e3a027c025009a0e140278057043a01542574057804a12bc37a80f304ca0df418587e30eae15740fe811f032606cc3a7404f870a013450d821d06fa0c2c13080a5009e1af43d9833e80a3113c10e404f80da02d2026c98b1b16013c20d804c809f00046ca898b1b162fdc00c8b8f0c76272c02786930d3617342e785cb06ba148409580b501463264289827d0ff6123401782a503d63362027c98b150e362a01ccd9500722f7a026c00f008318b458f403d98062f7a01dc3910f0e49648e987af0f460aba01cc457163d00de116840680631e1c92c91d30f5e1d1c375401586ba17342e784290255001630a86290169000635186a117c2000413c809c8003001436e86df006e0054351823b009e1cd434380010062037c3408551000a00dc36e86df002a1a8c11d804f0e6a083c0618173000200c406f80f510c21be416b809d0d021a2413483470075005600a8039006e001400086a30dbe1a8435286dd009a014478e8ed5008209c45898ab700ca048c1618027042a01a40ba8349007a2ba2028c40b0029013600a809d000a11e420580011e3a19bc7be40419dda1a1434086a11eca18140554015800a1b7c352804102de1b7400086df009a0b2c01c86a30d420052026c04107ba0012020c09d007200dc00280010d461a04350868702da05cc7178e3704e22cbc2ec88b11c8100e601b8005007205d43508050807b00047a48f1d076a3aba01dc005010a00dc0b680010dbe1b5c35087f71686096201cc0af007213e401b80050dbe00ec0b98085034e245c0e880dc8077001436f86a5009900e603886d70b7900de03880011e12023404e80030132056a004c1dd01290016656803d0d461a845f08001001237540028f1908e2003c2f586691e4617f4788848108e2000401c8ebb01da135424f40098bd60014004866b0cde3e042fe8f6108c6003c24080370073017415a403784ea000452486a30dbe1a8436e8ed100761ce47b7829d1c3e0b2c14f84e500c90026002866f1bd9001604e8005195e120a002c005001200dc7b94009853a12dc0044037813a00146f880011e3a027c76a803b08ea02a47b24005813a11d400080a100ae001403e80e9016e3a62002c09f006e027423a86a30d4a01040398057014211440018005007602f4054871b087609fc07d86a50b7e067c0a68ea502d206dc7a081e31ed1001607580fb00c211d422880030d4a3b2426d80a9007238bc2df819f029a3a443ae80050e363b0c21d81e3036e3b5a01bc0570142027c04e8475015a01f40588ec91c0600dc05440b188a200ec05e871726fa02a40608e1681531a8c35080a905fd01f604f80010d461a847888ebb04e600ec05487388083015c050809f013a11d422880010952142c26080ad00823c4475d827307510106056827500823b24701803700f9010601d80bd0e2e4df40208e1705fe17ac2f686611c49015e050809d08a2027c0008057095212dc2608ecd1e2a02c470d40578142027c04e847508a2000c00086a30d4a02ec07d829d00ae3d747668f15086200ec05e83e70e2a1c6c97b843b07163de4276851d01ba168415c81af04863aa205dc0a1013e027422880ad000200247668f151c3609c42fd88590181002635186df0d4a0fc400440a18d461b7c35280bb1bd20fc414e84b7001302840bb8311001206b205dc0bf0002375404f8dcd04e2027423a80bb00061b5c06280fb0b5e147406e82970b420ae46e485bd0212075c6ee40c5813a11d46f2809f1b9a00046ea84510d461a846dd80c10e464d64054885a817f027423a8de507da02ec04f8dcd0002375422884a9098236ec020872326b2138c42d940f1bed02f61378c5681771a0434384eb0a9902de00080eb015a067c2058e36816309bc2738040815b000407580e11c15027e04f86a30d422f842b7809c815717c405a40a98bd62f82050c6a30d4a0fc425b8430813f017400086a30dbe1a9436e823b08861cd421884c1006101361ee804c80a301441ab4001800200f465640018d42027c0008331195a1a8c3438249024d0006656809f00021a8c34286df0dae1a8435286dd0d0e000c02880a105ee1f54093852b08922fec64180270246098c32585c906f20e24206816f0f99028635186a10476059204fc00105ea027c9d3949706ea027c65686a30d42049c3948c00813f000465686df0d421a9417b809d013e02841ab816f05010286343824902da0af204fc09d00020bdc17a86a5013e036c127802e813f0274010800105ee0bd465686df0dae1a84343849d02860d5c0138dd903de0f7c74e870902aa397a01ec6a30d0a1a8449381268003000401e86dd0dbe10843d686d70d4a))) (q (ReplayFast.packedGroup 6 0x61c9148010801f00dc1ab800e8097108c20e80091082146c08380fb05fa0502011c0090082105c001804b06b60d4c0a780230762095c08683c08097010420e842303ce4a0420b80370006003c0a7807b013245f4056901c8083000401b8009000600ac207847500820004025802a80830eec1058083022900de01e81270012000c0524009801200dc020841d00122f82020c0f1007b107424c4009806e002401586210c1600c633f8b030b0a2c92004c009006e00c433f841d0c8600f430b80410cfe23cc2668ae30e1a2c8c5988237173219340f090fb0096183201ecd4d0b0a366a018c0370061002601b8009006302ac28b84230335002601b91e908f6107401e86210c162cdc305862111e60c7c33f8537075e000c018864f0cd61944572839115ce0abc414882d09ae128c0328075077a002441a80930efd002603080e902c2020438a800903ed01d68c1817f2365019681d817f203d00c630588f3063e14dc1d78643006207dc2c28bca80631ac4305830500ca0e4425987d70062133c8da91b1207a089411882e5248e057c03f406591e633142c28cde807b23cc18f867f0a6e0ebc05a8643063e1c3412f803d1b5e2cac1c88228807b185c03a809a806f00dc20e8065007a02bc05940b599ca185c57140b397d2185c55840af8c42182c559403d97c22d4c353803d0642048447986f1015e02cc3c392468167185c47991d3166210cc57140af99ca14646d7403d8642048447986210c1600f2032c037083a2f845a986b900822b1c3108c528083185c3058ac4806f00144798b5306421a9c35c8121008200dc0558ac6808300dc055803d95662b9459b9247072200c2007c0c70222000c1ce8027007a40c400791a109d20fbc32492210ef6149405983410a96044c2de80410db244ac59d800b00c900f6063811100060e7401380ad015e40ac27483ef0c9248843bd87a50a4a02cc1a0854b0972128401e800d205a2b742bc40b38a4a1e943bd85b30b6e080c01e84b881031144040400f88c6003a058c46d001d02be22f800e815b11cc00740ab8c5a003a041c8f30105018e0f78062814b167416040118d2e004203cc0a500f202a62bf800c814b00342c080870cfe003c54b810a810b2d841138ad480e701cc024808480e701cc33f8a97085d01ce006857f00e500860108302808b0084022400180420002013c021004d028e01080b480cb008403240a18042189a04fc0210a550276010821e81330084291409580420cea03bc02100ed024601089ae811f008469b408d804230ca044c02116fd021e0108bce810b00846aa407d8042331a03cc02117ad01ce0108d7880e3008461e406d80422e12035c02116dd01a60108baa80bb008446c40578042356202ac0211af9014e0108c8e80a300845aa404f80422a7a026c021162500a601080e70c0e000200dc0290035011e0038114808b15fc2954001801a0114673899b0dea07fc2bf8d710e2617040008046808b003402283b30229011600580448093160400640478b02353a022c57f1ae1000600083f28023000400840418002165a01fc001145500f600087528077000434f403980021afc407869e803f00040f54005800a003a006c03911e6003400f800f0c5a2b82015c61f001d007e01c88f3001a013466a862115c10036006801f17b600e402a800d0c5a2ab200fc00d0c422ab2006c03d0072003403c802b003e00fc305803a807f046400f403d8072007c378811880770e44182814d0b420b1401d85890f0a0fac0488a55038a0c8c07781e525ca081a015c039003e133400686211585003600f878b005601e401e802f00720c7c00f83b3058a00342c4808714a900f6017802b00f2007c01c82c50b1206ac58c402b809200aa006c01901ae0e6422c800c805700e401786f107b62b0c30b8c42803f00ac2d0802f003e013c015803f00f1007e00f8049007a00ac02284090b0a30aa00fc04f0056078400f8247008208bc5d4845b0f61010600f829700561684027807903c208bc387802515a100f601e86210c162c6a01ec04f0056168403c803d007e00ba01ec0490056168401c8045188600bc1e280378c2a003a015c0390056012401b803d008a30fc1e286f1001e0f6c020403d806e007c03c8039007a011c378803b0e39011e0298d80807b01e400f803d05de0d2c6c14037805e00ac01b40418c2a310a01bc0390de201241d984a480571fbc00f822f0bae0a5c1d980410476021c17d83512241007e01b802b003d01160248c40803f00dc1d98089170e01e42c18b810ef6048400f802516b900de0238037171200f43058b8a807b12b401c4037808e013c028804900ae0004007838300721bc4005806b0ac2023c02280370079015e0288049007212b402b800b0c16069202bc0b30c7e100c28882be80a300e41d9858a808f0ecc01c8167009e175c024807900562d345c38047007f00fc346404f80f2013c5138a7500a208bc261813d01ce299c2c382db14d9014653a804f144e01242f48a3e809f0a5c0278a6700320a1c539404f944e12a40058a670b0e29b2023cb4d1702289c0238b8680930104024804f0056014202ac0b9001d01465c3858516f62a5c017404f809200ac5c440498082012403c82971632089c332802519250126024800f009b02e401c40498c5a00bc54b85048083) (q (ReplayFast.packedGroup 5 0x11f41ac83ab012a02c48cd4005903a001c3c580270026005c0018019000a0d6428b881d013a0072002c00700260064002800b0006214416a809d0a2e1e2c00b801a803b42cc8d2815902ae40bc90f91008037009c0ca835700b100663c5800700061c1c0038013002e1e2c002802700060eac1ac80950f6a1042002c00b004a00142bb8758800b001c009844f0009005e0038003002e2a5c005878b002a178c01e8024802f006400b86e10c05006600180170dc205ac0898066802f1c4c2118003002e1e2c2f140178006058c06781cd001625d2009c0030582010c003c78b11e6005c001c003003223cc35f80070a4a1f1426692610db21b4436d877d17ea1c4c63980130a66081200cc0190266000c00c842905d100663bd812d00062a5c003800300321e2c019871310aa105c00e801b0921007636986d10daa49dc045803f00be0e4c0f4401b80ee024200cc0a70007001c00c88f3003a000c47a88cb12ee27b43ac888d11de27644a54003803a1dec00c8713099a016c4798121000e149400187c50a721edc1fa85d5004a0bec24a865f003608648949147003e099c558401f892a06e42fc811703c2118404240038d7e000c28492610da200ec01c83ef0761007600e80030c4200ac30580a50061007633c8019808e00043bd812d003200cc3bd812d00020064050857d001900661c080070e2621540ff847d0b5e49d40d44015802a02a40104015800200741108019006a0e5c34d8014803b1b3c00e801f004500760008019006a003401b801d0b0201f40438057005a023418580151235007654b80018032009400e8029000100f606781f1032225f200ec6cf003e0072000c00d0b02021c01b80010b0201cc117857f05b6023a014c6d9003200a201bc01900920224027803d022a00dc29a80aa806f00641be803d00d201ac04c804f0146141c0378385006e014201ec02308fa006402e80230dea018c0ad80ab009d00860268055003201b41be86cf05d6008405186af0c9a00bc00f80970ec201bc1c28071006f0c2c13088190311008602680ab001a008429a809e806b1b3c3ac801f0049008e00c8024803b045400cc00b002300340088044801f16040074011801a00642c0857f0016023a007c57f011d0026004800f0d6a2d4c01e801d000e00240088525003a000c00786b516a6008c25083b124ae4a0411d82fb03b21efc01d401d801e14943aa801c8047103c20985168023016c3bd400f801e107c2148126801f0104211841d0fbe00dc00192810046012c007820109d6146c008817f01f6063c01a4011808210742118023006e4a04025800f040213ac28d80090b96) (ReplayFast.packedGroup 2 0x600bc3e2800300f200440008073000a02a40264005800e115c00240078152014a002c0a900d9000600080150006003431d800e8007001c0018013024d000e3bd8a970e26001c3c580050026000c2ef8015001600243da8357205e02b48d2400b800e004c00184fd013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43109 : (runProg 6 (evenMask 217) (s43109,get4 s43109 0) p43109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h84 h87 h90 h107 h108 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s43109 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z6810,(R u1 Z5 1)⟩,⟨Z803,(R (R Z4719 u117 117) u127 127),Z803,Z803⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z6044,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z166,(R Z4152 u84 84),Z7082,Z166⟩,⟨Z1041,(R Z4890 u117 117),Z1041,Z1041⟩,⟨(R Z1867 u116 116),(R Z5534 u109 109),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2949 121),Z6260,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4311 u90 90) u127 127),(R Z7448 u28 28),(R u71 Z367 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5141 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2036 56),Z5665,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3321,Z6476,Z3321,Z3321⟩⟩,⟨⟨Z599,(R Z4455 u117 117),Z7699,Z599⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5269 u109 109),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5818 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3546,Z6686,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,Z6832,(R u65 Z25 65)⟩,⟨Z864,(R Z4768 u90 90),Z864,Z864⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6084,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4184 u84 84),Z7203,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5072 u84 84) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1919 u109 109),(R Z5568 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6316,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R Z4353 u117 117),(R Z7512 u28 28),Z440⟩,⟨Z1358,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1358,Z1358⟩,⟨(R Z2082 u120 120),Z5696,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3373,Z6524,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z690 78),(R Z4522 u109 109),(R (R Z7750 u28 28) u108 108),(R u78 Z690 78)⟩,⟨Z1579,(R Z5303 u117 117),Z1579,Z1579⟩,⟨Z2454,(R Z5842 u127 127),Z2454,Z2454⟩,⟨Z3596,(R Z6727 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3994,Z6857,(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R Z4809 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1793 107),(R Z5482 u109 109),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6138,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4223 u109 109),Z7275,(R u7 Z311 7)⟩,⟨Z1123,(R Z5092 u84 84),Z1123,Z1123⟩,⟨Z1963,(R Z5600 u109 109),Z1963,Z1963⟩,⟨Z3071,(R Z6364 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z522,(R Z4390 u109 109),(R Z7578 u28 28),Z522⟩,⟨Z1390,(R Z5195 u90 90),Z1390,Z1390⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5730 u109 109),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3425,Z6574,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R Z4630 u109 109),Z7822,(R u7 Z723 7)⟩,⟨Z1633,(R Z5358 u90 90),Z1633,Z1633⟩,⟨(R (R Z2506 u108 108) u110 110),Z5960,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3647,Z6759,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4121 u84 84),(R Z6961 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u87 87),(R Z4845 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1827,(R Z5508 u127 127),Z1827,Z1827⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6196 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4254 u90 90),Z7338,(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5119 u84 84) u109 109),Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R Z5634 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3208 126),(R Z6412 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z564,(R Z4420 u127 127),Z7622,Z564⟩,⟨(R (R Z1469 u30 30) u61 61),Z5229,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2257,(R (R Z5764 u109 109) u117 117),Z2257,Z2257⟩,⟨Z3498,Z6634,Z3498,Z3498⟩⟩,⟨⟨Z777,(R Z4672 u127 127),Z777,Z777⟩,⟨Z1656,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1656,Z1656⟩,⟨(R Z2607 u116 116),Z5998,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3754,(R Z6789 u108 108),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R Z6814 u108 108),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R Z4732 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5430 u127 127),Z1729,Z1729⟩,⟨Z2665,Z6056,Z2665,Z2665⟩⟩,⟨⟨Z189,(R Z4164 u84 84),(R Z7130 u28 28),Z189⟩,⟨Z1049,(R (R Z4900 u117 117) u127 127),Z1049,Z1049⟩,⟨Z1871,(R Z5543 u109 109),Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z6276,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,Z4315,(R Z7470 u108 108),Z387⟩,⟨(R u57 Z1248 57),(R (R Z5149 u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R Z5680 u109 109),Z2052,Z2052⟩,⟨Z3326,(R Z6494 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z620 u14 14),Z4464,(R Z7708 u108 108),(R Z620 u14 14)⟩,⟨Z1555,(R Z5286 u109 109),Z1555,Z1555⟩,⟨Z2401,(R (R Z5824 u109 109) u117 117),Z2401,Z2401⟩,⟨Z3564,Z6708,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z6840 u28 28),(R u65 Z29 65)⟩,⟨Z877,Z4778,Z877,Z877⟩,⟨Z1758,(R Z5453 u127 127),Z1758,Z1758⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6104,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨Z270,(R Z4191 u90 90),Z7220,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5077 u84 84) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u57 Z3019 57),Z6326,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4362,Z7521,(R u78 Z467 78)⟩,⟨Z1370,(R Z5176 u84 84),Z1370,Z1370⟩,⟨(R u121 Z2119 121),(R Z5701 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,(R Z6536 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4536,(R (R Z7765 u28 28) u108 108),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1600 u87 87),(R (R Z5309 u117 117) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2459,(R Z5852 u127 127),Z2459,Z2459⟩,⟨Z3611,(R Z6738 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,Z6864,(R u1 Z45 1)⟩,⟨Z922,Z4819,Z922,Z922⟩,⟨(R u107 Z1799 107),(R (R Z5487 u109 109) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2828 56),Z6152,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4230,Z7301,(R u7 Z317 7)⟩,⟨Z1127,(R (R Z5098 u84 84) u117 117),Z1127,Z1127⟩,⟨(R Z1972 u110 110),(R Z5609 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3120 u108 108),Z6374,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u107 Z538 107),Z4396,(R Z7588 u28 28),(R u107 Z538 107)⟩,⟨Z1426,(R (R Z5207 u90 90) u127 127),Z1426,Z1426⟩,⟨(R u107 Z2232 107),Z5736,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3441,(R Z6586 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z739 71),(R Z4643 u109 109),(R Z7843 u108 108),(R u71 Z739 71)⟩,⟨Z1640,(R Z5366 u90 90),Z1640,Z1640⟩,⟨Z2530,Z5970,Z2530,Z2530⟩,⟨Z3663,Z6766,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4128 u84 84) u90 90),Z6985,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4854,Z976,Z976⟩,⟨Z1833,Z5514,Z1833,Z1833⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6208,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4264 u90 90),Z7364,(R u7 Z339 7)⟩,⟨Z1194,(R Z5125 u84 84),Z1194,Z1194⟩,⟨(R u71 Z2010 71),(R Z5648 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6428,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z577,Z4431,Z7638,Z577⟩,⟨Z1476,(R Z5239 u109 109),Z1476,Z1476⟩,⟨Z2261,Z5769,Z2261,Z2261⟩,⟨Z3505,Z6642,Z3505,Z3505⟩⟩,⟨⟨(R Z782 u14 14),Z4687,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5403 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),Z6006,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3763,(R Z6796 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z6820,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4758 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z5436,Z1741,Z1741⟩,⟨(R u52 Z2670 52),(R Z6064 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z194,(R Z4171 u84 84),(R Z7154 u108 108),Z194⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5061 u84 84),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1885,(R Z5559 u109 109),Z1885,Z1885⟩,⟨(R u121 Z2957 121),Z6294,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4322,Z7492,(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),(R (R Z5153 u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,(R (R Z5686 u109 109) u127 127),Z2067,Z2067⟩,⟨Z3335,Z6506,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z628 78),Z4472,(R Z7723 u108 108),(R u78 Z628 78)⟩,⟨Z1560,(R (R Z5291 u109 109) u127 127),Z1560,Z1560⟩,⟨Z2417,(R Z5830 u109 109),Z2417,Z2417⟩,⟨Z3570,Z6718,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3907,(R (R Z6844 u28 28) u108 108),(R u65 Z33 65)⟩,⟨Z884,(R (R Z4791 u90 90) u109 109),Z884,Z884⟩,⟨Z1763,(R Z5460 u117 117),Z1763,Z1763⟩,⟨Z2735,Z6116,Z2735,Z2735⟩⟩,⟨⟨(R u78 Z291 78),Z4198,(R Z7250 u28 28),(R u78 Z291 78)⟩,⟨Z1106,(R (R Z5082 u84 84) u90 90),Z1106,Z1106⟩,⟨Z1931,(R Z5586 u127 127),Z1931,Z1931⟩,⟨(R u57 Z3031 57),(R Z6336 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z481,(R Z4367 u127 127),(R Z7563 u108 108),Z481⟩,⟨Z1375,(R (R Z5182 u84 84) u127 127),Z1375,Z1375⟩,⟨(R u46 Z2137 46),(R Z5709 u109 109),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3386,(R Z6548 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z4560 u109 109),Z7781,(R u7 Z707 7)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5323 u90 90) u117 117),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2488,(R Z5858 u117 117),Z2488,Z2488⟩,⟨Z3616,Z6750,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u109 109),(R Z6870 u108 108),(R u65 Z65 65)⟩,⟨Z941,Z4826,Z941,Z941⟩,⟨Z1818,(R Z5493 u127 127),Z1818,Z1818⟩,⟨(R u56 Z2834 56),Z6172,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4239 u117 117),(R Z7322 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z5107 u84 84) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z5615,Z1977,Z1977⟩,⟨(R u126 Z3195 126),Z6382,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z548,(R Z4406 u117 117),Z7598,Z548⟩,⟨(R (R Z1441 u84 84) u90 90),Z5217,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5745,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3447,Z6604,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),Z4650,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R (R Z5374 u90 90) u109 109),Z1646,Z1646⟩,⟨(R u121 Z2547 121),Z5980,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,Z6772,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4138 u84 84),Z7003,Z141⟩,⟨(R u52 Z983 52),Z4866,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 Z1837 52),Z5521,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6224,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4284 u90 90) u109 109),Z7404,(R u7 Z343 7)⟩,⟨Z1199,(R (R Z5130 u84 84) u109 109),Z1199,Z1199⟩,⟨(R u71 Z2018 71),(R Z5655 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),Z6440,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z584,(R Z4440 u109 109),(R Z7649 u28 28),Z584⟩,⟨Z1496,Z5247,Z1496,Z1496⟩,⟨(R u46 Z2297 46),Z5777,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3522,Z6656,Z3522,Z3522⟩⟩,⟨⟨(R u78 Z788 78),Z4702,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1692 65),(R Z5410 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2623 52),(R Z6014 u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3780,Z6801,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z6826,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4763 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1749,Z5443,Z1749,Z1749⟩,⟨(R u52 Z2674 52),Z6076,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4175 u84 84) u117 117),Z7185,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5067 u84 84),Z1077,Z1077⟩,⟨Z1895,(R Z5564 u109 109),Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z6306,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4340 u109 109),Z7501,(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5166 u84 84) u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2078,Z5691,Z2078,Z2078⟩,⟨Z3353,Z6514,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z680 78),Z4494,(R Z7735 u28 28),(R u78 Z680 78)⟩,⟨Z1569,Z5298,Z1569,Z1569⟩,⟨(R Z2427 u43 43),(R (R Z5837 u109 109) u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3589,Z6722,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3982,(R Z6852 u108 108),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4795 u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1788,Z5466,Z1788,Z1788⟩,⟨(R (R Z2744 u54 54) u61 61),Z6128,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4203,Z7262,(R u7 Z305 7)⟩,⟨Z1115,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1115,Z1115⟩,⟨Z1953,Z5591,Z1953,Z1953⟩,⟨(R u121 Z3048 121),Z6356,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,Z4371,Z7571,Z514⟩,⟨Z1381,(R (R Z5188 u84 84) u117 117),Z1381,Z1381⟩,⟨Z2171,(R Z5725 u109 109),Z2171,Z2171⟩,⟨Z3413,(R (R Z6556 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),Z4584,Z7798,(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5348 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5871 u117 117) u127 127),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3635,(R Z6754 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4033 u117 117),Z6920,(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4838,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1823,Z5501,Z1823,Z1823⟩,⟨Z2842,Z6184,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),Z4248,Z7329,(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5111 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R Z5630 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),Z6392,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z555,Z4415,Z7613,Z555⟩,⟨(R Z1445 u84 84),Z5223,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2253,(R Z5752 u127 127),Z2253,Z2253⟩,⟨Z3471,Z6620,Z3471,Z3471⟩⟩,⟨⟨Z754,Z4666,Z754,Z754⟩,⟨Z1652,(R (R Z5390 u90 90) u109 109),Z1652,Z1652⟩,⟨(R u52 Z2576 52),(R Z5990 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3725,Z6782,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z162,(R Z4144 u84 84),(R Z7043 u28 28),Z162⟩,⟨Z1025,(R (R Z4882 u109 109) u127 127),Z1025,Z1025⟩,⟨Z1851,Z5527,Z1851,Z1851⟩,⟨(R u57 Z2945 57),Z6244,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4300 u90 90) u117 117),Z7437,(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5134 u84 84) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u71 Z2023 71),(R Z5659 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,Z6460,Z3317,Z3317⟩⟩,⟨⟨(R Z594 u108 108),Z4450,Z7672,(R Z594 u108 108)⟩,⟨(R u126 Z1530 126),Z5256,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,(R Z5784 u117 117),Z2310,Z2310⟩,⟨Z3530,Z6670,Z3530,Z3530⟩⟩,⟨⟨(R u78 Z797 78),(R Z4714 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1700 65),Z5419,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6028,Z2655,Z2655⟩,⟨Z3806,Z6806,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,Z6811,(R u1 Z6 1)⟩,⟨Z809,(R (R Z4720 u117 117) u127 127),Z809,Z809⟩,⟨Z1713,Z5426,Z1713,Z1713⟩,⟨(R Z2662 u116 116),Z6046,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z182,(R (R Z4160 u84 84) u109 109),Z7084,Z182⟩,⟨Z1044,Z4892,Z1044,Z1044⟩,⟨(R (R Z1868 u108 108) u116 116),Z5537,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2950 121),Z6264,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4312 u90 90) u127 127),(R (R Z7449 u28 28) u108 108),(R u71 Z368 71)⟩,⟨Z1235,(R Z5143 u84 84),Z1235,Z1235⟩,⟨(R u56 Z2042 56),Z5666,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3322,(R Z6480 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z612,(R Z4456 u117 117),(R Z7701 u108 108),Z612⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5270,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5819 u109 109) u117 117),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3548,Z6688,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,Z6834,(R u65 Z26 65)⟩,⟨Z866,Z4770,Z866,Z866⟩,⟨Z1755,Z5449,Z1755,Z1755⟩,⟨(R u52 Z2680 52),Z6092,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z247,(R (R Z4187 u84 84) u127 127),Z7204,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5073 u84 84) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5570,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6320,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z456,(R Z4354 u117 117),Z7513,Z456⟩,⟨(R Z1363 u28 28),(R Z5172 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,(R Z5697 u127 127),Z2083,Z2083⟩,⟨Z3375,Z6530,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z692 78),(R Z4524 u109 109),(R Z7751 u28 28),(R u78 Z692 78)⟩,⟨Z1580,Z5305,Z1580,Z1580⟩,⟨(R u46 Z2455 46),Z5845,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3608,Z6734,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3995,(R Z6859 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4814,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1794,(R Z5483 u109 109),Z1794,Z1794⟩,⟨Z2825,Z6142,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R Z4224 u109 109),(R Z7283 u108 108),(R u7 Z314 7)⟩,⟨Z1124,(R (R Z5094 u84 84) u109 109),Z1124,Z1124⟩,⟨Z1966,Z5601,Z1966,Z1966⟩,⟨(R u52 Z3079 52),Z6366,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4391 u109 109),Z7579,(R u107 Z526 107)⟩,⟨Z1391,(R Z5201 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2226 107),(R (R Z5731 u109 109) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3427,Z6576,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R Z4632 u109 109),(R Z7823 u108 108),(R u7 Z725 7)⟩,⟨Z1635,(R (R Z5359 u90 90) u117 117),Z1635,Z1635⟩,⟨Z2507,Z5962,Z2507,Z2507⟩,⟨Z3649,(R Z6760 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4122 u84 84),Z6964,(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,Z4847,Z971,Z971⟩,⟨(R u52 Z1828 52),Z5509,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6200,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4259 u90 90),Z7340,(R u7 Z336 7)⟩,⟨Z1183,(R Z5121 u84 84),Z1183,Z1183⟩,⟨(R u7 Z1996 7),(R Z5637 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6416,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z573,Z4424,Z7634,Z573⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5231 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2258,(R Z5766 u109 109),Z2258,Z2258⟩,⟨Z3500,Z6636,Z3500,Z3500⟩⟩,⟨⟨(R Z779 u14 14),Z4676,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1657,(R Z5397 u90 90),Z1657,Z1657⟩,⟨(R Z2608 u116 116),Z6000,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3755,Z6793,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z6815,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z4751 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,Z5431,Z1734,Z1734⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6058,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4166 u84 84),(R (R Z7133 u28 28) u108 108),(R Z190 u84 84)⟩,⟨Z1054,(R Z5058 u84 84),Z1054,Z1054⟩,⟨Z1873,Z5544,Z1873,Z1873⟩,⟨(R u121 Z2954 121),(R Z6280 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,Z7489,(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5150 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,(R Z5681 u109 109),Z2057,Z2057⟩,⟨Z3328,(R Z6496 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z621 u14 14),(R Z4466 u127 127),Z7713,(R Z621 u14 14)⟩,⟨Z1556,(R Z5287 u109 109),Z1556,Z1556⟩,⟨Z2403,(R Z5826 u109 109),Z2403,Z2403⟩,⟨Z3566,Z6714,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R Z6841 u28 28),(R u65 Z30 65)⟩,⟨Z878,(R Z4780 u117 117),Z878,Z878⟩,⟨Z1760,(R Z5456 u109 109),Z1760,Z1760⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6108,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4192 u90 90),(R Z7223 u108 108),(R Z271 u14 14)⟩,⟨Z1103,(R (R Z5078 u84 84) u90 90),Z1103,Z1103⟩,⟨Z1925,(R Z5580 u127 127),Z1925,Z1925⟩,⟨(R u57 Z3020 57),Z6328,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z470,Z4363,(R (R Z7527 u28 28) u108 108),Z470⟩,⟨Z1372,(R Z5178 u84 84),Z1372,Z1372⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5703 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3382,(R Z6538 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4546,Z7777,(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5312 u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2461,(R Z5853 u117 117),Z2461,Z2461⟩,⟨Z3613,Z6741,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R Z6865 u108 108),(R u65 Z62 65)⟩,⟨Z926,Z4820,Z926,Z926⟩,⟨(R u107 Z1805 107),Z5488,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2829 56),(R Z6156 u108 108),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4232,Z7308,(R u71 Z318 71)⟩,⟨Z1128,(R (R Z5101 u84 84) u127 127),Z1128,Z1128⟩,⟨(R Z1974 u110 110),Z5610,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6376,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z540,Z4400,(R Z7590 u28 28),Z540⟩,⟨Z1427,Z5210,Z1427,Z1427⟩,⟨(R u107 Z2233 107),(R Z5737 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3443,(R Z6588 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),(R Z4644 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1642,(R Z5368 u90 90),Z1642,Z1642⟩,⟨(R u121 Z2535 121),Z5972,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,Z6767,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4132 u84 84),(R Z6992 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z977 52),Z4857,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u52 Z1834 52),(R Z5517 u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6212,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4266 u90 90),Z7367,(R u7 Z340 7)⟩,⟨(R u56 Z1195 56),(R (R Z5126 u84 84) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2012 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6432,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z578,Z4432,(R Z7643 u28 28),Z578⟩,⟨Z1485,Z5241,Z1485,Z1485⟩,⟨Z2262,(R Z5770 u117 117),Z2262,Z2262⟩,⟨Z3517,Z6644,Z3517,Z3517⟩⟩,⟨⟨Z783,Z4688,Z783,Z783⟩,⟨(R u1 Z1666 1),(R Z5406 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6008,Z2613,Z2613⟩,⟨Z3769,Z6797,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z6822,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z4760 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z5439 u117 117),Z1743,Z1743⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6068,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),Z7155,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5063 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1888,(R Z5560 u109 109),Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z6296,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4324,Z7496,(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5155 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z5687,Z2071,Z2071⟩,⟨Z3341,Z6508,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z631 78),Z4474,(R Z7727 u108 108),(R u78 Z631 78)⟩,⟨Z1564,Z5292,Z1564,Z1564⟩,⟨(R Z2423 u43 43),(R (R Z5831 u109 109) u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3572,Z6719,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3966,(R Z6845 u28 28),(R u65 Z34 65)⟩,⟨Z887,(R Z4792 u90 90),Z887,Z887⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),Z6120,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z293 78),Z4199,(R Z7252 u28 28),(R u78 Z293 78)⟩,⟨Z1108,(R (R Z5083 u84 84) u90 90),Z1108,Z1108⟩,⟨Z1937,Z5587,Z1937,Z1937⟩,⟨(R u57 Z3033 57),Z6340,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4368 u127 127),Z7567,(R u78 Z484 78)⟩,⟨Z1376,(R (R Z5183 u84 84) u117 117),Z1376,Z1376⟩,⟨(R u46 Z2141 46),Z5710,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3388,(R Z6550 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z4564,(R Z7791 u108 108),(R u7 Z710 7)⟩,⟨Z1606,(R Z5333 u90 90),Z1606,Z1606⟩,⟨Z2489,(R (R Z5859 u117 117) u127 127),Z2489,Z2489⟩,⟨Z3617,Z6751,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,(R Z6874 u108 108),(R u65 Z66 65)⟩,⟨Z942,(R Z4830 u109 109),Z942,Z942⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨Z2836,Z6176,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),(R Z4240 u117 117),Z7323,(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5108 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z5625 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3197 126),Z6384,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z550,(R Z4407 u117 117),Z7602,Z550⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5218 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5746 u127 127),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3449,Z6608,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),Z4652,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R Z5375 u90 90),Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z5984,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z6775 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z157,(R Z4139 u84 84),(R Z7018 u108 108),Z157⟩,⟨(R u52 Z986 52),(R Z4877 u109 109),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u52 Z1838 52),(R Z5524 u109 109),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2939 57),Z6232,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4288 u90 90),Z7412,(R u7 Z344 7)⟩,⟨(R u56 Z1200 56),(R Z5131 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2019 71),Z5656,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),Z6448,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z586,Z4443,Z7657,Z586⟩,⟨Z1497,(R Z5250 u109 109),Z1497,Z1497⟩,⟨(R u46 Z2299 46),(R Z5779 u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3524,(R Z6658 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z790,Z4704,Z790,Z790⟩,⟨(R u65 Z1694 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z6016 u108 108),Z2632,Z2632⟩,⟨Z3801,(R Z6802 u108 108),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z6828,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4764 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,Z5444,Z1750,Z1750⟩,⟨(R u52 Z2675 52),Z6078,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4176 u84 84) u117 117),(R Z7192 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5068 u84 84),Z1079,Z1079⟩,⟨Z1897,(R (R Z5565 u109 109) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6308,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,Z7503,(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5167 u84 84) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2079 u120 120),(R Z5692 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3355,Z6516,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z681 78),Z4506,(R (R Z7737 u28 28) u108 108),(R u78 Z681 78)⟩,⟨Z1574,(R Z5299 u117 117),Z1574,Z1574⟩,⟨(R u107 Z2432 107),Z5838,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3591,Z6723,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,Z6853,(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4797 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1789 u43 43),(R Z5469 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2815 126),(R Z6130 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4204,(R Z7268 u108 108),(R u7 Z306 7)⟩,⟨Z1118,(R Z5088 u84 84),Z1118,Z1118⟩,⟨Z1954,Z5592,Z1954,Z1954⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6358,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4372,Z7572,(R Z515 u43 43)⟩,⟨Z1384,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1384,Z1384⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5726 u109 109),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3415,(R Z6560 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R Z4622 u109 109),(R Z7799 u108 108),(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5352 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5954,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3642,Z6755,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4035 u117 117),Z6939,(R u65 Z70 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4839,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u52 Z1824 52),(R Z5502 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2851,Z6188,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z331 71),(R Z4250 u127 127),Z7332,(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5113 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R (R Z5631 u109 109) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),Z6400,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z557,Z4416,(R Z7614 u108 108),Z557⟩,⟨(R (R Z1446 u84 84) u90 90),Z5224,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2254,(R Z5761 u109 109),Z2254,Z2254⟩,⟨Z3472,Z6628,Z3472,Z3472⟩⟩,⟨⟨Z758,Z4667,Z758,Z758⟩,⟨Z1653,(R (R Z5391 u90 90) u109 109),Z1653,Z1653⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5992 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3733,(R Z6783 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,(R Z4146 u84 84),(R Z7049 u108 108),Z163⟩,⟨Z1027,Z4883,Z1027,Z1027⟩,⟨Z1857,(R Z5528 u117 117),Z1857,Z1857⟩,⟨(R u57 Z2946 57),Z6248,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4306 u90 90),Z7443,(R u71 Z364 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5136 u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2024,Z5661,Z2024,Z2024⟩,⟨Z3318,Z6464,Z3318,Z3318⟩⟩,⟨⟨(R Z595 u108 108),Z4452,(R Z7691 u28 28),(R Z595 u108 108)⟩,⟨(R u126 Z1535 126),(R Z5260 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2321 u61 61),(R (R Z5785 u117 117) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3531,Z6672,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z798 78),(R Z4715 u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1703 65),Z5420,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,Z6032,Z2656,Z2656⟩,⟨Z3809,Z6807,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,Z6812,(R u1 Z7 1)⟩,⟨Z811,(R Z4730 u127 127),Z811,Z811⟩,⟨Z1723,(R Z5427 u117 117),Z1723,Z1723⟩,⟨(R Z2663 u116 116),Z6048,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z185,(R Z4162 u84 84),(R Z7097 u28 28),Z185⟩,⟨Z1046,Z4896,Z1046,Z1046⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5538 u117 117),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2951 121),Z6268,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4313,Z7455,(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2044 56),Z5670,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3324,Z6484,Z3324,Z3324⟩⟩,⟨⟨Z615,Z4462,Z7702,Z615⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5821 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3550,(R Z6692 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R Z6835 u108 108),(R u65 Z27 65)⟩,⟨Z873,Z4772,Z873,Z873⟩,⟨Z1756,(R Z5450 u117 117),Z1756,Z1756⟩,⟨(R u52 Z2681 52),Z6098,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4188 u84 84) u127 127),(R Z7211 u108 108),(R Z268 u14 14)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5075 u84 84) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5571 u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6322,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4355 u117 117),Z7515,(R Z461 u14 14)⟩,⟨(R Z1364 u28 28),(R Z5173 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5698 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3376,Z6532,Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4526,(R (R Z7759 u28 28) u108 108),(R (R u78 Z700 78) u110 110)⟩,⟨Z1582,(R Z5306 u127 127),Z1582,Z1582⟩,⟨(R u46 Z2456 46),(R Z5848 u117 117),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3609,Z6735,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3996,Z6862,(R u1 Z43 1)⟩,⟨Z917,Z4815,Z917,Z917⟩,⟨(R u107 Z1796 107),(R (R Z5484 u109 109) u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2826 56),Z6144,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R Z7287 u108 108),(R u7 Z315 7)⟩,⟨Z1125,(R Z5096 u84 84),Z1125,Z1125⟩,⟨Z1969,Z5603,Z1969,Z1969⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6368,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4392 u109 109),Z7581,(R u107 Z529 107)⟩,⟨Z1392,(R (R Z5204 u90 90) u117 117),Z1392,Z1392⟩,⟨(R u107 Z2228 107),Z5732,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3428,Z6580,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4636 u109 109) u117 117),Z7824,(R u71 Z733 71)⟩,⟨Z1637,(R Z5361 u90 90),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z5964,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z6761,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4123 u84 84),Z6971,(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z4848 u127 127),Z973,Z973⟩,⟨Z1831,Z5510,Z1831,Z1831⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6204,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4260 u90 90),(R Z7356 u28 28),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),(R Z5122 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1997 7),Z5638,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3230,Z6420,Z3230,Z3230⟩⟩,⟨⟨Z574,Z4428,Z7636,Z574⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5234 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2259,(R (R Z5767 u109 109) u127 127),Z2259,Z2259⟩,⟨Z3501,(R Z6638 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z780 u14 14),(R Z4680 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1658,(R (R Z5399 u90 90) u117 117),Z1658,Z1658⟩,⟨(R Z2610 u116 116),Z6002,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3756,Z6794,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z6817,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z4752 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,Z5432,Z1739,Z1739⟩,⟨(R u52 Z2668 52),Z6060,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4168 u84 84),Z7145,(R Z191 u84 84)⟩,⟨(R Z1070 u87 87),(R Z5059 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1876,(R Z5547 u117 117),Z1876,Z1876⟩,⟨(R u121 Z2955 121),Z6284,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4319,Z7490,(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5151 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z5682 u109 109),Z2058,Z2058⟩,⟨Z3331,Z6500,Z3331,Z3331⟩⟩,⟨⟨(R Z623 u14 14),(R Z4467 u127 127),(R Z7714 u108 108),(R Z623 u14 14)⟩,⟨Z1557,(R (R Z5288 u109 109) u117 117),Z1557,Z1557⟩,⟨Z2404,(R (R Z5827 u109 109) u127 127),Z2404,Z2404⟩,⟨Z3568,Z6716,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R Z6842 u28 28),(R u65 Z31 65)⟩,⟨Z879,(R Z4787 u90 90),Z879,Z879⟩,⟨Z1761,Z5457,Z1761,Z1761⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6112,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u78 Z287 78),Z4195,(R Z7244 u108 108),(R u78 Z287 78)⟩,⟨Z1104,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1104,Z1104⟩,⟨(R u46 Z1926 46),(R Z5582 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3022 57),Z6332,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4364,(R Z7548 u108 108),(R u78 Z473 78)⟩,⟨Z1373,(R (R Z5179 u84 84) u117 117),Z1373,Z1373⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5704 u117 117) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3384,(R Z6542 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4547,(R Z7778 u108 108),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5315 u90 90),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2463,Z5855,Z2463,Z2463⟩,⟨Z3614,(R Z6744 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,Z6866,(R u65 Z63 65)⟩,⟨Z938,(R Z4822 u117 117),Z938,Z938⟩,⟨(R u107 Z1808 107),(R Z5490 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2830 56),Z6160,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4236,Z7309,(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z5102 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u110 110),Z5611,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6378,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z546,Z4404,(R Z7591 u28 28),Z546⟩,⟨Z1430,(R Z5214 u109 109),Z1430,Z1430⟩,⟨(R (R u107 Z2236 107) u108 108),Z5738,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3445,Z6592,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4646 u109 109) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,(R (R Z5369 u90 90) u117 117),Z1643,Z1643⟩,⟨(R u121 Z2541 121),Z5974,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,(R Z6769 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4135 u84 84),(R Z6994 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z980 52),(R Z4860 u109 109),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 Z1835 52),Z5519,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u56 Z2888 56),Z6216,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4268 u90 90),Z7398,(R u7 Z341 7)⟩,⟨Z1196,(R Z5127 u84 84),Z1196,Z1196⟩,⟨(R u71 Z2013 71),(R Z5652 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6434 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z580,(R Z4437 u109 109),(R Z7646 u28 28),Z580⟩,⟨Z1487,(R Z5243 u117 117),Z1487,Z1487⟩,⟨(R Z2263 u43 43),Z5772,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3519,Z6652,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z785 78),(R Z4692 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u1 Z1672 1),(R (R Z5407 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2619 52),Z6010,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3776,Z6799,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z6823,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z4761 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z5441,Z1744,Z1744⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6072,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4173 u84 84) u117 117),Z7179,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5065 u84 84) u109 109),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1893,(R Z5561 u109 109),Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z6300,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,Z7498,(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),(R (R Z5156 u84 84) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2074,Z5688,Z2074,Z2074⟩,⟨Z3351,Z6510,Z3351,Z3351⟩⟩,⟨⟨(R Z651 u109 109),Z4486,Z7731,(R Z651 u109 109)⟩,⟨Z1566,(R Z5294 u117 117),Z1566,Z1566⟩,⟨Z2425,(R (R Z5833 u109 109) u117 117),Z2425,Z2425⟩,⟨Z3574,Z6720,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,(R Z3978 u84 84),Z6849,Z35⟩,⟨Z897,(R Z4793 u90 90),Z897,Z897⟩,⟨Z1771,(R Z5463 u127 127),Z1771,Z1771⟩,⟨(R (R Z2741 u54 54) u61 61),Z6124,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4200,(R (R Z7253 u28 28) u108 108),Z296⟩,⟨Z1113,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1113,Z1113⟩,⟨(R u46 Z1939 46),Z5588,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3046 121),Z6348,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4369,(R Z7568 u28 28),(R Z490 u90 90)⟩,⟨Z1377,(R Z5185 u84 84),Z1377,Z1377⟩,⟨Z2151,Z5712,Z2151,Z2151⟩,⟨Z3390,(R Z6552 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),Z4582,(R Z7793 u108 108),(R u7 Z713 7)⟩,⟨Z1614,(R (R Z5336 u90 90) u117 117),Z1614,Z1614⟩,⟨Z2490,(R Z5864 u117 117),Z2490,Z2490⟩,⟨Z3619,Z6752,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,Z6918,(R u65 Z67 65)⟩,⟨Z943,(R Z4834 u117 117),Z943,Z943⟩,⟨Z1820,(R Z5495 u117 117),Z1820,Z1820⟩,⟨Z2837,Z6180,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z326 71),Z4246,Z7325,(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5109 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R Z5626 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3199 126),(R Z6386 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z551,(R Z4408 u117 117),Z7604,Z551⟩,⟨(R Z1443 u90 90),Z5220,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5748 u117 117),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3469,Z6612,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),Z4656,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,(R (R Z5378 u90 90) u117 117),Z1650,Z1650⟩,⟨(R Z2556 u117 117),Z5986,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,Z6779,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z158,(R Z4140 u84 84),Z7040,Z158⟩,⟨(R u52 Z989 52),(R (R Z4879 u109 109) u117 117),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1845,Z5525,Z1845,Z1845⟩,⟨(R u57 Z2940 57),Z6236,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4292 u90 90),Z7416,(R u71 Z361 71)⟩,⟨Z1203,(R Z5132 u84 84),Z1203,Z1203⟩,⟨(R u71 Z2021 71),Z5657,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),Z6452,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z589,Z4444,Z7659,Z589⟩,⟨Z1498,Z5251,Z1498,Z1498⟩,⟨(R u46 Z2300 46),Z5781,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3527,(R Z6660 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z795 78),(R Z4707 u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1695 65),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z6020,Z2651,Z2651⟩,⟨Z3803,Z6803,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z6829 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4766 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1752,(R Z5446 u109 109),Z1752,Z1752⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6080,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4182 u84 84),Z7195,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5069 u84 84) u117 117),Z1082,Z1082⟩,⟨Z1898,Z5566,Z1898,Z1898⟩,⟨(R u121 Z2963 121),(R Z6310 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4344,Z7506,(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z5693,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3357,(R Z6518 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z683 78),Z4508,(R Z7740 u28 28),(R u78 Z683 78)⟩,⟨Z1577,Z5301,Z1577,Z1577⟩,⟨(R u107 Z2434 107),(R Z5839 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3593,Z6724,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3986 u90 90),Z6855,(R u1 Z39 1)⟩,⟨(R Z913 u84 84),Z4801,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1790 u43 43),Z5471,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2816 126),(R Z6132 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4214,Z7273,(R u7 Z308 7)⟩,⟨Z1119,(R Z5090 u84 84),Z1119,Z1119⟩,⟨Z1957,(R Z5594 u117 117),Z1957,Z1957⟩,⟨(R u121 Z3059 121),Z6360,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4380,Z7575,(R Z518 u43 43)⟩,⟨Z1388,(R (R Z5192 u84 84) u127 127),Z1388,Z1388⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5727 u109 109),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3422,(R Z6568 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R Z4624 u109 109),Z7800,(R u7 Z720 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5356 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5956,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3644,Z6757,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4036 u117 117),Z6948,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),Z4842,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1825,(R Z5504 u117 117),Z1825,Z1825⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6192,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4251 u127 127),(R Z7333 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1148 7),(R (R Z5114 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5632,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),Z6404,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z559,(R Z4418 u127 127),Z7615,Z559⟩,⟨Z1447,(R Z5227 u109 109),Z1447,Z1447⟩,⟨Z2255,(R Z5762 u109 109),Z2255,Z2255⟩,⟨Z3473,Z6630,Z3473,Z3473⟩⟩,⟨⟨Z768,Z4668,Z768,Z768⟩,⟨Z1654,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1654,Z1654⟩,⟨Z2596,Z5994,Z2596,Z2596⟩,⟨Z3741,Z6785,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,(R Z4148 u84 84),Z7075,Z164⟩,⟨Z1032,(R Z4885 u117 117),Z1032,Z1032⟩,⟨(R (R Z1865 u108 108) u116 116),Z5530,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z2947 57),Z6252,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4307 u90 90),(R Z7444 u28 28),(R u71 Z365 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5138 u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2030,(R Z5662 u127 127),Z2030,Z2030⟩,⟨Z3319,Z6468,Z3319,Z3319⟩⟩,⟨⟨(R Z596 u108 108),(R Z4453 u117 117),(R (R Z7693 u28 28) u108 108),(R Z596 u108 108)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5261,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5788 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3534,(R Z6674 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z799 78),(R Z4716 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1704 65),(R Z5423 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6036,Z2658,Z2658⟩,⟨Z3820,(R Z6808 u28 28),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3830,Z6813,(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R Z4731 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z5429,Z1726,Z1726⟩,⟨(R Z2664 u116 116),Z6052,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4163 u84 84),Z7115,(R Z188 u84 84)⟩,⟨Z1047,(R Z4899 u117 117),Z1047,Z1047⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5541 u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2952 121),Z6272,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4314,Z7461,(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5146 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2047 56),(R Z5671 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3325,Z6492,Z3325,Z3325⟩⟩,⟨⟨Z618,Z4463,Z7705,Z618⟩,⟨Z1554,(R Z5285 u109 109),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5822 u109 109) u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3563,(R Z6700 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R Z6839 u28 28),(R u65 Z28 65)⟩,⟨Z875,(R Z4776 u109 109),Z875,Z875⟩,⟨Z1757,Z5452,Z1757,Z1757⟩,⟨(R u52 Z2682 52),Z6100,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4190 u90 90),(R Z7217 u28 28),(R Z269 u14 14)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5076 u84 84) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5577 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3018,Z6324,Z3018,Z3018⟩⟩,⟨⟨(R Z462 u14 14),(R Z4356 u117 117),Z7516,(R Z462 u14 14)⟩,⟨Z1369,(R (R Z5174 u84 84) u117 117),Z1369,Z1369⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,(R Z6534 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4528,(R Z7762 u28 28),(R (R u78 Z701 78) u110 110)⟩,⟨Z1585,(R Z5308 u117 117),Z1585,Z1585⟩,⟨(R u46 Z2458 46),(R (R Z5849 u117 117) u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3610,Z6737,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3999,Z6863,(R u1 Z44 1)⟩,⟨Z919,(R Z4818 u109 109),Z919,Z919⟩,⟨Z1797,(R Z5486 u109 109),Z1797,Z1797⟩,⟨(R u56 Z2827 56),Z6148,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4228,Z7295,(R u7 Z316 7)⟩,⟨Z1126,(R Z5097 u84 84),Z1126,Z1126⟩,⟨(R Z1971 u110 110),Z5606,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6372,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u107 Z535 107),Z4393,Z7587,(R u107 Z535 107)⟩,⟨Z1393,(R Z5206 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2230 107),(R Z5734 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3430,Z6584,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),(R Z4642 u109 109),(R Z7827 u108 108),(R u71 Z736 71)⟩,⟨Z1638,(R (R Z5365 u90 90) u109 109),Z1638,Z1638⟩,⟨(R u57 Z2518 57),Z5968,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z6765,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4124 u84 84),Z6979,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z974 52),(R Z4851 u109 109),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u52 Z1832 52),(R Z5513 u109 109),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6206,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4263 u90 90),(R (R Z7358 u28 28) u108 108),(R u7 Z338 7)⟩,⟨Z1193,(R (R Z5123 u84 84) u117 117),Z1193,Z1193⟩,⟨(R u71 Z2007 71),Z5641,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3231,Z6424,Z3231,Z3231⟩⟩,⟨⟨Z575,Z4430,Z7637,Z575⟩,⟨(R (R Z1472 u30 30) u61 61),Z5235,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2260,Z5768,Z2260,Z2260⟩,⟨Z3503,(R Z6640 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z781 u14 14),Z4686,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1659,(R Z5401 u90 90),Z1659,Z1659⟩,⟨Z2611,Z6004,Z2611,Z2611⟩,⟨Z3757,Z6795,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,Z6818,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4757 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,(R Z5435 u109 109),Z1740,Z1740⟩,⟨(R u52 Z2669 52),(R Z6062 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4170 u84 84),Z7153,(R Z192 u84 84)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5060 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1879,Z5549,Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6292,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4320,(R Z7491 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5152 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R Z5685 u109 109),Z2061,Z2061⟩,⟨Z3333,Z6504,Z3333,Z3333⟩⟩,⟨⟨Z625,(R Z4468 u127 127),Z7715,Z625⟩,⟨Z1558,(R Z5290 u109 109),Z1558,Z1558⟩,⟨Z2415,(R (R Z5828 u109 109) u117 117),Z2415,Z2415⟩,⟨Z3569,Z6717,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3895,(R Z6843 u28 28),(R u65 Z32 65)⟩,⟨Z882,(R Z4789 u90 90),Z882,Z882⟩,⟨Z1762,Z5459,Z1762,Z1762⟩,⟨(R u52 Z2686 52),Z6114,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z289,Z4197,(R Z7248 u28 28),Z289⟩,⟨Z1105,(R (R Z5081 u84 84) u90 90),Z1105,Z1105⟩,⟨Z1928,(R (R Z5583 u117 117) u127 127),Z1928,Z1928⟩,⟨(R u57 Z3029 57),(R Z6334 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4366 u127 127),(R Z7553 u108 108),(R u78 Z479 78)⟩,⟨Z1374,(R Z5181 u84 84),Z1374,Z1374⟩,⟨Z2136,(R Z5707 u127 127),Z2136,Z2136⟩,⟨Z3385,(R Z6544 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z705,Z4548,Z7779,Z705⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5321 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2472,(R Z5856 u127 127),Z2472,Z2472⟩,⟨Z3615,Z6748,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,Z6868,(R u65 Z64 65)⟩,⟨Z940,Z4824,Z940,Z940⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨(R u56 Z2833 56),Z6168,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4238 u117 117),Z7320,(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5103 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u110 110),Z5612,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6380,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z547,(R Z4405 u117 117),(R (R Z7593 u28 28) u108 108),Z547⟩,⟨Z1439,Z5216,Z1439,Z1439⟩,⟨(R (R u107 Z2237 107) u108 108),Z5741,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3446,Z6600,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4648 u109 109) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R Z5371 u90 90),Z1644,Z1644⟩,⟨(R u121 Z2542 121),Z5976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,Z6770,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4136 u84 84),(R Z6995 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4861,Z982,Z982⟩,⟨Z1836,(R Z5520 u127 127),Z1836,Z1836⟩,⟨(R u56 (R u52 Z2897 52) 56),(R Z6220 u108 108),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4272 u90 90),Z7400,(R u7 Z342 7)⟩,⟨(R u56 Z1197 56),(R Z5128 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2016 71),Z5653,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6436 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z583,(R Z4439 u109 109),(R (R Z7648 u28 28) u108 108),Z583⟩,⟨Z1495,Z5245,Z1495,Z1495⟩,⟨(R u46 Z2296 46),(R Z5773 u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3521,Z6654,Z3521,Z3521⟩⟩,⟨⟨(R u78 Z787 78),(R Z4696 u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1689 65),(R (R Z5408 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2620 52),Z6012,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3778,Z6800,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R Z6825 u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4762 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,(R Z5442 u127 127),Z1746,Z1746⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6074,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4174 u84 84) u117 117),Z7181,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5066 u84 84),Z1076,Z1076⟩,⟨Z1894,(R (R Z5562 u109 109) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z6304,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4332,Z7500,(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5165 u84 84) u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),(R Z5689 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3352,Z6512,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z679 78),Z4490,(R Z7734 u28 28),(R u78 Z679 78)⟩,⟨Z1568,Z5296,Z1568,Z1568⟩,⟨(R Z2426 u43 43),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3575,(R Z6721 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3979 u84 84),Z6850,(R u1 Z36 1)⟩,⟨Z909,(R Z4794 u90 90),Z909,Z909⟩,⟨(R Z1787 u43 43),(R Z5465 u109 109),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6126,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4202,Z7258,(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5086 u84 84) u90 90),Z1114,Z1114⟩,⟨Z1951,(R Z5590 u109 109),Z1951,Z1951⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6352,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z493,Z4370,Z7569,Z493⟩,⟨Z1379,(R (R Z5186 u84 84) u127 127),Z1379,Z1379⟩,⟨(R Z2160 u58 58),Z5715,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3412,(R (R Z6554 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),Z4583,Z7795,(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5346 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2500,(R Z5868 u127 127),Z2500,Z2500⟩,⟨Z3620,Z6753,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,Z6919,(R u65 Z68 65)⟩,⟨Z958,(R Z4837 u127 127),Z958,Z958⟩,⟨Z1822,(R Z5499 u117 117),Z1822,Z1822⟩,⟨Z2839,Z6182,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z327 71),Z4247,Z7326,(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5110 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),Z6390,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z553,Z4414,Z7612,Z553⟩,⟨(R (R Z1444 u84 84) u90 90),Z5222,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2241 107),(R (R Z5749 u117 117) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3470,(R Z6616 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),(R Z4660 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1651,(R Z5380 u90 90),Z1651,Z1651⟩,⟨Z2560,Z5988,Z2560,Z2560⟩,⟨Z3715,Z6780,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z160,(R Z4142 u84 84),Z7042,Z160⟩,⟨Z1023,(R Z4881 u109 109),Z1023,Z1023⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨(R u57 Z2941 57),Z6240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4296 u90 90),Z7431,(R u71 Z362 71)⟩,⟨Z1222,(R Z5133 u84 84),Z1222,Z1222⟩,⟨(R u71 Z2022 71),Z5658,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6456 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z593,Z4448,(R Z7669 u108 108),Z593⟩,⟨Z1499,Z5253,Z1499,Z1499⟩,⟨(R u46 Z2304 46),(R Z5782 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3528,Z6664,Z3528,Z3528⟩⟩,⟨⟨(R u78 Z796 78),(R Z4708 u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1698 65),Z5418,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6026,Z2652,Z2652⟩,⟨Z3805,Z6805,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z6830,(R u65 Z24 65)⟩,⟨Z859,(R (R Z4767 u84 84) u127 127),Z859,Z859⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6082,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4183 u84 84),(R Z7198 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5071 u84 84),Z1088,Z1088⟩,⟨(R (R Z1918 u109 109) u117 117),Z5567,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),(R Z6312 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z436,Z4352,(R Z7508 u108 108),Z436⟩,⟨Z1341,(R (R Z5170 u84 84) u109 109),Z1341,Z1341⟩,⟨(R Z2081 u120 120),(R Z5694 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3372,(R Z6520 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z689 78),(R Z4510 u127 127),(R Z7749 u28 28),(R u78 Z689 78)⟩,⟨Z1578,(R Z5302 u127 127),Z1578,Z1578⟩,⟨(R (R Z2451 u109 109) u127 127),Z5841,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3594,Z6725,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3988 u90 90),Z6856,(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4805 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),(R Z5481 u109 109),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2818 126),Z6136,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4221 u109 109),(R Z7274 u108 108),(R u7 Z309 7)⟩,⟨Z1121,(R Z5091 u84 84),Z1121,Z1121⟩,⟨Z1962,(R Z5597 u127 127),Z1962,Z1962⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6362 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4384,Z7577,(R Z519 u43 43)⟩,⟨Z1389,(R Z5193 u90 90),Z1389,Z1389⟩,⟨(R Z2187 u110 110),(R (R Z5728 u109 109) u117 117),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3424,Z6572,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),(R Z4628 u109 109),(R Z7819 u108 108),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5357 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z5958,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3645,Z6758,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z4042,Z6959,Z88⟩,⟨(R (R Z968 u84 84) u87 87),Z4844,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u52 Z1826 52),(R (R Z5505 u117 117) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6194 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4252 u127 127),Z7334,Z334⟩,⟨(R u7 Z1149 7),(R Z5117 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z5633,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),Z6408,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z561,(R Z4419 u127 127),Z7617,Z561⟩,⟨Z1461,Z5228,Z1461,Z1461⟩,⟨Z2256,(R Z5763 u109 109),Z2256,Z2256⟩,⟨Z3489,Z6632,Z3489,Z3489⟩⟩,⟨⟨Z775,(R Z4671 u127 127),Z775,Z775⟩,⟨Z1655,(R (R Z5395 u90 90) u109 109),Z1655,Z1655⟩,⟨Z2605,Z5996,Z2605,Z2605⟩,⟨Z3752,Z6786,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z165,(R Z4150 u84 84),(R Z7078 u108 108),Z165⟩,⟨Z1038,Z4887,Z1038,Z1038⟩,⟨(R Z1866 u108 108),(R Z5531 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6256 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4308 u90 90),(R Z7446 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5140 u84 84) u109 109),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2031,(R Z5664 u109 109),Z2031,Z2031⟩,⟨Z3320,Z6472,Z3320,Z3320⟩⟩,⟨⟨(R Z597 u108 108),(R Z4454 u117 117),(R Z7696 u28 28),(R Z597 u108 108)⟩,⟨(R u126 Z1541 126),Z5266,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5817 u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3545,Z6680,Z3545,Z3545⟩⟩,⟨⟨(R u78 Z800 78),(R (R Z4718 u117 117) u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1706,Z5424,Z1706,Z1706⟩,⟨(R Z2660 u116 116),Z6040,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3823,Z6809,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43109 ok43109)
